"""Pairs of maps with a known spectrum and pattern of variance or smoothness, and the automatic test on them."""

import os
from multiprocessing import get_context

import numpy as np
from eigenstrapping import auto

from paths import RESULTS

N_MODES = 960  # modes of the automatic test
N_SURROGATES = 199
LEVEL = 0.05 + 1e-9


class MapPairs:
    """n pairs of maps from the modes Psi with eigenvalues lam"""

    def __init__(self, seed, n, Psi, lam):
        self.rng, self.n, self.Psi, self.lam = np.random.default_rng(seed), n, Psi, lam

    def power_law(self, a):
        """SD of the coefficients of maps whose power falls as lambda^-a"""
        return self.lam ** (-a / 2)

    def smoothed(self, fwhm):
        """SD of the coefficients of white noise smoothed by this FWHM in mm"""
        return np.exp(-self.lam * (fwhm / 2.355) ** 2 / 2)

    def __call__(self, sd, rho=0.0, patterns=(1, 1), modes=None):
        """Maps with this SD of the coefficients and true association rho. Each map is then multiplied
        by its pattern."""
        modes = self.Psi if modes is None else modes
        first, second = self.rng.standard_normal((2, self.n, len(sd)), dtype="f4")
        white = first, rho * first + np.sqrt(1 - rho**2) * second
        return [(w * sd.astype("f4")) @ modes.T * np.float32(p) for w, p in zip(white, patterns)]


def unit(x):
    return (x - x.mean()) / (x - x.mean()).std()


def varying_length_modes(name, v, f, length):
    """mu and modes of the operator (6) with this smoothness length (mm) in each triangle, saved on first use"""
    from operators import face_geometry, fem_anisotropic, modes_of, outer

    path = RESULTS / f"operator_{name}.npz"
    if not path.exists():
        normal = face_geometry(v, f)[2]
        G = (1 / length**2)[:, None, None] * (np.eye(3)[None] - outer(normal, normal))
        mu, Phi = modes_of(*fem_anisotropic(v, f, G))
        np.savez(path, mu=mu, Phi=Phi.astype("f4"))
    saved = np.load(path)
    return saved["mu"], saved["Phi"]


# ---------------------------------------------------------------- tests in parallel


def pool(start, v, f, lam, Psi, mass):
    """Worker processes with one thread each. `start` receives the surface and its first modes."""
    for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        os.environ[name] = "1"
    surface = v, f, lam[:N_MODES], Psi[:, :N_MODES].astype(float), mass
    return get_context("spawn").Pool(max(1, os.cpu_count() - 1), start, surface)


def test_pairs(workers, test, maps, seed):
    """`test` of every pair. Pair i uses the seed (*seed, i)."""
    y, z = (x.astype("f4") for x in maps)
    jobs = [(a, b, [*seed, i]) for i, (a, b) in enumerate(zip(y, z))]
    return np.array(workers.map(test, jobs, 8), dtype="f4")


_surface = {}


def prepare(*surface):
    _surface["auto"] = auto._prepare(*surface)


def _exponent_of_1(coefficients, surface):
    return np.exp(-surface.log_evals / 2).astype("f4")[:, None], 1.0


def automatic_test(job):
    """p-values of |r|, of T and of the homogeneity test with each map randomised in turn, then the
    p-value of |r| with the first map randomised and s = 1"""
    a, b, seed = job
    surface = _surface["auto"]
    a, b = (auto._coefficients(x.astype(float), surface)[0] for x in (a, b))
    out = []
    for x, z in ((a, b), (b, a)):
        p = auto._randomise(x, z, surface, N_SURROGATES, np.random.default_rng(seed))
        out += [p.r, p.studentised, p.homogeneity]
    fitted, auto._spectrum = auto._spectrum, _exponent_of_1
    try:
        out.append(auto._randomise(a, b, surface, N_SURROGATES, np.random.default_rng(seed)).r)
    finally:
        auto._spectrum = fitted
    return out


def rejection_rates(p):
    """One map randomised with s = 1, the larger p-value, and the automatic test"""
    larger = p[:, [0, 3]].max(1)
    neither_passes = p[:, [2, 5]].max(1) <= auto.CLEAR_PASS + 1e-9
    automatic = np.where(neither_passes, np.maximum(larger, p[:, [1, 4]].max(1)), larger)
    return [float((x <= LEVEL).mean()) for x in (p[:, 6], larger, automatic)]
