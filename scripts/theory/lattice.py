"""Heterogeneous maps in the style of Fig. 8 of Koussis et al. (2025), and their exact operator.

Gaussian random fields with amplitude |k|^-alpha are made on a 91 x 107 x 91 lattice of 2 mm voxels,
standardised over the lattice, and sampled at the cortical vertices. The exponent is 1.9 + 0.1j in
the front half and 1.8 - 0.1j in the rear half, so the difference is 0.1 + 0.2j for j = 0 to 8.
The halves have either independent noise or the same noise.
"""

import numpy as np
import scipy.fft
from scipy.linalg import eigh
from scipy.spatial import cKDTree

from nulls import Basis
from paths import RESULTS
from surface import front, v

DIMS = (91, 107, 91)
VOXEL = 2.0  # mm
voxel = np.rint((v - np.array([-90, -126, -72.0])) / VOXEL).astype(int)
assert (voxel >= 0).all() and (voxel < np.array(DIMS)).all()

NOISE = ("independent", "same")
UNIFORM = "uniform"  # exponent 1.8 everywhere
MAP_STEPS = (0, 2, 4, 6, 8)  # steps j with vertex maps in lattice_maps.npy


def exponents(j):
    """Front and rear exponents at step j"""
    return (1.8, 1.8) if j == UNIFORM else (round(1.9 + 0.1 * j, 1), round(1.8 - 0.1 * j, 1))


def squared_frequency(real=False):
    last = np.arange(DIMS[2] // 2 + 1) if real else np.fft.fftfreq(DIMS[2]) * DIMS[2]
    k = np.meshgrid(*[np.fft.fftfreq(n) * n for n in DIMS[:2]], last, indexing="ij")
    return sum(q**2 for q in k) + 1e-10


# ---------------------------------------------------------------- simulation


class LatticeMaps:
    """Pairs of maps at the given steps j, followed by the uniform field"""

    def __init__(self, steps):
        k2 = squared_frequency(real=True)

        def amplitude(alpha):
            m = k2 ** (-alpha / 2)
            m[0, 0, 0] = 0
            return m.astype(np.float32)

        self.steps = steps
        self.amplitudes = [[amplitude(alpha) for alpha in exponents(j)] for j in steps]

    def pair(self, seed):
        """Array of (noise, map of the pair, step, vertex)"""
        rng = np.random.default_rng(seed)
        out = np.zeros((2, 2, len(self.steps) + 1, len(v)), np.float32)

        def field(noise, amplitude):
            x = scipy.fft.irfftn(noise * amplitude, s=DIMS)
            return (x[tuple(voxel.T)] - x.mean()) / x.std()

        for m in range(2):
            first, second = (scipy.fft.rfftn(rng.standard_normal(DIMS, dtype=np.float32)) for _ in range(2))
            for i, (at_front, at_rear) in enumerate(self.amplitudes):
                y, same_noise = field(first, at_front), field(first, at_rear)
                out[0, m, i] = np.where(front, y, field(second, at_rear))
                out[1, m, i] = np.where(front, y, same_noise)
                if self.steps[i] == 0:
                    out[:, m, -1] = same_noise
        return out


def load_maps(j, noise):
    """The 1,500 pairs of vertex maps at step j, made by make_lattice_maps.py"""
    i = -1 if j == UNIFORM else MAP_STEPS.index(j)
    maps = np.load(RESULTS / "lattice_maps.npy", mmap_mode="r")
    return [maps[:, NOISE.index(noise), m, i].astype(float) for m in range(2)]


# ---------------------------------------------------------------- covariance and operator (7)


def kernel(exponent):
    """sum_k |k|^-exponent cos(k.d) for every lattice displacement d"""
    p = squared_frequency() ** (-exponent / 2)
    p[0, 0, 0] = 0
    return np.fft.ifftn(p).real


def displacements():
    """Flat lattice index of the displacement between every two vertices"""
    d = [(voxel[:, i][:, None] - voxel[:, i][None]) % DIMS[i] for i in range(3)]
    return (d[0] * DIMS[1] + d[1]) * DIMS[2] + d[2]


def exponent_operator(at_front, at_rear, noise, n_modes=4096):
    """Variances and eigenvectors of the covariance of a map with these exponents, computed on
    first use. With independent noise the covariance between the halves is zero."""
    path = RESULTS / f"operator_exponent_{at_front:.1f}_{at_rear:.1f}_{noise}.npz"
    if not path.exists():
        d = displacements()
        sums = (2 * at_front, 2 * at_rear, at_front + at_rear)
        both_front, both_rear, between = (kernel(a).astype(np.float32).ravel() for a in sums)
        sd_front, sd_rear = np.sqrt(both_front[0]), np.sqrt(both_rear[0])
        i, j = np.where(front)[0], np.where(~front)[0]
        C = np.zeros(d.shape, np.float32)
        C[np.ix_(i, i)] = both_front[d[np.ix_(i, i)]] / sd_front**2
        C[np.ix_(j, j)] = both_rear[d[np.ix_(j, j)]] / sd_rear**2
        if noise == "same":
            X = between[d[np.ix_(i, j)]] / sd_front / sd_rear
            C[np.ix_(i, j)] = X
            C[np.ix_(j, i)] = X.T
        del d
        n = len(C)
        w, U = eigh(C.astype(float), subset_by_index=[n - n_modes, n - 1], driver="evr", overwrite_a=True)
        w, U = w[::-1], U[:, ::-1]
        print(f"{path.stem}: {n_modes} modes hold {w.sum() / n:.4f} of the variance", flush=True)
        np.savez(path, variance=w, U=U.astype(np.float32))
    saved = np.load(path)
    return saved["variance"], saved["U"]


def exponent_basis(at_front, at_rear, noise):
    """The operator as a basis for map_test. Its inverse eigenvalues are the exact variances."""
    variance, U = exponent_operator(at_front, at_rear, noise)
    squares = [np.arange(n * n, (n + 1) ** 2) for n in range(64)]
    return Basis(U, 1 / variance, np.ones(len(U)), squares, centre=False)


# ---------------------------------------------------------------- estimated exponents


class ExponentEstimator:
    """Front and rear exponents of one map, from the shape of its variogram at short distances"""

    BANDS = ((1.9, 3), (3.9, 5), (7, 9), (12, 14))  # mm
    GRID = np.round(np.arange(0.6, 3.21, 0.1), 2)

    def __init__(self, pairs_per_band=6000):
        rng = np.random.default_rng(0)
        kernels = [kernel(2 * alpha) for alpha in self.GRID]
        kernels = [(c / c[0, 0, 0]).astype(np.float32) for c in kernels]
        self.fine = np.linspace(self.GRID[0], self.GRID[-1], 521)
        self.halves = []
        for index in (np.where(front)[0], np.where(~front)[0]):
            position = voxel[index] * VOXEL
            tree, pairs = cKDTree(position), []
            for low, high in self.BANDS:
                p = np.array(list(tree.query_pairs(high)))
                p = p[np.linalg.norm(position[p[:, 0]] - position[p[:, 1]], axis=1) >= low]
                pairs.append(index[p[rng.choice(len(p), min(pairs_per_band, len(p)), False)]])
            lags = [(voxel[p[:, 0]] - voxel[p[:, 1]]) % np.array(DIMS) for p in pairs]
            theory = np.array([[np.mean(1 - k[tuple(d.T)]) for d in lags] for k in kernels])
            theory = np.log(theory[:, 1:] / theory[:, :1])
            self.halves.append((pairs, np.array([np.interp(self.fine, self.GRID, t) for t in theory.T]).T))

    def __call__(self, y):
        out = []
        for pairs, curves in self.halves:
            g = np.array([((y[p[:, 0]] - y[p[:, 1]]) ** 2).mean() for p in pairs])
            out.append(self.fine[((curves - np.log(g[1:] / g[0])) ** 2).sum(1).argmin()])
        return out


def rounded_exponents(j, cell):
    """The four pairs of exponents 0.1 either side of the true values at step j"""
    at_front, at_rear = exponents(j)
    return round(at_front + (0.1 if cell // 2 else -0.1), 1), round(at_rear + (0.1 if cell % 2 else -0.1), 1)


def rounding_cell(estimates, j):
    """Which of those pairs each estimate is rounded to. The true values are never used."""
    at_front, at_rear = exponents(j)
    return 2 * (estimates[:, 0] > at_front) + (estimates[:, 1] > at_rear)
