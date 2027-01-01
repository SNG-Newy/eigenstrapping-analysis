"""Fig. 4E and Table 8: subject-level sign flips (Greve et al., 2026) and eigenstrapping (Proposition 6).

both maps : each modality has its own population pattern, independent of the other, plus noise in each
            subject that is rougher than, similar to, or smoother than the patterns
one map   : only z has a pattern, and it has the same heterogeneity as the noise in both modalities
"""

import os

for name in ("OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"  # each worker uses one core

import numpy as np  # noqa: E402
from joblib import Parallel, delayed  # noqa: E402

from nulls import F32, unit  # noqa: E402
from operators import known_metric  # noqa: E402
from paths import save  # noqa: E402
from surface import Psi, front_weight, groups, homogeneous_sd, lam, mass, v  # noqa: E402

PAIRS, SURROGATES = 4000, 99
PATTERN_SLOPE = 2.0
NOISE_SLOPES = {"rougher": 1.0, "similar": 2.0, "smoother": 3.0}

groups = groups[:31]
J = groups[-1][-1] + 1
root_lam = np.sqrt(lam[:J])

CONDITIONS = (
    [("both maps", noise, n, 0.0) for noise in NOISE_SLOPES for n in (5, 10, 20, 40, 80, 160)]
    + [("one map", "shared", n, 0.0) for n in (5, 10, 20, 40, 80)]
    + [("both maps", noise, 20, rho) for noise in NOISE_SLOPES for rho in (0.2, 0.4, 0.6)]
)


def homogeneous_profile(slope):
    """SD of the coefficients of a homogeneous map with unit total variance"""
    sd = homogeneous_sd(slope, groups)
    return (sd / np.sqrt((sd**2).sum())).astype(F32)


def heterogeneous_root():
    """Root of the covariance with lengths of 35 and 7 mm and a 3:1 ratio of SD, unit total variance"""
    Phi, mu, _ = known_metric("length")
    sd = np.exp((front_weight(v[:, 1]) - 0.5) * np.log(3.0))
    F = ((Psi[:, :J] * (mass * sd)[:, None]).T @ Phi) / (1 + mu)
    C = F @ F.T
    w, U = np.linalg.eigh(C)
    return ((U * np.sqrt(np.maximum(w, 0))) / np.sqrt(np.trace(C))).T.astype(F32)


def simulate(rng, design, noise, n, rho, profiles, root):
    """Subject maps of the two modalities"""

    def normal(*shape):
        return rng.standard_normal(shape, dtype=F32)

    if design == "one map":
        pattern_z = normal(J) @ root
        return normal(n, J) @ root, pattern_z + normal(n, J) @ root
    pattern, spread = profiles["pattern"], profiles[noise]
    pattern_y = normal(J) * pattern
    pattern_z = rho * pattern_y + np.sqrt(1 - rho**2) * normal(J) * pattern
    return pattern_y + normal(n, J) * spread, pattern_z + normal(n, J) * spread


def one_pair(seed, design, noise, n, rho, profiles, root):
    rng, rs = np.random.default_rng(seed), np.random.RandomState(seed % 2**31)
    subjects_y, subjects_z = simulate(rng, design, noise, n, rho, profiles, root)
    y, z = subjects_y.mean(0), subjects_z.mean(0)
    subjects_y, subjects_z = subjects_y - y, subjects_z - z
    r = abs(unit(y) @ unit(z))

    def p_value(null):
        return (1 + (np.abs(null) >= r - 1e-7).sum()) / (SURROGATES + 1)

    def flip(subjects):
        return unit(rng.choice(np.array([-1.0, 1.0], F32), (SURROGATES, n)) @ subjects)

    flipped_y, flipped_z = flip(subjects_y), flip(subjects_z)
    null_y, null_z = flipped_y @ unit(z), flipped_z @ unit(y)
    null_both = (flipped_y * flipped_z).sum(1)
    p_y, p_z = p_value(null_y), p_value(null_z)
    # MaxDV: randomise the map whose null variance is furthest from that of randomising both
    distance_y, distance_z = (abs(x.var() - null_both.var()) for x in (null_y, null_z))
    max_dv = p_y if distance_y >= distance_z else p_z

    def eigenstrap(x, other):
        """A rotated vector is uniform on its sphere, so each group needs only a random direction"""
        scaled, X = x * root_lam, np.empty((SURROGATES, J))
        for g in groups:
            q = rs.standard_normal((SURROGATES, len(g)))
            X[:, g] = np.linalg.norm(scaled[g]) * q / np.linalg.norm(q, axis=1, keepdims=True) / root_lam[g]
        return p_value(unit(X) @ unit(other))

    rotate_y, rotate_z = eigenstrap(y, z), eigenstrap(z, y)
    return max_dv, rotate_y, max(p_y, p_z, rotate_y, rotate_z)


if __name__ == "__main__":
    profiles = {k: homogeneous_profile(slope) for k, slope in NOISE_SLOPES.items()}
    profiles["pattern"] = homogeneous_profile(PATTERN_SLOPE)
    root = heterogeneous_root()
    result = {}
    with Parallel(-1) as parallel:
        for i, condition in enumerate(CONDITIONS):
            seeds = 10**6 * (i + 1) + np.arange(PAIRS)
            p = parallel(delayed(one_pair)(int(seed), *condition, profiles, root) for seed in seeds)
            rates = (np.array(p) <= 0.05 + 1e-9).mean(0)
            result[condition] = dict(zip(("sign flips", "eigenstrapping", "largest p"), rates))
            print(condition, {k: round(float(x), 3) for k, x in result[condition].items()}, flush=True)
    save("fig4_subjects", result)
