"""Section 3.12: choosing the rule of the automatic test, on the right hemisphere of fsaverage5.

Each rule combines
    a homogeneity test    12 or 24 regions, and features that are standardised or whitened
    a threshold           T is used unless one map has a larger p-value in the homogeneity test
    a statistic T         |r| over its spread in 12 or 24 regions, or over the spread expected from the
                          local variance and smoothness in 96 regions
The toolbox uses 24 regions for both, standardised features and a threshold of 0.3.
"""

from itertools import product

import numpy as np
from eigenstrapping import auto

from make_modes import load_mesh
from map_pairs import LEVEL, N_SURROGATES, MapPairs, pool, test_pairs, unit, varying_length_modes
from paths import RESULTS, save, surface_files

N_PAIRS = 1000
REGIONS = (12, 24, 96)
STATISTICS = ("r", "T, 12 regions", "T, 24 regions", "T, expected spread")
HOMOGENEITY = ("12 regions", "24 regions", "12 regions, whitened", "24 regions, whitened")
THRESHOLDS = (0.05, 0.1, 0.2, 0.3, 0.5, 1)

_surface = {}


def prepare(*surface):
    for n in REGIONS:
        auto.N_REGIONS = n
        s = _surface[n] = auto._prepare(*surface)
        s.region_area = (s.by_region @ surface[-1])[:, None]
        s.region_size = np.asarray(s.by_region.sum(1))
        s.region_edges = np.asarray(s.edges_by_region.sum(1))


def local_variation(X, s):
    """Sum of squares in each region, and mean squared gradient over mean square"""
    i, j = s.inner_edges.T
    square = s.by_region @ X**2
    gradient = s.edges_by_region @ ((X[i] - X[j]) / s.inner_length) ** 2 / s.region_edges
    return square, gradient / (square / s.region_size)


def all_statistics(X, z):
    """Every statistic of each column of X, in the order of STATISTICS and HOMOGENEITY"""
    X, z = auto._standardise(X), z[:, None]
    parts = [_surface[n].by_region @ (X * z) for n in (12, 24)]
    r = np.abs(parts[0].sum(0))
    (x2, x_gradient), (z2, z_gradient) = (local_variation(x, _surface[96]) for x in (X, z))
    expected = (x2 * z2 / _surface[96].region_area / (x_gradient + z_gradient)).sum(0)
    standardised, whitened = [], []
    for n in (12, 24):
        F = auto._unevenness(X, _surface[n])
        F = (F - F.mean(1, keepdims=True)) / F.std(1, keepdims=True)
        standardised.append((F**2).sum(0))
        whitened.append((np.linalg.qr(F.T)[0] ** 2).sum(1))
    spread = [np.sqrt((c**2).sum(0)) for c in parts]
    return np.array([r, *(r / s for s in spread), r / np.sqrt(expected), *standardised, *whitened])


def test_all(job):
    """p-value of every statistic with each map randomised in turn"""
    a, b, seed = job
    s = _surface[12]
    a, b = (auto._coefficients(x.astype(float), s)[0] for x in (a, b))
    out = []
    for x, z in ((a, b), (b, a)):
        rng = np.random.default_rng(seed)
        sd = auto._spectrum(x, s)[0]
        B = rng.standard_normal((len(x), N_SURROGATES), dtype="f4")
        for g in s.groups:
            B[g] *= np.linalg.norm(x[g] / sd[g, 0]) / np.linalg.norm(B[g], axis=0)
        t = all_statistics(s.emodes @ np.c_[x, B * sd].astype("f4"), auto._standardise(s.emodes @ z))
        out.append((t >= t[:, :1] * (1 - 1e-6)).sum(1) / (N_SURROGATES + 1))
    return out


def rejection_rate(p, homogeneity, threshold, statistic):
    p = p.max(1)  # the larger of the two maps
    neither_passes = p[:, len(STATISTICS) + HOMOGENEITY.index(homogeneity)] <= threshold + 1e-9
    r, T = p[:, 0], p[:, STATISTICS.index(statistic)]
    return float((np.where(neither_passes, np.maximum(r, T), r) <= LEVEL).mean())


def right_hemisphere():
    """Mesh without the medial wall, and the modes of its first 49 eigengroups"""
    path = RESULTS / "modes_right.npz"
    if not path.exists():
        v, f, _ = load_mesh(*surface_files("R"))
        lam, Psi, mass = auto.surface_modes(v, f, 49)
        np.savez(path, v=v, f=f, lam=lam, Psi=Psi.astype("f4"), mass=mass)
    saved = np.load(path)
    return [saved[k] for k in ("v", "f", "lam", "Psi", "mass")]


if __name__ == "__main__":
    v, f, lam, Psi, mass = right_hemisphere()
    rng = np.random.default_rng(20270101)
    patches, others = (0.5 * unit(Psi[:, 3:35] @ rng.standard_normal(32)) for _ in range(2))
    flat, medial = np.ones(len(v)), np.exp(np.clip(unit(v[:, 0]), -1.5, 1.5) / 3 * np.log(3))
    hotspot = 1 + 3 * np.exp(-((v - v[4000]) ** 2).sum(1) / (2 * 20.0**2))
    mu, Phi = varying_length_modes("patches_right", v, f, 14 * np.exp(patches[f].mean(1)))
    patches, others = np.exp(patches), np.exp(others)

    pairs = MapPairs(4711, N_PAIRS, Psi, lam)
    power_law, smoothed, varying = pairs.power_law, pairs.smoothed, 1 / (1 + mu)
    conditions = {
        "a = 1.5": (power_law(1.5),),
        "a = 3": (power_law(3),),
        "8 mm": (smoothed(8),),
        "30 mm": (smoothed(30),),
        "different SD": (power_law(1.5), 0, (patches, others)),
        "SD medial to lateral, a = 1.5": (power_law(1.5), 0, (medial, medial)),
        "SD medial to lateral, a = 2.5": (power_law(2.5), 0, (medial, medial)),
        "SD hotspot, a = 1.5": (power_law(1.5), 0, (hotspot, hotspot)),
        "SD hotspot, a = 2.5": (power_law(2.5), 0, (hotspot, hotspot)),
        "SD patches, a = 1.5": (power_law(1.5), 0, (patches, patches)),
        "SD patches, a = 2.5": (power_law(2.5), 0, (patches, patches)),
        "SD patches, 8 mm": (smoothed(8), 0, (patches, patches)),
        "SD patches, 20 mm": (smoothed(20), 0, (patches, patches)),
        "length": (varying, 0, (flat, flat), Phi),
        "length and SD patches": (varying, 0, (patches, patches), Phi),
        "length and SD medial to lateral": (varying, 0, (medial, medial), Phi),
        "power, a = 1": (power_law(1), 0.2),
        "power, a = 1.5": (power_law(1.5), 0.4),
        "power, a = 2": (power_law(2), 0.7),
        "power, a = 3": (power_law(3), 0.9),
        "power, 8 mm": (smoothed(8), 0.1),
        "power, 20 mm": (smoothed(20), 0.3),
        "power, SD medial to lateral, a = 1.5": (power_law(1.5), 0.4, (medial, medial)),
        "power, SD patches, a = 1.5": (power_law(1.5), 0.4, (patches, patches)),
        "power, SD medial to lateral, a = 2": (power_law(2), 0.7, (medial, medial)),
        "power, SD patches, 8 mm": (smoothed(8), 0.1, (patches, patches)),
    }
    result = {}
    with pool(prepare, v, f, lam, Psi, mass) as workers:
        for name, condition in conditions.items():
            result[name] = test_pairs(workers, test_all, pairs(*condition), (99,))
            save("fig6_rule", result)
            print("finished", name, flush=True)

    null = [k for k in result if not k.startswith("power")]
    shared = [k for k in result if k.startswith("power, SD")]
    homogeneous = [k for k in result if k.startswith("power") and k not in shared]
    print("\nlargest false positive rate, mean power of homogeneous maps and of maps with the same pattern of SD,")
    print("and the condition with the largest false positive rate")
    for rule in product(HOMOGENEITY, THRESHOLDS, STATISTICS[1:]):
        rates = {k: rejection_rate(p, *rule) for k, p in result.items()}
        worst = max(null, key=rates.get)
        power = (np.mean([rates[k] for k in group]) for group in (homogeneous, shared))
        print(f"{rule[0]:22s}{rule[1]:<5g}{rule[2]:20s}{rates[worst]:.3f}", *(f"{x:.3f}" for x in power), worst)
