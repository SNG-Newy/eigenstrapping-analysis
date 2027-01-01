"""Fig. 2: Bartlett's formula (Corollary 2), and the exact null (Theorem 2) against a single Beta law.

A, variance of the observed statistic and of the surrogates for pairs of autocorrelated series.
B, rotations of one group of N - 1 modes, for maps without autocorrelation.
C, rotations of many groups, for autocorrelated maps on a sphere, with the density of the exact sum.
"""

import numpy as np
from scipy.special import hyp0f1
from scipy.stats import beta

from paths import save

N_SERIES, PAIRS = 120, 40_000
PARAMETERS = ((0.0, 0.0), (0.3, 0.5), (0.6, 0.6), (0.8, 0.7), (0.9, 0.9))
ROTATIONS = 400_000
N_WHITE = 12
DEGREES, SLOPES, SWEEP = np.arange(1, 31), (1.5, 3.0), np.arange(61) / 10


# ---------------------------------------------------------------- A, series


def correlations(phi, periodic):
    """Correlation phi^d at lag d, with the lag measured around the circle if periodic"""
    lag = np.abs(np.subtract.outer(np.arange(N_SERIES), np.arange(N_SERIES)))
    return phi ** (np.minimum(lag, N_SERIES - lag) if periodic else lag)


def fourier_modes():
    """Fourier modes and their groups: the constant, sine and cosine pairs, and the last mode"""
    t, half = np.arange(N_SERIES), N_SERIES // 2
    modes, groups = [np.full(N_SERIES, N_SERIES**-0.5)], [[0]]
    for k in range(1, half):
        angle = 2 * np.pi * k * t / N_SERIES
        groups.append([len(modes), len(modes) + 1])
        modes += [np.sqrt(2 / N_SERIES) * np.cos(angle), np.sqrt(2 / N_SERIES) * np.sin(angle)]
    groups.append([len(modes)])
    modes.append((-1.0) ** t / np.sqrt(N_SERIES))
    return np.array(modes).T, groups


def bartlett(ry, rz):
    """Bartlett's formula from the correlations at each lag"""
    d = np.arange(1, N_SERIES)
    return (N_SERIES + 2 * ((N_SERIES - d) * ry[d] * rz[d]).sum()) / N_SERIES**2


def group_sum(A, B, groups):
    """Sum over groups of tr(A) tr(B) / n"""
    a, b = np.diag(A), np.diag(B)
    return sum(a[g].sum() * b[g].sum() / len(g) for g in groups)


def series(rng, modes, groups, phi_y, phi_z, periodic):
    Ry, Rz = correlations(phi_y, periodic), correlations(phi_z, periodic)
    y, z = (rng.standard_normal((PAIRS, N_SERIES)) @ np.linalg.cholesky(R).T for R in (Ry, Rz))
    u, w = y @ modes, z @ modes
    surrogate = sum((u[:, g] ** 2).sum(1) * (w[:, g] ** 2).sum(1) / len(g) for g in groups)
    expected = group_sum(modes.T @ Ry @ modes, modes.T @ Rz @ modes, groups)
    return {
        "parameters": (phi_y, phi_z),
        "periodic": periodic,
        "bartlett": bartlett(Ry[0], Rz[0]),
        "observed": ((y * z).sum(1) / N_SERIES).var(),
        "surrogates": surrogate.mean() / N_SERIES**2,
        "surrogates_expected": expected / N_SERIES**2,
    }


# ---------------------------------------------------------------- B and C, null distributions


def rotated(rng, power, size):
    """Surrogate correlations at s = 0, for two maps with the same share of power in each group"""
    r = np.zeros(ROTATIONS)
    for p, n in zip(power, size):
        x = rng.standard_normal((ROTATIONS, n))
        r += p * x[:, 0] / np.linalg.norm(x, axis=1)
    return r


def characteristic(t, power, size):
    """Characteristic function of the sum in Theorem 2, with each Bessel term written as 0F1"""
    return np.prod([hyp0f1(n / 2, -((p * t) ** 2) / 4) for p, n in zip(power, size)], axis=0)


def exact_null(x, power, size, limit=6000.0, step=0.02):
    """Density of the sum in Theorem 2 at x, and its probability of lying within (-x, x)"""
    t = np.arange(step / 2, limit, step)
    phi = characteristic(t, power, size)
    density = np.array([(phi * np.cos(t * a)).sum() for a in x]) * step / np.pi
    inside = np.array([(phi * np.sin(t * a) / t).sum() for a in x]) * 2 * step / np.pi
    return density, inside


def single_beta(n_eff):
    """Beta law of (1 + r) / 2 with the same variance, 1 / n_eff"""
    return beta((n_eff - 1) / 2, (n_eff - 1) / 2)


def sphere(slope):
    """Share of power and size of each group on the sphere, and the effective sample size"""
    size = 2 * DEGREES + 1
    power = size * (DEGREES * (DEGREES + 1.0)) ** -slope
    power /= power.sum()
    return power, size, 1 / (power**2 / size).sum()


def rejection_rate(slope):
    """Two-sided 5% cut-off of the single Beta law, and how often the exact null exceeds it"""
    power, size, n_eff = sphere(slope)
    cut = 2 * single_beta(n_eff).ppf(0.975) - 1
    return cut, 1 - exact_null([cut], power, size)[1][0]


if __name__ == "__main__":
    rng = np.random.default_rng(51)
    modes, groups = fourier_modes()
    # series without autocorrelation are homogeneous either way, so the second set leaves them out
    rows = [series(rng, modes, groups, *phi, True) for phi in PARAMETERS]
    rows += [series(rng, modes, groups, *phi, False) for phi in PARAMETERS[1:]]
    for row in rows:
        print(
            row["parameters"],
            "circular" if row["periodic"] else "ordinary",
            *(f"{k} {row[k]:.5f}" for k in ("bartlett", "observed", "surrogates", "surrogates_expected")),
            flush=True,
        )

    white = rotated(rng, [1.0], [N_WHITE - 1])

    x, smooth = np.linspace(-1, 1, 801), {}
    for slope in SLOPES:
        power, size, n_eff = sphere(slope)
        r, (cut, rate) = rotated(rng, power, size), rejection_rate(slope)
        smooth[slope] = {
            "surrogates": r,
            "n_eff": n_eff,
            "x": x,
            "exact": exact_null(x, power, size)[0],
            "single": single_beta(n_eff).pdf((1 + x) / 2) / 2,
            "rate_exact": rate,
            "rate_surrogates": (np.abs(r) > cut).mean(),
        }
        print(slope, {k: float(s) for k, s in smooth[slope].items() if np.ndim(s) == 0}, flush=True)

    sweep = np.array([rejection_rate(slope)[1] for slope in SWEEP])
    print(f"{len(SWEEP)} slopes, {SWEEP[0]:g} to {SWEEP[-1]:g}: rate {sweep.min():.4f} to {sweep.max():.4f}")
    save("fig2_bartlett", {"series": rows, "white": white, "smooth": smooth, "sweep": sweep})
