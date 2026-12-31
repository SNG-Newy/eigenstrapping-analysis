"""Fig. 1F and Table 3: boxes in one to four dimensions (Section 2.6).

The modes are products of cosines, sorted by eigenvalue and divided into groups with the sizes of the
eigenspaces of the d-sphere. Heterogeneous maps have a different spectral exponent in each half.
"""

from itertools import product
from math import comb

import numpy as np

from nulls import coefficient_test
from paths import save

SIDES = np.array([1, 1.1331, 1.2719, 0.9137])
N_GROUPS = {1: 300, 2: 49, 3: 18, 4: 10}
MAX_FREQUENCY = {2: 90, 3: 32, 4: 16}
PAIRS, SURROGATES = 4000, 300


def group_sizes(d, n):
    """Multiplicities of the eigenvalues of the d-sphere, after the constant"""
    return [comb(d + k, d) - (comb(d + k - 2, d) if k >= 2 else 0) for k in range(1, n + 1)]


def box_modes(d, n_modes):
    """Frequencies and eigenvalues of the first modes"""
    largest = MAX_FREQUENCY.get(d, n_modes + 1)
    k = np.array(list(product(range(largest + 1), repeat=d)))[1:]
    lam = (np.pi**2 * k**2 / SIDES[:d] ** 2).sum(1)
    first = np.argsort(lam)[:n_modes]
    assert k[first].max() < largest or d == 1
    return k[first], lam[first]


def half_overlap(k):
    """Inner products of the modes over the first half of axis 1"""

    def integral(n):
        return np.where(n == 0, 0.5, np.sin(n * np.pi / 2) / np.where(n == 0, 1, n * np.pi))

    norm = np.where(k[:, 0] == 0, 1.0, np.sqrt(2.0))
    i, j = k[:, 0][:, None], k[:, 0][None]
    same_elsewhere = (k[:, None, 1:] == k[None, :, 1:]).all(2)
    return norm[:, None] * norm[None] * 0.5 * (integral(i - j) + integral(i + j)) * same_elsewhere


if __name__ == "__main__":
    rng, result = np.random.default_rng(5), {}
    for d in (1, 2, 3, 4):
        size = group_sizes(d, N_GROUPS[d])
        J = sum(size)
        k, lam = box_modes(d, J)
        groups = np.split(np.arange(J), np.cumsum(size)[:-1])
        s = d / 2 + 0.8
        first = half_overlap(k)
        power = [lam ** -(s + 0.8), lam ** -(s - 0.5)]
        roots = [H * np.sqrt(p / p.sum()) for H, p in zip((first, np.eye(J) - first), power)]

        def heterogeneous():
            return sum(rng.standard_normal((PAIRS, J)) @ B.T for B in roots)

        def homogeneous():
            return rng.standard_normal((PAIRS, J)) * lam ** (-s / 2)

        homogeneous(), homogeneous()  # an unreported condition, drawn to keep the random numbers in step
        pairs = {
            "both homogeneous": (homogeneous(), homogeneous()),
            "one heterogeneous": (homogeneous(), heterogeneous()),
            "both heterogeneous": (heterogeneous(), heterogeneous()),
        }
        for name, (beta, gamma) in pairs.items():
            p, _, _ = coefficient_test(beta, gamma, lam, groups, s, SURROGATES, seed=7)
            result[d, name] = (p <= 0.05).mean()
            print(d, name, round(result[d, name], 4), flush=True)
    save("fig1_dimensions", result)
