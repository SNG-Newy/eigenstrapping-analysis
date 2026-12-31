"""Fig. 1C, 1D and Table 3: heterogeneous lattice maps against the number of modes (Theorem 5).

One set of rotations gives the surrogates for every number of groups, because adding a group only
adds to the running sums.
"""

import numpy as np
from scipy.stats import special_ortho_group

from lattice import NOISE, UNIFORM
from nulls import fwhm, groups_kept
from paths import RESULTS, save
from surface import Psi, groups, lam

SURROGATES, CHUNK = 400, 200


def test_by_groups(beta, gamma, seed):
    """p-values with the first 1, 2, ... groups in the surrogates (s = 1), and the null variance.
    The observed r uses the full map in the first set of p-values and the same groups in the second."""
    rs = np.random.RandomState(seed)
    P = len(beta)
    product, power = np.zeros((P, SURROGATES)), np.zeros((P, SURROGATES))
    size_z = np.sqrt((gamma**2).sum(1))
    r = (beta * gamma).sum(1) / np.sqrt((beta**2).sum(1)) / size_z
    p, p_matched, variance = (np.zeros((P, len(groups))) for _ in range(3))
    for i, g in enumerate(groups):
        scale = np.sqrt(lam[g])
        u, w = beta[:, g] * scale, gamma[:, g] / scale
        for c in range(0, SURROGATES, CHUNK):
            X = np.matmul(u[None], special_ortho_group.rvs(len(g), size=CHUNK, random_state=rs))
            product[:, c : c + CHUNK] += np.einsum("qpn,pn->pq", X, w)
            power[:, c : c + CHUNK] += np.einsum("qpn,qpn,n->pq", X, X, 1 / scale**2)
        n = g[-1] + 1
        r_kept = (beta[:, :n] * gamma[:, :n]).sum(1) / np.sqrt((beta[:, :n] ** 2).sum(1)) / size_z
        null = np.abs(product / np.sqrt(power) / size_z[:, None])
        p[:, i] = (1 + (null >= np.abs(r)[:, None]).sum(1)) / (SURROGATES + 1)
        p_matched[:, i] = (1 + (null >= np.abs(r_kept)[:, None]).sum(1)) / (SURROGATES + 1)
        variance[:, i] = (null**2).mean(1)
    return p, p_matched, variance


if __name__ == "__main__":
    coefficients = np.load(RESULTS / "lattice_coefficients.npy", mmap_mode="r")
    maps = Psi.T.astype(np.float32)
    result = {}
    for q, noise in enumerate(NOISE):
        for j in range(9) if noise == "same" else [UNIFORM, *range(9)]:
            step = 9 if j == UNIFORM else j
            beta, gamma = (coefficients[:, q, m, step].astype(float) for m in range(2))
            width = sum(fwhm(b.astype(np.float32) @ maps) for b in (beta, gamma)) / 2
            kept = groups_kept(width)
            p, p_matched, variance = test_by_groups(beta, gamma, seed=step + 10 * q)
            power = np.cumsum([(beta[:, g] ** 2).sum(1) for g in groups], 0).T / (beta**2).sum(1)[:, None]
            result[noise, j] = {
                "fpr": (p[np.arange(len(p)), kept - 1] <= 0.05).mean(),
                "fpr_by_groups": (p <= 0.05).mean(0),
                "fpr_by_groups_matched": (p_matched <= 0.05).mean(0),
                "kept": kept,
                "power": power.mean(0),
                "null_variance": variance.mean(0),
            }
            print(
                f"{noise:12s} {j}  FWHM {width.mean():.1f} mm, groups kept {np.median(kept):.0f}, "
                f"FPR {result[noise, j]['fpr']:.4f}, all modes {result[noise, j]['fpr_by_groups'][-1]:.4f}",
                flush=True,
            )
    save("fig1_lattice", result)
