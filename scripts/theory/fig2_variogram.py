"""Fig. 2B: variograms of surrogates with all modes or truncated, before and after amplitude adjustment.

Averages over 40 uniform lattice fields (exponent 1.8) and 25 surrogates of each.
"""

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import dijkstra

from lattice import UNIFORM, load_maps
from nulls import STANDARD, edge_length, edges, groups_for_pair, random_rotation
from paths import save
from surface import Psi, groups, lam, mass

N_MAPS, SURROGATES, N_SOURCES = 40, 25, 400
MAX_DISTANCE, WIDTH = 30, 2.5  # mm

rs = np.random.RandomState(0)
graph = sp.coo_matrix((edge_length, (edges[:, 0], edges[:, 1])), (len(mass),) * 2).tocsr()
sources = rs.choice(len(mass), N_SOURCES, False)
distance = dijkstra(graph, directed=False, indices=sources, limit=float(MAX_DISTANCE))
i, j = np.where((distance <= MAX_DISTANCE) & (distance > 0))
distance, i = distance[i, j], sources[i]
N_BINS = int(MAX_DISTANCE / WIDTH)
which = np.minimum(np.digitize(distance, np.arange(0, MAX_DISTANCE + 1, WIDTH)) - 1, N_BINS - 1)


def variogram(y):
    return np.bincount(which, 0.5 * (y[i] - y[j]) ** 2, N_BINS) / np.bincount(which, minlength=N_BINS)


if __name__ == "__main__":
    Y = load_maps(UNIFORM, "same")[0][:N_MAPS]
    n_kept = STANDARD.ends[groups_for_pair(Y, Y) - 1]
    curves = {k: [] for k in ("data", "all", "all, adjusted", "truncated", "truncated, adjusted")}
    for y, n in zip(Y, n_kept):
        y = (y - y.mean()) / y.std()
        beta, ranked = ((y - (y @ mass) / mass.sum()) * mass) @ Psi, np.sort(y)
        curves["data"].append(variogram(y))
        own = {k: [] for k in curves if k != "data"}
        for _ in range(SURROGATES):
            rotated = [
                (beta[g] * np.sqrt(lam[g])) @ random_rotation(len(g), rs) / np.sqrt(lam[g]) for g in groups
            ]
            rotated = np.concatenate(rotated)
            for name, m in (("all", len(rotated)), ("truncated", n)):
                x = Psi[:, :m] @ rotated[:m]
                adjusted = np.empty_like(x)
                adjusted[np.argsort(x)] = ranked
                own[name].append(variogram(x))
                own[f"{name}, adjusted"].append(variogram(adjusted))
        for name, x in own.items():
            curves[name].append(np.mean(x, 0))

    result = {k: np.mean(x, 0) for k, x in curves.items()}
    for name, x in result.items():
        print(f"{name:20s} mean absolute error {np.abs(x - result['data']).mean():.3f}")
    result["distance"] = np.bincount(which, distance, N_BINS) / np.bincount(which)
    save("fig2_variogram", result)
