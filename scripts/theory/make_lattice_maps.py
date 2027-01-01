"""Simulate the heterogeneous lattice maps: 1,500 pairs, twice, with different seeds.

lattice_coefficients.npy : projected onto the modes, at all nine steps, for Fig. 1C and 1D
lattice_maps.npy         : sampled at the vertices, at five steps, for Figs. 3B, 3D and 4C, 4D

Both have the axes pair, noise (independent, same), map of the pair, step, and mode or vertex. The
last step is the uniform field. Needs 2 GB of disk space.
"""

import numpy as np
from joblib import Parallel, delayed

from lattice import MAP_STEPS, LatticeMaps
from paths import RESULTS
from surface import Psi, mass

PAIRS = 1500


def coefficients(maps, seed, W):
    return maps.pair(seed) @ W


if __name__ == "__main__":
    W = (mass[:, None] * Psi).astype(np.float32)
    maps = LatticeMaps(range(9))
    out = Parallel(-1)(delayed(coefficients)(maps, 1000 + i, W) for i in range(PAIRS))
    np.save(RESULTS / "lattice_coefficients.npy", np.array(out))
    del out

    maps = LatticeMaps(MAP_STEPS)
    out = Parallel(-1)(delayed(maps.pair)(5000 + i) for i in range(PAIRS))
    np.save(RESULTS / "lattice_maps.npy", np.array(out))
