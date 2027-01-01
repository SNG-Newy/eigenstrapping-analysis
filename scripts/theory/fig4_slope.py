"""Fig. 4F and Section 4.5: rescaling exponent s = 1, or s equal to the spectral slope of the map.

The variance of the coefficients follows lambda^-a at every eigenvalue, in the first 22 groups.
"""

import numpy as np

from nulls import F32, rate, unit
from paths import save
from surface import groups, lam

PAIRS, SURROGATES = 20_000, 99
SLOPES = (1.0, 1.5, 2.0, 2.5, 3.0)

if __name__ == "__main__":
    groups = groups[:22]
    J = groups[-1][-1] + 1
    lam = lam[:J]
    rng, result = np.random.default_rng(2), {}
    for slope in SLOPES:
        y, z = (unit(rng.standard_normal((PAIRS, J)) * lam ** (-slope / 2)) for _ in range(2))
        r = np.abs((y * z).sum(1))
        for s in sorted({1.0, slope}):
            scale, count = lam ** (s / 2), np.ones(PAIRS)
            size = [np.linalg.norm((y * scale)[:, g], axis=1, keepdims=True) for g in groups]
            for _ in range(SURROGATES):
                X = np.empty((PAIRS, J), F32)
                for g, length in zip(groups, size):
                    # a rotated vector is uniform on its sphere
                    X[:, g] = length * unit(rng.standard_normal((PAIRS, len(g)), dtype=F32)) / scale[g]
                count += np.abs((unit(X) * z).sum(1)) >= r - 1e-7
            result[slope, s] = rate(count / (SURROGATES + 1))
            print(f"slope {slope}, s = {s}: FPR {result[slope, s]:.4f}", flush=True)
    save("fig4_slope", result)
