"""Fig. 2D and Table 6: variable-exponent operator with exponents estimated from the randomised map alone.

Estimates are rounded to a grid that does not contain the true exponents.
"""

import numpy as np

from lattice import NOISE, ExponentEstimator, exponent_basis, load_maps, rounded_exponents, rounding_cell
from nulls import map_test_by_cell, rate
from paths import save

STEPS = (0, 4, 8)

if __name__ == "__main__":
    estimate, result = ExponentEstimator(), {}
    for noise in NOISE:
        for j in STEPS:
            Y, Z = load_maps(j, noise)
            estimates = np.array([estimate(y) for y in Y])
            p = map_test_by_cell(
                Y,
                [Z],
                rounding_cell(estimates, j),
                lambda cell: exponent_basis(*rounded_exponents(j, cell), noise),
                seed=20 * j,
            )
            result[noise, j] = rate(p[0])
            print(
                noise,
                j,
                "mean estimate",
                estimates.mean(0).round(3),
                "FPR",
                round(result[noise, j], 4),
                flush=True,
            )
            save("fig2_exponent_estimated", result)
