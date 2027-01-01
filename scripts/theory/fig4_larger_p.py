"""Fig. 4C, 4D and Section 4.6: randomise each map in turn and take the larger p-value (Theorem 11).

Lattice maps with the same noise in both halves. Each map is modelled with the standard operator, the
anisotropic operator, or the variable-exponent operator with true or estimated exponents, and each
model is checked with the homogeneity test.
"""

import numpy as np

from lattice import (
    MAP_STEPS,
    UNIFORM,
    ExponentEstimator,
    exponent_basis,
    exponents,
    load_maps,
    rounded_exponents,
    rounding_cell,
)
from nulls import Basis, HomogeneityTest, map_test, map_test_by_cell, rate
from operators import estimate_ratio, smoothness_ratio
from paths import save
from surface import front_face

RHO = (0.0, 0.1, 0.2, 0.3)  # at the largest difference in exponent only
STEPS_ESTIMATED = (0, 4, 8)
NOISE = "same"

check, estimate = HomogeneityTest(), ExponentEstimator()
is_front = front_face > 0.5


def models(j, Y, Zs, seed):
    """p-values from randomising Y under each model"""
    ratio = estimate_ratio(Y, is_front, ~is_front)
    out = {
        "standard": map_test(Y, Zs, seed=seed, check=check),
        "anisotropic": map_test_by_cell(
            Y, Zs, ratio, lambda i: Basis(*smoothness_ratio(i)), seed=seed + 100, check=check
        ),
        "variable exponent": map_test(
            Y, Zs, exponent_basis(*exponents(j), NOISE), seed=seed + 200, check=check
        ),
    }
    if j in STEPS_ESTIMATED:
        cell = rounding_cell(np.array([estimate(y) for y in Y]), j)
        out["estimated exponent"] = map_test_by_cell(
            Y,
            Zs,
            cell,
            lambda q: exponent_basis(*rounded_exponents(j, q), NOISE),
            seed=seed + 300,
            check=check,
        )
    return out


if __name__ == "__main__":
    result = {}
    for c, j in enumerate((*MAP_STEPS, UNIFORM)):
        rho = RHO if j == MAP_STEPS[-1] else (0.0,)
        Y, X = load_maps(j, NOISE)
        Zs = [q * Y + np.sqrt(1 - q * q) * X for q in rho]
        result[j] = {
            "rho": rho,
            "y": models(j, Y, Zs, 1000 * c),
            "z": [models(j, Z, [Y], 1000 * c + 500 + 10 * i) for i, Z in enumerate(Zs)],
        }
        save("fig4_larger_p", result)
        for name, p in result[j]["y"].items():
            print(j, name, {k: round(rate(x), 3) for k, x in p.items()}, flush=True)
