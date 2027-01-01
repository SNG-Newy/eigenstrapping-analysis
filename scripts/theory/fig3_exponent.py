"""Fig. 3D and Table 6: lattice maps whose exponent differs between front and rear.

Four models for the randomised map: standard operator with all modes or truncated, anisotropic
operator with the ratio of length scales estimated from the map, and variable-exponent operator with
the true exponents.
"""

from lattice import MAP_STEPS, NOISE, UNIFORM, exponent_basis, exponents, load_maps
from nulls import Basis, false_positive_rate, groups_for_pair, map_test_by_cell, rate
from operators import estimate_ratio, smoothness_ratio
from paths import save

if __name__ == "__main__":
    result = {}
    for noise in NOISE:
        for c, j in enumerate((*MAP_STEPS, UNIFORM)):
            if j == UNIFORM and noise == "independent":
                continue  # the uniform field is a single field
            Y, Z = load_maps(j, noise)
            anisotropic = map_test_by_cell(
                Y, [Z], estimate_ratio(Y), lambda i: Basis(*smoothness_ratio(i)), seed=c + 100
            )
            result[noise, j] = {
                "standard": false_positive_rate(Y, Z, seed=c),
                "standard, truncated": false_positive_rate(Y, Z, seed=c + 50, keep=groups_for_pair(Y, Z)),
                "anisotropic": rate(anisotropic[0]),
                "variable exponent": false_positive_rate(
                    Y, Z, exponent_basis(*exponents(j), noise), seed=c + 300
                ),
            }
            print(noise, j, {k: round(x, 4) for k, x in result[noise, j].items()}, flush=True)
            save("fig3_exponent", result)
