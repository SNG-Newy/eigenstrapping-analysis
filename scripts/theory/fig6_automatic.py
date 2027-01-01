"""Fig. 6 and Section 4.10: false positive rate and power of the automatic test.

Left hemisphere of fsaverage5. The rule was chosen on the right hemisphere, in fig6_rule.py. The maps
are independent in 24 conditions and associated in 18.
"""

import numpy as np

from lattice import load_maps
from map_pairs import MapPairs, automatic_test, pool, prepare, rejection_rates, test_pairs, unit, varying_length_modes
from paths import RESULTS, save
from surface import Psi, f, lam, mass, v

N_PAIRS = 2000  # 1,500 for the lattice maps
LARGE, SMALL = "large patches", "small patches"
SAME_SD, SAME_LENGTH = "same pattern of SD", "same pattern of smoothness"


def random_pattern(rng, first, last):
    """Random combination of the modes of these eigengroups"""
    modes = slice(first**2 - 1, (last + 1) ** 2 - 1)
    return np.exp(0.5 * unit(Psi[:, modes] @ rng.standard_normal(modes.stop - modes.start)))


if __name__ == "__main__":
    pairs = MapPairs(20270102, N_PAIRS, Psi, lam)
    rng, power_law, smoothed = pairs.rng, pairs.power_law, pairs.smoothed
    sd = {
        "bottom to top": np.exp(np.clip(unit(v[:, 2]), -1.5, 1.5) / 3 * np.log(3)),
        LARGE: random_pattern(rng, 2, 4),
        SMALL: random_pattern(rng, 5, 9),
        "another": random_pattern(rng, 2, 6),
        "hotspot": 1 + 3 * np.exp(-((v - v[2500]) ** 2).sum(1) / (2 * 20.0**2)),
    }
    np.savez(RESULTS / "fig6_patterns.npz", **sd)
    mu, Phi = varying_length_modes("patches", v, f, (14 * sd[LARGE])[f].mean(1))
    varying = {"sd": 1 / (1 + mu), "modes": Phi}

    def both(name):
        return sd[name], sd[name]

    def with_noise(y):
        """Add independent noise at each vertex, a fifth of the variance of the sum"""
        return y + 0.5 * y.std(1, keepdims=True) * rng.standard_normal(y.shape, dtype="f4")

    def conditions():
        """(group, condition) and the maps, made in turn because they share one random stream"""
        for a in (1, 2, 3):
            yield ("homogeneous", f"a = {a}"), pairs(power_law(a))
        for fwhm in (8, 30):
            yield ("homogeneous", f"{fwhm} mm FWHM"), pairs(smoothed(fwhm))
        yield ("homogeneous", "a = 2.5, with noise"), [with_noise(y) for y in pairs(power_law(2.5))]

        skewed = [np.exp(0.8 * y / y.std(1, keepdims=True)) for y in pairs(power_law(1.5))]
        yield ("no shared pattern", "skewed values"), skewed
        uneven = pairs(power_law(1.5), patterns=both(LARGE))[0]
        yield ("no shared pattern", "SD varies in one map"), [uneven, pairs(power_law(1.5))[1]]
        different = sd[LARGE], sd["another"]
        yield ("no shared pattern", "different patterns of SD"), pairs(power_law(1.5), patterns=different)

        for name in ("bottom to top", "hotspot", LARGE, SMALL):
            for a in (1.5, 2.5):
                yield (SAME_SD, f"{name}, a = {a}"), pairs(power_law(a), patterns=both(name))
        for name in (LARGE, SMALL):
            yield (SAME_SD, f"{name}, 8 mm FWHM"), pairs(smoothed(8), patterns=both(name))

        yield (SAME_LENGTH, LARGE), pairs(**varying)
        for name in ("bottom to top", LARGE):
            yield (SAME_LENGTH, f"with SD, {name}"), pairs(**varying, patterns=both(name))
        for noise in ("independent", "same"):
            yield (SAME_LENGTH, f"lattice maps, {noise} noise"), load_maps(8, noise)

        for spectrum, coefficients, rhos in (
            ("a = 1.5", power_law(1.5), (0.2, 0.4, 0.6)),
            ("a = 2.5", power_law(2.5), (0.4, 0.6, 0.8)),
            ("8 mm FWHM", smoothed(8), (0.05, 0.1, 0.15)),
        ):
            for rho in rhos:
                yield ("homogeneous", spectrum, rho), pairs(coefficients, rho)
                yield (SAME_SD, spectrum, rho), pairs(coefficients, rho, both(LARGE))

    result = {}
    print(f"{'':66s}s = 1  larger  automatic")
    with pool(prepare, v, f, lam, Psi, mass) as workers:
        for key, maps in conditions():
            p = test_pairs(workers, automatic_test, maps, (2028, len(result)))
            result[key] = p
            save("fig6_automatic", result)
            print(f"{', '.join(map(str, key)):65s}", *(f"{x:.3f}  " for x in rejection_rates(p)), flush=True)
