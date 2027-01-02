"""Panel D of Figs. A1 and A2: an estimate of the pattern that is too even, before and after calibration.

The estimate keeps a fraction of the fitted a. To calibrate, maps are drawn from the fitted model, each
is fitted again in the same way, and the p-value of the data is ranked among theirs.
"""

import numpy as np

from fitted_models import get_model, run
from paths import save

M, REFITTED = 99, 199
FRACTIONS = (1, 0.75, 0.5, 0.25)
SIZES = {"line": (48, 30_000), "cortex": (225, 12_000)}


def job(domain, J, fraction, seed, n):
    model = get_model(domain, J)
    rng = np.random.default_rng([41, J, int(100 * fraction), seed])

    def fit(y):
        return model.fit(y) * [fraction, 1]

    def p_values(y, z, theta):
        """p-value, and the same with ties broken at random"""
        count = model.counts(y, z, theta, model.directions(rng, len(y), M))[1]
        return (1 + count) / (M + 1), (rng.random(len(y)) + count) / (M + 1)

    y, z = model.draw(rng, n), model.draw(rng, n)
    theta = fit(y)
    p, without_ties = p_values(y, z, theta)
    calibrated = []
    for i in range(n):
        again = model.maps(rng.standard_normal((1, REFITTED, J)), theta[i : i + 1])[0]
        theirs = p_values(again, np.repeat(z[i : i + 1], REFITTED, 0), fit(again))[1]
        calibrated.append((1 + (theirs <= without_ties[i]).sum()) / (REFITTED + 1))
    return np.stack([p, calibrated]) <= 0.05 + 1e-9


if __name__ == "__main__":
    result = {}
    for domain, (J, pairs) in SIZES.items():
        for fraction in FRACTIONS:
            reject = np.concatenate(list(run(job, pairs, 20, domain, J, fraction)), 1)
            result[domain, fraction] = {"fitted": reject[0].mean(), "calibrated": reject[1].mean(), "pairs": reject.shape[1]}
            print(domain, fraction, result[domain, fraction], flush=True)
            save("figA_calibration", result)
