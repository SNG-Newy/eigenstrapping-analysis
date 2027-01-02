"""Panel B of Figs. A1 and A2: false positive rate when a and s are fitted to the map, when they are
fitted to another map, and as predicted by equation (A9).

The same random numbers are used for each test and for the test with the true values, whose false
positive rate is 0.05 by Theorem 1, and only the difference is estimated.
"""

import numpy as np

from fitted_models import EXPONENT, TRUE, get_model, run
from paths import save

M, LARGEST = 39, 1  # reject when at most this many of the 39 surrogates reach the observed value
KINDS = ("like y", "homogeneous", "white")
SIZES = {
    "line": {24: 4_000_000, 48: 2_000_000, 96: 1_000_000},
    "cortex": {100: 2_000_000, 225: 1_000_000, 400: 600_000},
}


def other_map(model, kind, rng, n):
    if kind == "like y":
        return model.draw(rng, n)
    white = rng.standard_normal((n, model.J))
    if kind == "white":
        return white
    return white * model.lam ** (EXPONENT / 2) @ model.modes.T * np.exp(-TRUE[0] * model.g)


def job(domain, J, kind, seed, n):
    model = get_model(domain, J)
    rng = np.random.default_rng([J, seed, KINDS.index(kind), len(domain)])
    true = np.repeat(TRUE[None], n, 0)
    y, z = model.draw(rng, n), other_map(model, kind, rng, n)
    directions = model.directions(rng, n, M)

    def rejected(y, theta):
        return (model.counts(y, z, theta, directions) <= LARGEST).astype(float)

    exact = rejected(y, true)
    fitted = model.fit(y)
    own = rejected(y, fitted) - exact
    other = rejected(y, model.fit(model.draw(rng, n))) - exact
    noise = rng.standard_normal((n, J))
    from_fitted = rejected(model.maps(noise[:, None], fitted)[:, 0], true)
    predicted = rejected(model.maps(noise[:, None], true)[:, 0], true) - from_fitted
    out = np.stack([exact - 0.05, own, other, predicted])
    return out.sum(2), (out**2).sum(2), n


if __name__ == "__main__":
    result = {}
    for domain, sizes in SIZES.items():
        for kind in KINDS:
            for J, pairs in sizes.items():
                total, squares, n = (sum(x) for x in zip(*run(job, pairs, 100_000 // J, domain, J, kind)))
                mean, error = total / n, np.sqrt(squares) / n
                result[domain, kind, J] = {"rate": 0.05 + mean, "error": error, "pairs": n}
                for i, name in enumerate(("|<y,z>|", "|r|")):
                    text = "  ".join(f"{m:+.5f} ({e:.5f})" for m, e in zip(mean[:, i], error[:, i]))
                    print(f"{domain:6s} {kind:11s} J={J:3d} {name:7s} true, own, other, predicted: {text}", flush=True)
                save("figA_error", result)
