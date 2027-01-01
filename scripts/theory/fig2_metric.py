"""Fig. 2C and Table 3: anisotropic operator, with the metric known or estimated (Corollary 4)."""

import numpy as np
from joblib import Parallel, delayed

from nulls import Basis, false_positive_rate, groups_for_pair, map_test, rate
from operators import METRICS, MetricEstimator, known_metric, simulate
from paths import save
from surface import Psi, groups, lam

BLOCKS, PAIRS = 3, 4000
PAIRS_ESTIMATED, MODES_ESTIMATED = 2000, 1295
FEWER_GROUPS = [g for g in groups if g[-1] < MODES_ESTIMATED]
_estimator = []


def estimated_metric_test(y, z, seed):
    """p-value for one pair, in modes of the metric estimated from y"""
    if not _estimator:
        _estimator.append(MetricEstimator(MODES_ESTIMATED))
    Phi, mu, m = _estimator[0].modes(y)
    return map_test(y[None], [z[None]], Basis(Phi, mu, m, FEWER_GROUPS), seed=seed)[0][0]


if __name__ == "__main__":
    result = {}
    for name in METRICS:
        Phi, mu, m = known_metric(name)
        right = Basis(Phi, mu, m)

        rates = {"standard": [], "anisotropic": []}
        for b in range(BLOCKS):
            rng = np.random.default_rng(900 + b)
            Y, Z = (simulate(rng, PAIRS, Phi, mu) for _ in range(2))
            rates["standard"].append(false_positive_rate(Y, Z, seed=10 * b + 1))
            rates["anisotropic"].append(false_positive_rate(Y, Z, right, seed=10 * b + 1))
        out = {k: np.mean(x) for k, x in rates.items()}

        rng = np.random.default_rng(77)
        Y, Z = (simulate(rng, PAIRS, Phi, mu) for _ in range(2))
        out["anisotropic, truncated"] = false_positive_rate(Y, Z, right, seed=5, keep=groups_for_pair(Y, Z))

        rng = np.random.default_rng(77)
        Y, Z = (simulate(rng, PAIRS_ESTIMATED, Phi, mu) for _ in range(2))
        p = Parallel(4)(delayed(estimated_metric_test)(Y[i], Z[i], i) for i in range(PAIRS_ESTIMATED))
        out["estimated"] = rate(np.array(p))
        fewer = Basis(Psi[:, :MODES_ESTIMATED], lam[:MODES_ESTIMATED], groups=FEWER_GROUPS)
        out["standard, same pairs and modes"] = false_positive_rate(Y, Z, fewer, seed=2)

        result[name] = out
        print(name, {k: round(float(x), 4) for k, x in out.items()}, flush=True)
    save("fig2_metric", result)
