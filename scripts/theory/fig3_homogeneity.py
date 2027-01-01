"""Fig. 3A, 3B and Table 7: rejection rates of the homogeneity test (Corollary 5) and of the gated test."""

import numpy as np

from nulls import STANDARD, Basis, HomogeneityTest, map_test, rate
from operators import METRICS, known_metric
from paths import save
from surface import Psi, front_weight, homogeneous_sd, lam, v

PAIRS = 4000

if __name__ == "__main__":
    rng, check, result = np.random.default_rng(31), HomogeneityTest(), {}

    def run(key, Y, Z, seed, basis=STANDARD):
        p = map_test(Y, [Z], basis, seed=seed, check=check)
        passes = (p["regions"] > 0.05 + 1e-9) & (p["halves"] > 0.05 + 1e-9)
        result[key] = {
            "fpr": rate(p[0]),
            "regions": rate(p["regions"]),
            "halves": rate(p["halves"]),
            "gated": float(((p[0] <= 0.05 + 1e-9) & passes).mean()),
        }
        print(key, result[key], flush=True)

    def homogeneous(slope):
        return (rng.standard_normal((PAIRS, len(lam))) * homogeneous_sd(slope)) @ Psi.T

    for slope in (1.0, 1.5, 2.0):
        Y, Z = homogeneous(slope), homogeneous(slope)
        run(("homogeneous", slope), Y, Z, seed=int(10 * slope))

    for ratio in (1.25, 1.5, 2.0, 3.0, 5.0):
        sd = np.exp((front_weight(v[:, 1]) - 0.5) * np.log(ratio))
        Y, Z = homogeneous(2.0) * sd, homogeneous(2.0) * sd
        run(("sd ratio", ratio), Y, Z, seed=int(100 * ratio))

    for name in METRICS:
        Phi, mu, m = known_metric(name)
        Y, Z = ((rng.standard_normal((PAIRS, len(mu))) / (1 + mu)) @ Phi.T for _ in range(2))
        run((name, "standard"), Y, Z, seed=5)
        run((name, "right metric"), Y, Z, seed=6, basis=Basis(Phi, mu, m))
    save("fig3_homogeneity", result)
