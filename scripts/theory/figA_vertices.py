"""Check of Fig. A2 with 2,500 modes and multiplication by tau at every vertex, as the method would be
used: false positive rate with constant tau and s = 1, and with the true and the fitted a and s."""

import os

os.environ["VECLIB_MAXIMUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = str(os.cpu_count())

import numpy as np

from fitted_models import F32, TRUE, cortex, cortical_modes, pattern
from nulls import false_positive_rate, random_rotation, rate, standardise
from paths import save

J, M, PAIRS, BATCH = 2500, 99, 10_000, 1000

if __name__ == "__main__":
    rng, rs = np.random.default_rng(8), np.random.RandomState(8)
    modes, lam, mass, x = cortical_modes(J)
    model, g = cortex(J), pattern(x)
    modes32, project = modes.astype(F32), (modes * mass[:, None]).astype(F32)
    ends = np.cumsum(model.sizes)
    p = {"standard": [], "true": [], "fitted": []}

    def draw():
        return (rng.standard_normal((BATCH, J)) * lam ** (-TRUE[1] / 2) @ modes.T) * np.exp(TRUE[0] * g)

    for batch in range(PAIRS // BATCH):
        Y, Z = draw(), draw()
        p["standard"].append(false_positive_rate(Y, Z, M=M, seed=batch))
        y, z = standardise(Y).astype(F32), standardise(Z).astype(F32)
        observed = np.abs((y * z).sum(1))
        fitted = model.fit(Y @ project @ model.nodes)
        for name, theta in (("true", np.repeat(TRUE[None], BATCH, 0)), ("fitted", fitted)):
            tau, scale = np.exp(theta[:, :1] * g).astype(F32), np.exp(theta[:, 1:] / 2 * model.log_lam).astype(F32)
            u, count = (Y / tau).astype(F32) @ project * scale, np.ones(BATCH)
            for _ in range(M):
                rotated = np.hstack([u[:, e - n : e] @ random_rotation(n, rs).astype(F32) for n, e in zip(model.sizes, ends)])
                surrogate = standardise(rotated / scale @ modes32.T * tau)
                count += np.abs((surrogate * z).sum(1)) >= observed - 1e-7
            p[name].append(rate(count / (M + 1)))
        print(batch, {k: round(float(np.mean(v)), 4) for k, v in p.items()}, flush=True)
    save("figA_vertices", {"rate": {k: float(np.mean(v)) for k, v in p.items()}, "pairs": PAIRS})
