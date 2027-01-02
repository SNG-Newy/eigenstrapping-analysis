"""Panel E of Figs. A1 and A2: the test of Theorem 12, which takes the largest p-value over the models
that pass the homogeneity test, for maps that share a pattern and have a true association rho.

The homogeneity test uses the score statistic of a and s, whose null law comes from the same surrogates.
"""

import numpy as np

from fitted_models import F32, TRUE, get_model, run
from paths import save

M, GAMMA = 399, 0.005
GRID = np.array([(a, s) for a in np.arange(-3, 16) / 10 for s in np.arange(2, 11) / 4])
STANDARD = np.array([0.0, 1.0])
METHODS = ("standard", "true", "fitted", "valid")
SIZES = {"line": 96, "cortex": 400}
PAIRS = {0.0: 4000, 0.4: 1000, 0.6: 1000, 0.8: 1000}


class ScoreTest:
    """Standardised squared scores of a and s for scaled coefficients u (rows)"""

    def __init__(self, model):
        self.model = model
        mean = np.add.reduceat(model.log_lam, model.starts) / model.sizes
        self.within = model.log_lam - mean[model.group]
        self.modes, self.sd = model.modes.astype(F32), {}
        inside = model.modes.T @ (model.g[:, None] * model.modes)
        for s in np.unique(GRID[:, 1]):
            scale = model.lam ** (s / 2)
            Q = scale[:, None] * inside / scale
            self.sd[s] = np.sqrt(((Q + Q.T) ** 2).sum() / 2), np.sqrt(2 * (self.within**2).sum())

    def __call__(self, u, s):
        scale = np.exp(s / 2 * self.model.log_lam).astype(F32)
        flat, slope = (u / scale) @ self.modes.T, (u * scale) @ self.modes.T
        power = (u**2).sum(1) / self.model.J
        score_a = (flat * slope) @ self.model.g.astype(F32) / power / self.sd[s][0]
        score_s = u**2 @ self.within.astype(F32) / power / self.sd[s][1]
        return score_a**2 + score_s**2


def one_pair(model, score, y, z, directions, fitted):
    def p_value(statistic):
        return (1 + (statistic[1:] >= statistic[0]).sum()) / (M + 1)

    def association_and_homogeneity(theta, homogeneity=True):
        u = model.scaled(y[None], theta[None])
        u = np.vstack([u, directions * model.power(u)]).astype(F32)
        p = p_value(model.products(model.maps(u[None], theta[None]), z[None])[1][0])
        return p, p_value(score(u, theta[1])) if homogeneity else None

    simple = [association_and_homogeneity(theta, False)[0] for theta in (STANDARD, TRUE, fitted)]
    p, homogeneity = np.array([association_and_homogeneity(theta) for theta in GRID]).T
    passed = homogeneity > GAMMA
    valid = min(1, GAMMA + p[passed].max()) if passed.any() else 1
    right = np.abs(GRID - TRUE).sum(1).argmin()
    return *simple, valid, passed.mean(), passed[right]


def job(domain, J, rho, seed, n):
    model = get_model(domain, J)
    score = ScoreTest(model)
    rng = np.random.default_rng([5, J, int(100 * rho), seed])
    y = model.draw(rng, n)
    z = rho * y + np.sqrt(1 - rho**2) * model.draw(rng, n)
    fitted = model.fit(y)
    return [one_pair(model, score, y[i], z[i], model.directions(rng, 1, M)[0], fitted[i]) for i in range(n)]


if __name__ == "__main__":
    result = {}
    for domain, J in SIZES.items():
        for rho, pairs in PAIRS.items():
            rows = np.array(sum(run(job, pairs, 10, domain, J, rho), []))
            rates = (rows[:, :4] <= 0.05 + 1e-9).mean(0)
            result[domain, rho] = {"rate": dict(zip(METHODS, rates)), "pairs": len(rows)}
            result[domain, rho] |= {"models kept": rows[:, 4].mean(), "right model kept": rows[:, 5].mean()}
            print(domain, rho, result[domain, rho], flush=True)
            save("figA_valid", result)
