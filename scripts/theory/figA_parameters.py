"""Panel C of Figs. A1 and A2: false positive rate against the number of parameters of log tau fitted to
the map. tau is a smooth 3-fold step, fitted with cosines of x, and both maps have it. s is known."""

import numpy as np

from figA_error import LARGEST, M
from fitted_models import EXPONENT, backtrack, get_model, run
from paths import save

NUMBERS = (0, 1, 2, 3, 5, 8, 12, 16, 24, 32, 48)
SIZES = {"line": (96, 400_000), "cortex": (400, 200_000)}


class AmplitudeFit:
    """Maximum likelihood fit of log tau as a sum of cosines of x, by Fisher scoring"""

    def __init__(self, model):
        self.model, self.scale = model, model.lam ** (EXPONENT / 2)
        self.cosines = np.sqrt(2) * np.cos(np.pi * np.outer(np.arange(1, max(NUMBERS) + 1), model.x))
        covariance = (model.modes / self.scale**2) @ model.modes.T
        inverse = (model.modes * self.scale**2) @ model.modes.T
        self.total = self.cosines.sum(1)
        self.information = self.cosines @ self.cosines.T - 2 * np.outer(self.total, self.total) / model.J
        self.information += self.cosines @ (inverse * covariance) @ self.cosines.T

    def __call__(self, y, p, steps=40):
        if p == 0:
            return np.zeros_like(y)
        cosines, inverse = self.cosines[:p], np.linalg.inv(self.information[:p, :p])
        J = self.model.J

        def loss(a):
            flat = y * np.exp(-a @ cosines)
            u = flat @ self.model.modes * self.scale
            return J / 2 * np.log((u**2).sum(1)) + a @ self.total[:p], np.stack([flat, u], 2)

        a = np.zeros((len(y), p))
        value, extra = loss(a)
        for _ in range(steps):
            flat, u = extra[:, :, 0], extra[:, :, 1]
            along = (flat * (u * self.scale @ self.model.modes.T)) @ cosines.T
            slope = self.total[:p] - J * along / (u**2).sum(1)[:, None]
            a, value, extra, moved = backtrack(loss, a, value, extra, -slope @ inverse)
            if moved < 1e-5:
                break
        return a @ cosines


def rejected(model, scale, y, z, log_tau, directions):
    u = y * np.exp(-log_tau) @ model.modes * scale
    beta = (directions * (model.power(u) / scale)[:, None]).astype(np.float32)
    surrogates = beta @ model.modes.T.astype(np.float32) * np.exp(log_tau)[:, None].astype(np.float32)
    null, observed = model.products(surrogates, z)[1], model.products(y[:, None], z)[1]
    return ((null >= observed).sum(1) <= LARGEST).astype(float)


def step(model):
    log_tau = np.log(3) / (1 + np.exp(-(model.x - 0.5) / 0.06))
    return log_tau - log_tau.mean()


def job(domain, J, seed, n):
    model = get_model(domain, J)
    fit, log_tau = AmplitudeFit(model), step(model)
    rng = np.random.default_rng([77, J, seed])

    def draw():
        return rng.standard_normal((n, J)) / fit.scale @ model.modes.T * np.exp(log_tau)

    y, z, directions = draw(), draw(), model.directions(rng, n, M)
    exact = rejected(model, fit.scale, y, z, np.repeat(log_tau[None], n, 0), directions)
    out = []
    for p in NUMBERS:
        fitted = fit(y, p)
        fitted -= fitted.mean(1, keepdims=True)
        out.append([rejected(model, fit.scale, y, z, fitted, directions) - exact, ((fitted - log_tau) ** 2).mean(1)])
    out = np.array(out)
    return out.sum(2), (out**2).sum(2), n


if __name__ == "__main__":
    result = {}
    for domain, (J, pairs) in SIZES.items():
        total, squares, n = (sum(x) for x in zip(*run(job, pairs, 100_000 // J, domain, J)))
        rate, error = 0.05 + total[:, 0] / n, np.sqrt(squares[:, 0]) / n
        result[domain] = {"parameters": NUMBERS, "rate": rate, "error": error, "J": J, "pairs": n}
        for p, r, e, squared in zip(NUMBERS, rate, error, total[:, 1] / n):
            print(f"{domain:6s} {p:2d} parameters: {r:.4f} ({e:.4f}), mean squared error of log tau {squared:.4f}", flush=True)
        save("figA_parameters", result)
