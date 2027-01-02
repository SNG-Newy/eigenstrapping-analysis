"""Maps whose amplitude tau and exponent s are fitted to the map itself, on a line and on the cortex.

y = tau(x) L^(-s/2) W with tau = exp(a g(x)) and white noise W. Here x runs from 0 to 1, along the line
or from the rear to the front of the hemisphere, and g is half a cosine. Everything is done in
coordinates with one value per mode:

line   : points of the line, where the modes are cosines
cortex : positions between which the first J modes interpolate. They are the eigenvalues of x in the
         space of these modes, so that multiplication by a function of x stays in the same space.

Run the module to check the estimator and, on the cortex, the multiplication by tau.
"""

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")

from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache

import numpy as np

AMPLITUDE, EXPONENT = TRUE = np.array([0.6, 1.5])
LENGTH = 35  # mm, correlation length of the operator kappa^2 - Laplacian on the cortex
PROCESSES = max(1, (os.cpu_count() or 2) - 2)
F32 = np.float32


def pattern(x):
    return -np.sqrt(2) * np.cos(np.pi * x)


def line(J):
    """Cosine modes on J points, with groups of 1, 3, 5, ... (the last one takes the remainder)"""
    x, j = (np.arange(J) + 0.5) / J, np.arange(J)
    modes = np.sqrt(2 / J) * np.cos(np.pi * np.outer(x, j))
    modes[:, 0] = np.sqrt(1 / J)
    sizes = []
    while sum(sizes) < J:
        n, left = 2 * len(sizes) + 1, J - sum(sizes)
        sizes.append(n if left >= 2 * n + 2 else left)
    return Model(modes, 1 + j.astype(float) ** 2, x, sizes)


def cortical_modes(J):
    """Constant mode and first J - 1 others, eigenvalues of the operator, vertex areas and x"""
    from surface import Psi, lam, mass, v

    modes = np.c_[np.full(len(mass), mass.sum() ** -0.5), Psi[:, : J - 1]]
    x = (v[:, 1] - v[:, 1].min()) / np.ptp(v[:, 1])
    return modes, np.r_[0, lam[: J - 1]] + LENGTH**-2.0, mass, x


def cortex(J):
    """First J modes of fsaverage5, J a square number so that all eigengroups are complete"""
    modes, lam, mass, x = cortical_modes(J)
    position, nodes = np.linalg.eigh(modes.T @ ((mass * x)[:, None] * modes))
    return Model(nodes.T, lam, position, 2 * np.arange(round(J**0.5)) + 1, nodes)


@lru_cache(maxsize=None)
def get_model(domain, J):
    return {"line": line, "cortex": cortex}[domain](J)


def run(job, pairs, batch, *arguments):
    """Results of job(*arguments, seed, batch) for enough seeds to reach the number of pairs"""
    with ProcessPoolExecutor(PROCESSES) as pool:
        jobs = pairs // batch
        yield from pool.map(job, *([a] * jobs for a in arguments), range(jobs), [batch] * jobs)


class Model:
    """modes : value of each mode (column) at each of the J coordinates, an orthogonal matrix"""

    def __init__(self, modes, lam, x, sizes, nodes=None):
        self.J, self.modes, self.lam, self.x, self.nodes = len(lam), modes, lam, x, nodes
        self.log_lam, self.g = np.log(lam), pattern(x)
        self.sizes = np.array(sizes)
        self.starts = np.r_[0, np.cumsum(self.sizes)[:-1]]
        self.group = np.repeat(np.arange(len(self.sizes)), self.sizes)
        assert len(self.group) == self.J
        self.inverse_information = np.linalg.inv(self.information(TRUE))[:2, :2]

    def synthesis(self, a, s):
        """Matrix from scaled coefficients to the map, U^-1"""
        return np.exp(a * self.g)[:, None] * self.modes * self.lam ** (-s / 2)

    def information(self, theta):
        """Fisher information of a, s and the log of the variance"""
        V = self.synthesis(*theta)
        C = V @ V.T
        gC = self.g[:, None] * C
        slopes = [np.linalg.solve(C, d) for d in (gC + gC.T, -(V * self.log_lam) @ V.T, C)]
        return np.array([[0.5 * np.sum(p * q.T) for q in slopes] for p in slopes])

    def scaled(self, y, theta):
        """Scaled coefficients of each map (row), for the a and s in each row of theta"""
        flat = y * np.exp(-theta[:, :1] * self.g)
        return flat @ self.modes * np.exp(theta[:, 1:] / 2 * self.log_lam)

    def maps(self, u, theta):
        """Maps from scaled coefficients, (pairs, maps per pair, J)"""
        beta = u * np.exp(-theta[:, 1:] / 2 * self.log_lam).astype(u.dtype)[:, None]
        return beta @ self.modes.T.astype(u.dtype) * np.exp(theta[:, :1] * self.g).astype(u.dtype)[:, None]

    def draw(self, rng, n, theta=TRUE):
        return rng.standard_normal((n, self.J)) @ self.synthesis(*theta).T

    def fit(self, y, steps=40):
        """Maximum likelihood estimate of a and s for each row of y, by Fisher scoring"""
        theta = np.repeat([[0.0, 1.0]], len(y), 0)

        def loss(theta):
            u = self.scaled(y, theta)
            log_det = theta @ np.array([-self.g.sum(), self.log_lam.sum() / 2])
            return self.J / 2 * np.log((u**2).sum(1)) - log_det, u

        value, u = loss(theta)
        for _ in range(steps):
            power = (u**2).sum(1)
            flat = y * np.exp(-theta[:, :1] * self.g) * self.g
            along_a = (flat @ self.modes * np.exp(theta[:, 1:] / 2 * self.log_lam) * u).sum(1)
            slope_a = self.g.sum() - self.J * along_a / power
            slope_s = self.J / 2 * (u**2 @ self.log_lam) / power - self.log_lam.sum() / 2
            step = -np.stack([slope_a, slope_s], 1) @ self.inverse_information
            theta, value, u, moved = backtrack(loss, theta, value, u, step)
            if moved < 1e-7:
                break
        return theta

    def directions(self, rng, n, M):
        """Uniformly distributed unit vectors in each group, (n, M, J)"""
        e = rng.standard_normal((n, M, self.J), dtype=F32)
        return e / np.sqrt(np.add.reduceat(e**2, self.starts, axis=2))[:, :, self.group]

    def power(self, u):
        """Norm of the scaled coefficients of each group, repeated for each of its modes"""
        return np.sqrt(np.add.reduceat(u**2, self.starts, axis=-1))[..., self.group]

    def products(self, X, z):
        """|<x, z>| and |r| for maps X (pairs, maps per pair, J) and z (pairs, J)"""
        constant = self.modes[:, 0]
        z = z - (z @ constant)[:, None] * constant
        mean, product = X @ constant, np.einsum("nmi,ni->nm", X, z)
        centred = np.sqrt((X**2).sum(2) - mean**2)
        return np.abs(product), np.abs(product) / centred / np.linalg.norm(z, axis=1)[:, None]

    def counts(self, y, z, theta, directions):
        """Number of surrogates at least as large as the map, for |<y, z>| and for |r|"""
        u = (directions * self.power(self.scaled(y, theta))[:, None]).astype(F32)
        null, observed = self.products(self.maps(u, theta), z), self.products(y[:, None], z)
        return np.array([(a >= b).sum(1) for a, b in zip(null, observed)])


def backtrack(loss, theta, value, extra, step):
    """Halve the step of each map until its loss does not increase"""
    size = np.ones(len(theta))
    for _ in range(12):
        new_value, new_extra = loss(theta + size[:, None] * step)
        worse = ~(new_value <= value + 1e-10)
        if not worse.any():
            break
        size[worse] /= 2
    size[worse] = 0
    theta = theta + size[:, None] * step
    value = np.where(worse, value, new_value)
    extra = np.where(worse.reshape(-1, *[1] * (extra.ndim - 1)), extra, new_extra)
    return theta, value, extra, np.abs(size[:, None] * step).max()


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    for name, sizes in (("line", (24, 48, 96)), ("cortex", (100, 225, 400))):
        for J in sizes:
            model = get_model(name, J)
            theta = model.fit(model.draw(rng, 5000))
            print(f"{name} J={J}: bias {(theta - TRUE).mean(0).round(4)}, SD {theta.std(0).round(4)}", end=", ")
            print("from the information", np.sqrt(np.diag(model.inverse_information)).round(4))
            if name == "cortex":
                modes, _, mass, x = cortical_modes(J)
                b = rng.standard_normal((J, 50)) * model.lam[:, None] ** (-EXPONENT / 2)
                tau = np.exp(AMPLITUDE * pattern(x))[:, None]
                at_vertices = modes.T @ ((mass[:, None] * tau) * (modes @ b))
                here = model.nodes @ (np.exp(AMPLITUDE * model.g)[:, None] * (model.modes @ b))
                error = np.linalg.norm(here - at_vertices) / np.linalg.norm(at_vertices)
                print(f"   multiplying by tau here or at the vertices differs by {100 * error:.2f}%")
