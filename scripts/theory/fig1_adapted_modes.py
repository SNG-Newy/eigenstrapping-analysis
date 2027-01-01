"""Fig. 1E and Table 3: rotation within the modes of the operator that generated the maps (Corollary 3).

Maps are tau (kappa^2 - Laplacian)^-1 W, with a correlation length of 35 mm at the front and 7 mm at
the rear, and tau chosen to give unit variance at each vertex. The assumed ratio of the two lengths
is then mis-stated by multiplying its logarithm by a constant.
"""

import numpy as np
from scipy.linalg import eigh

from make_modes import fem
from nulls import random_rotation
from paths import save
from surface import Psi, f, front, groups, lam, mass, v

PAIRS, SURROGATES = 1500, 300
CONTRASTS = (0.0, 0.5, 0.75, 1.25, 1.5)
KAPPA_FRONT, KAPPA_REAR = 1 / 35.0, 1 / 7.0

scale = 1 / np.sqrt(mass)
laplacian = scale[:, None] * fem(v, f)[0].toarray() * scale[None]
laplacian = (laplacian + laplacian.T) / 2


def operator(contrast):
    """Eigenvalues and modes of kappa^2 - Laplacian, and tau"""
    middle = np.sqrt(KAPPA_FRONT * KAPPA_REAR)
    kappa = np.where(
        front, middle * (KAPPA_FRONT / middle) ** contrast, middle * (KAPPA_REAR / middle) ** contrast
    )
    mu, U = eigh(laplacian + np.diag(kappa**2), subset_by_index=[0, len(lam)], driver="evr")
    Phi = scale[:, None] * U
    return mu, Phi, 1 / np.sqrt(((Phi / mu) ** 2).sum(1))


def false_positive_rate(Y, Z, mu, Phi, tau, s, groups, seed):
    """Y / tau is rotated in the modes Phi. Correlations are weighted by vertex area."""
    rs = np.random.RandomState(seed)
    beta = (Y / tau * mass) @ Phi
    Z = Z - (Z @ mass)[:, None] / mass.sum()
    modes = tau[:, None] * Phi
    gamma = (Z * mass) @ modes
    mean = (mass @ modes) / mass.sum()
    gram = (modes.T @ (mass[:, None] * modes) - mass.sum() * np.outer(mean, mean)).astype(np.float32)
    size_z = np.sqrt((Z**2) @ mass)

    def correlation(B):
        size = np.sqrt(np.einsum("pj,pj->p", B.astype(np.float32) @ gram, B))
        return np.abs(np.einsum("pj,pj->p", B, gamma) / size / size_z)

    r, count = correlation(beta), np.ones(len(Y))
    scaled, B = beta * mu ** (s / 2), np.empty((len(Y), len(mu)))
    for _ in range(SURROGATES):
        for g in groups:
            B[:, g] = (scaled[:, g] @ random_rotation(len(g), rs)) / mu[g] ** (s / 2)
        count += correlation(B) >= r
    return (count / (SURROGATES + 1) <= 0.05).mean()


if __name__ == "__main__":
    rng = np.random.default_rng(9)
    true = operator(1.0)
    mu, Phi, tau = true
    Y, Z = (((rng.standard_normal((PAIRS, len(mu))) / mu) @ Phi.T) * tau for _ in range(2))

    with_constant = [np.array([0])] + [g + 1 for g in groups]
    result = {"standard": false_positive_rate(Y, Z, lam, Psi, np.ones(len(mass)), 1.0, groups, 1)}
    result[1.0] = false_positive_rate(Y, Z, *true, 2.0, with_constant, 2)
    for c in CONTRASTS:
        result[c] = false_positive_rate(Y, Z, *operator(c), 2.0, with_constant, int(10 * c) + 3)
    save("fig1_adapted_modes", result)
    print({k: float(x) for k, x in result.items()})
