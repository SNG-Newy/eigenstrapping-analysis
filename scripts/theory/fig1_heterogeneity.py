"""Fig. 1B and Table 3: false positive rate against the degree of heterogeneity (Theorem 4, Corollary 1).

Coefficients are Gaussian with covariance P(A) + epsilon (A - P(A)), where P averages the variance
within each eigengroup, so epsilon = 0 is homogeneous. A is the covariance of a lattice field with
exponent 2.7 at the front and 1.0 at the rear, or the reverse for the opposite pattern.
"""

import numpy as np

from lattice import displacements, kernel
from nulls import coefficient_test
from paths import save
from surface import Psi, front, groups, lam, mass

PAIRS, SURROGATES = 6000, 300
CONDITIONS = (
    [("same pattern", e, e) for e in (0.15, 0.3, 0.45, 0.6, 0.8, 1.0)]
    + [("rotated map only", e, 0) for e in (0.5, 1.0)]
    + [("other map only", 0, e) for e in (0.5, 1.0)]
    + [("opposite pattern", e, e) for e in (0.3, 0.6, 1.0)]
)


def half_covariance(exponent, half, lag):
    """Covariance of the modal coefficients of a lattice field restricted to one half"""
    k = kernel(2 * exponent)
    C = (k / k[0, 0, 0]).astype(np.float32).ravel()[lag[np.ix_(half, half)]]
    W = (mass[:, None] * Psi).astype(np.float32)[half]
    return W.T @ (C @ W)


def homogeneous_part(A):
    return np.diag(np.concatenate([np.full(len(g), np.diag(A)[g].mean()) for g in groups]))


def root(A):
    A = (A + A.T).astype(float) / 2
    w, U = np.linalg.eigh(A)
    return U * np.sqrt(np.clip(w, 0, None))


def simulate(rng, A, epsilon):
    C = (1 - epsilon) * homogeneous_part(A) + epsilon * A
    return rng.standard_normal((PAIRS, len(lam))) @ root(C).T


if __name__ == "__main__":
    lag = displacements()
    smooth_front = (half_covariance(2.7, front, lag) + half_covariance(1.0, ~front, lag)).astype(float)
    smooth_rear = (half_covariance(1.0, front, lag) + half_covariance(2.7, ~front, lag)).astype(float)
    del lag

    rng, result = np.random.default_rng(3), {}
    for i, (name, e_y, e_z) in enumerate(CONDITIONS):
        beta = simulate(rng, smooth_front, e_y)
        gamma = simulate(rng, smooth_rear if name == "opposite pattern" else smooth_front, e_z)
        p, _, _ = coefficient_test(beta, gamma, lam, groups, s=0.0, M=SURROGATES, seed=i)
        result[name, e_y, e_z] = (p <= 0.05).mean()
        print(f"{name:18s} {e_y:4.2f} {e_z:4.2f}  FPR {result[name, e_y, e_z]:.4f}", flush=True)
    save("fig1_heterogeneity", result)
