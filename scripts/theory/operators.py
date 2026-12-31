"""Anisotropic Laplace-Beltrami operator on a triangle mesh (equation 6), and the metrics used here.

The metric G is given per triangle as a 3 x 3 matrix that is positive definite on the tangent plane:

    Delta_G = |G|^-1/2 div(|G|^1/2 G^-1 grad),    K psi = mu M psi
    K_ij = sum_t A_t |G_t|^1/2 grad(phi_i)' G_t^-1 grad(phi_j),   M_ii = sum_t A_t |G_t|^1/2 / 3
"""

import numpy as np
import scipy.sparse as sp
from scipy.linalg import eigh

from paths import RESULTS
from surface import Psi, f, front_face, front_weight, lam, mass, v

FRONT_BACK = np.array([0, 1.0, 0])


def face_geometry(v, f):
    """Gradients of the three hat functions, area and unit normal of each triangle"""
    p = v[f]
    opposite = np.stack([p[:, 2] - p[:, 1], p[:, 0] - p[:, 2], p[:, 1] - p[:, 0]], 1)
    normal = np.cross(p[:, 1] - p[:, 0], p[:, 2] - p[:, 0])
    twice_area = np.linalg.norm(normal, axis=1)
    normal /= twice_area[:, None]
    return np.cross(normal[:, None], opposite) / twice_area[:, None, None], twice_area / 2, normal


def tangent_frame(normal):
    """Unit tangent vectors along and across the front-back axis"""
    along = FRONT_BACK - (FRONT_BACK * normal).sum(1, keepdims=True) * normal
    along /= np.linalg.norm(along, axis=1, keepdims=True) + 1e-300
    return along, np.cross(normal, along)


def outer(a, b):
    return np.einsum("ti,tj->tij", a, b)


def fem_anisotropic(v, f, G):
    """Stiffness matrix and lumped mass for the metric G"""
    gradient, area, normal = face_geometry(v, f)
    full = G + outer(normal, normal)
    weight = area * np.sqrt(np.linalg.det(full))
    local = weight[:, None, None] * np.einsum("tai,tij,tbj->tab", gradient, np.linalg.inv(full), gradient)
    rows, cols = np.repeat(f, 3, 1).ravel(), np.tile(f, (1, 3)).ravel()
    K = sp.csr_matrix((local.ravel(), (rows, cols)), (len(v), len(v)))
    return K, np.bincount(f.ravel(), np.repeat(weight / 3, 3), len(v))


def modes_of(K, m, J=len(lam)):
    """First J non-constant modes of K psi = mu M psi"""
    scale = 1 / np.sqrt(m)
    H = (sp.diags(scale) @ K @ sp.diags(scale)).toarray()
    mu, U = eigh((H + H.T) / 2, subset_by_index=[0, J], driver="evr")
    return mu[1:], (U * scale[:, None])[:, 1:]


# ---------------------------------------------------------------- metrics that are known


def length_metric():
    """Smoothness length 35 mm at the front and 7 mm at the rear"""
    normal = face_geometry(v, f)[2]
    t = front_weight(v[f].mean(1)[:, 1])
    length = np.exp(t * np.log(35) + (1 - t) * np.log(7))
    return (1 / length**2)[:, None, None] * (np.eye(3)[None] - outer(normal, normal))


def direction_metric():
    """4:1 elongation, along the front-back axis at the front and across it at the rear.
    The geometric mean length is 14 mm everywhere."""
    along, across = tangent_frame(face_geometry(v, f)[2])
    t = front_weight(v[f].mean(1)[:, 1])
    ratio = np.exp((2 * t - 1) * np.log(2))
    g1, g2 = 1 / (14 * ratio) ** 2, 1 / (14 / ratio) ** 2
    return g1[:, None, None] * outer(along, along) + g2[:, None, None] * outer(across, across)


METRICS = {"length": length_metric, "direction": direction_metric}


def known_metric(name):
    """Phi, mu and mass for 'length' or 'direction', computed on first use"""
    path = RESULTS / f"operator_{name}.npz"
    if not path.exists():
        K, m = fem_anisotropic(v, f, METRICS[name]())
        mu, Phi = modes_of(K, m)
        np.savez(path, Phi=Phi, mu=mu, mass=m)
    saved = np.load(path)
    return saved["Phi"], saved["mu"], saved["mass"]


def simulate(rng, P, Phi, mu):
    """P maps from (1 - Delta_G)^-1 applied to white noise"""
    white = rng.standard_normal((P, len(mu)))
    return ((white / (1 + mu)).astype(np.float32) @ Phi.T.astype(np.float32)).astype(float)


# ---------------------------------------------------------------- metrics estimated from a map

N_RATIOS = 9


def smoothness_ratio(i):
    """Phi, mu and mass when the metric differs between rear and front by a factor of 2^(i/2)"""
    path = RESULTS / f"operator_ratio{i}.npz"
    if not path.exists():
        normal = face_geometry(v, f)[2]
        rho = np.where(front_face > 0.5, 2 ** (-i / 4), 2 ** (i / 4))
        K, m = fem_anisotropic(v, f, rho[:, None, None] * (np.eye(3)[None] - outer(normal, normal)))
        mu, Phi = modes_of(K, m)
        np.savez(path, Phi=Phi.astype(np.float32), mu=mu, mass=m)
    saved = np.load(path)
    return saved["Phi"], saved["mu"], saved["mass"]


def estimate_ratio(Y, is_front=front_face == 1, is_rear=front_face == 0):
    """Nearest smoothness_ratio for each map, from its mean squared gradient in each half"""
    gradient, area, _ = face_geometry(v, f)
    ratio = []
    for y in Y:
        energy = (np.einsum("tai,ta->ti", gradient, y[f]) ** 2).sum(1)
        rear = np.average(energy[is_rear], weights=area[is_rear])
        ratio.append(np.log2(rear / np.average(energy[is_front], weights=area[is_front])))
    return np.clip(np.rint(np.array(ratio) / 0.5), 0, N_RATIOS - 1).astype(int)


class MetricEstimator:
    """Metric G estimated from one map, and its modes within the span of the first standard modes.

    The outer product of the gradient is smoothed with a heat kernel (SD 20 mm) and divided by the
    variance of the map.
    """

    def __init__(self, n_modes=1295, width=20.0):
        self.gradient, self.area, normal = face_geometry(v, f)
        self.along, self.across = tangent_frame(normal)
        self.Psi = np.c_[np.full(len(mass), 1 / np.sqrt(mass.sum())), Psi[:, :n_modes]]
        self.kernel = np.exp(-np.r_[0, lam[:n_modes]] * width**2 / 2)[:, None]

    def metric(self, y):
        slope = np.einsum("tai,ta->ti", self.gradient, y[f])
        p, q = (slope * self.along).sum(1), (slope * self.across).sum(1)
        at_vertex = [
            np.bincount(f.ravel(), np.repeat(x * self.area / 3, 3), len(mass)) for x in (p * p, q * q, p * q)
        ]
        S = (self.Psi @ (self.kernel * (self.Psi.T @ np.stack(at_vertex, 1))))[f].mean(1) / y.var()
        S[:, :2] = np.maximum(S[:, :2], 1e-3 * S[:, :2].mean())
        limit = 0.95 * np.sqrt(S[:, 0] * S[:, 1])
        S[:, 2] = np.clip(S[:, 2], -limit, limit)
        a, b, S = self.along, self.across, S[:, :, None, None]
        return S[:, 0] * outer(a, a) + S[:, 1] * outer(b, b) + S[:, 2] * (outer(a, b) + outer(b, a))

    def modes(self, y):
        """Rayleigh-Ritz approximation: Phi, mu and mass"""
        K, m = fem_anisotropic(v, f, self.metric(y))
        A, B = self.Psi.T @ (K @ self.Psi), self.Psi.T @ (m[:, None] * self.Psi)
        mu, C = eigh((A + A.T) / 2, (B + B.T) / 2)
        return self.Psi @ C[:, 1:], mu[1:], m
