"""Eigenstrapping tests, vectorised over many pairs of maps.

Every test rotates the modal coefficients within eigengroups, as the toolbox does, and compares the
observed |r| with the |r| of the surrogates: p = (1 + number at least as large) / (M + 1).
"""

import numpy as np
import scipy.sparse as sp
from scipy.stats import special_ortho_group

from operators import face_geometry, tangent_frame
from surface import Psi, f, front_face, groups, lam, mass, v

RADIUS = 67  # mm, of the sphere that gives each eigengroup its wavelength
F32 = np.float32

edges = np.unique(np.sort(np.vstack([f[:, [0, 1]], f[:, [1, 2]], f[:, [2, 0]]]), 1), axis=0)
edge_length = np.linalg.norm(v[edges[:, 0]] - v[edges[:, 1]], axis=1)


def rate(p):
    """Share of p-values at or below 0.05"""
    return float((p <= 0.05 + 1e-9).mean())


def random_rotation(n, rs):
    """Uniformly distributed rotation in n dimensions, or a random sign when n = 1"""
    if n == 1:
        return np.array([[rs.choice([-1.0, 1.0])]])
    return special_ortho_group.rvs(n, random_state=rs)


def unit(X):
    """Rows scaled to unit length"""
    return X / np.linalg.norm(X, axis=-1, keepdims=True)


def standardise(X):
    """Rows centred and scaled to unit length, so that the product of two rows is their correlation"""
    X = X - X.mean(1, keepdims=True)
    return X / np.sqrt((X**2).sum(1, keepdims=True))


# ---------------------------------------------------------------- choosing the number of modes


def fwhm(Y):
    """Smoothness of each map in mm, from differences between neighbouring vertices"""
    neighbour = ((Y[:, edges[:, 0]] - Y[:, edges[:, 1]]) ** 2).mean(1)
    return edge_length.mean() * np.sqrt(-2 * np.log(2) / np.log(1 - neighbour / (2 * Y.var(1))))


def groups_kept(width, multiple=2.0):
    """Number of groups whose wavelength is at least `multiple` times the FWHM, and at least one"""
    degree = np.arange(1, len(groups) + 1)
    wavelength = 2 * np.pi * RADIUS / np.sqrt(degree * (degree + 1.0))
    return np.maximum((wavelength[None] >= multiple * width[:, None]).sum(1), 1)


def groups_for_pair(Y, Z, multiple=2.0):
    return groups_kept((fwhm(Y) + fwhm(Z)) / 2, multiple)


# ---------------------------------------------------------------- tests


def coefficient_test(beta, gamma, lam, groups, s=1.0, M=1000, seed=0, chunk=250):
    """p-values from modal coefficients alone (rows are pairs), with the observed and surrogate r"""
    rs = np.random.RandomState(seed)
    product, power = np.zeros((len(beta), M)), np.zeros((len(beta), M))
    for g in groups:
        scale = lam[g] ** (s / 2)
        u, w = beta[:, g] * scale, gamma[:, g] / scale
        for start in range(0, M, chunk):
            n = min(chunk, M - start)
            X = np.matmul(u[None], special_ortho_group.rvs(len(g), size=n, random_state=rs))
            product[:, start : start + n] += np.einsum("qpn,pn->pq", X, w)
            power[:, start : start + n] += np.einsum("qpn,qpn,n->pq", X, X, 1 / scale**2)
    size_z = np.sqrt((gamma**2).sum(1))
    r = (beta * gamma).sum(1) / np.sqrt((beta**2).sum(1)) / size_z
    null = product / np.sqrt(power) / size_z[:, None]
    return (1 + (np.abs(null) >= np.abs(r)[:, None] - 1e-12).sum(1)) / (M + 1), r, null


class Basis:
    """Modes Phi (columns), eigenvalues mu, vertex masses and groups. Default: standard operator"""

    def __init__(self, Phi=Psi, mu=lam, mass=mass, groups=groups, centre=True):
        self.Phi, self.mu, self.mass, self.groups, self.centre = Phi, mu, mass, groups, centre
        self.ends = np.array([g[-1] + 1 for g in groups])

    def coefficients(self, Y):
        if self.centre:
            Y = Y - (Y @ self.mass)[:, None] / self.mass.sum()
        return ((Y * self.mass).astype(F32) @ self.Phi.astype(F32)).astype(float)


STANDARD = Basis()


def map_test(Y, Zs, basis=STANDARD, s=1.0, M=99, seed=0, keep=None, check=None):
    """Randomise each map in Y and compare it with the same row of each array in the list Zs.

    keep  : number of groups kept in the surrogates of each pair, or None for all. The observed r
            always uses the full maps.
    check : a HomogeneityTest, to test Y with the same surrogates
    Returns p-values under the keys 0, 1, ... for each entry of Zs, and 'regions' and 'halves' for
    the homogeneity test.
    """
    rs = np.random.RandomState(seed)
    J = len(basis.mu)
    beta = basis.coefficients(Y)
    if keep is not None:
        kept = np.arange(J)[None] < basis.ends[keep - 1][:, None]
        beta, J = beta * kept, kept.any(0).sum()
    modes = basis.Phi.T.astype(F32)[:J]
    y, Zs = standardise(Y).astype(F32), [standardise(Z).astype(F32) for Z in Zs]
    observed = [np.abs((y * z).sum(1)) for z in Zs]
    count = [np.ones(len(Y)) for _ in Zs]
    features = [check.features(beta[:, :J].astype(F32) @ modes)] if check else []

    scale = basis.mu ** (s / 2)
    u, B = beta * scale, np.zeros((len(Y), J), F32)
    for _ in range(M):
        for g in basis.groups:
            if g[0] < J:
                B[:, g] = (u[:, g] @ random_rotation(len(g), rs)) / scale[g]
        X = B @ modes
        x = standardise(X)
        for c, z, o in zip(count, Zs, observed):
            c += np.abs((x * z).sum(1)) >= o - 1e-7
        if check:
            features.append(check.features(X))
    out = {i: c / (M + 1) for i, c in enumerate(count)}
    return {**out, **check.p_values(features)} if check else out


def false_positive_rate(Y, Z, basis=STANDARD, **options):
    return rate(map_test(Y, [Z], basis, **options)[0])


def map_test_by_cell(Y, Zs, cell, get_basis, seed, keep=None, **options):
    """map_test for pairs that do not share a basis: pair i uses get_basis(cell[i])"""
    out = {}
    for c in np.unique(cell):
        rows = np.where(cell == c)[0]
        kept = None if keep is None else keep[rows]
        p = map_test(Y[rows], [Z[rows] for Z in Zs], get_basis(c), seed=seed + c, keep=kept, **options)
        for k, x in p.items():
            out.setdefault(k, np.zeros(len(Y)))[rows] = x
    return out


# ---------------------------------------------------------------- homogeneity test (Corollary 4)


class HomogeneityTest:
    """Compares local variance and gradient energy of a map with those of its surrogates.

    regions : log variance, and log gradient energy along and across the front-back axis, in each
              of 24 regions
    halves  : log ratio of gradient energy between front and rear
    """

    def __init__(self, n_regions=24):
        from sklearn.cluster import KMeans

        gradient, area, normal = face_geometry(v, f)
        rows = np.repeat(np.arange(len(f)), 3)

        def slope(direction):
            values = np.einsum("tai,ti->ta", gradient, direction).ravel().astype(F32)
            return sp.csr_matrix((values, (rows, f.ravel())), (len(f), len(v)))

        def total(label, weight, n):
            return sp.csr_matrix((weight.astype(F32), (label, np.arange(len(label)))), (n, len(label)))

        self.along, self.across = (slope(e) for e in tangent_frame(normal))
        region = KMeans(n_regions, n_init=4, random_state=0).fit_predict(v)
        self.face_regions = total(region[f[:, 0]], area, n_regions)
        self.vertex_regions = total(region, mass, n_regions)
        self.halves = total((front_face <= 0.5).astype(int), area, 2)

    def features(self, X):
        X = (X - (X @ mass.astype(F32))[:, None] / F32(mass.sum())).T
        along, across = (self.along @ X) ** 2, (self.across @ X) ** 2
        half = self.halves @ (along + across)
        regions = np.r_[self.vertex_regions @ (X**2), self.face_regions @ along, self.face_regions @ across]
        return np.log(regions).T, np.log(half[0] / half[1])

    @staticmethod
    def p_values(features):
        """features: one entry per set of maps, the data first and then the surrogates"""

        def z(Q):
            return (Q - Q.mean(0)) / Q.std(0)

        def rank(S):
            return (1 + (S[1:] >= S[:1] * (1 - 1e-9)).sum(0)) / len(S)

        regions, halves = (np.array(x) for x in zip(*features))
        return {"regions": rank((z(regions) ** 2).sum(2)), "halves": rank(np.abs(z(halves)))}
