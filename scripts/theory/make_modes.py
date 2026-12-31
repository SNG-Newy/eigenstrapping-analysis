"""Geometric eigenmodes of the left fsaverage5 pial surface without the medial wall.

Linear finite elements with a lumped mass matrix and Neumann boundary conditions. The first
2,499 non-constant modes are kept, which is 49 complete eigengroups. Writes modes.npz.
"""

import nibabel as nib
import numpy as np
import scipy.sparse as sp
from scipy.linalg import eigh
from scipy.sparse.csgraph import connected_components

from paths import RESULTS, surface_files

N_MODES = 2499


def load_mesh():
    """Vertices and faces of the largest connected piece outside the medial wall"""
    surface, wall = surface_files()
    surface = nib.load(surface)
    vertices = surface.agg_data("pointset").astype(float)
    faces = surface.agg_data("triangle")
    mask = nib.load(wall).agg_data() > 0

    faces = faces[mask[faces].all(1)]
    used = np.zeros(len(vertices), bool)
    used[faces.ravel()] = True
    start, end = faces[:, [0, 1, 2]].ravel(), faces[:, [1, 2, 0]].ravel()
    edges = sp.coo_matrix((np.ones(len(start)), (start, end)), shape=(len(vertices),) * 2)
    piece = connected_components(edges, directed=False)[1]
    keep = used & (piece == np.bincount(piece[used]).argmax())

    index = -np.ones(len(vertices), int)
    index[keep] = np.arange(keep.sum())
    return vertices[keep], index[faces[keep[faces].all(1)]], keep


def fem(v, f):
    """Stiffness matrix and lumped mass (vertex areas)"""
    edge = [v[f[:, (i + 2) % 3]] - v[f[:, (i + 1) % 3]] for i in range(3)]
    area = 0.5 * np.linalg.norm(np.cross(edge[1], edge[2]), axis=1)
    rows, cols, values = [], [], []
    for i in range(3):
        for j in range(3):
            rows.append(f[:, i])
            cols.append(f[:, j])
            values.append((edge[i] * edge[j]).sum(1) / (4 * area))
    rows, cols, values = (np.concatenate(x) for x in (rows, cols, values))
    stiffness = sp.csr_matrix((values, (rows, cols)), shape=(len(v),) * 2)
    mass = np.bincount(f.ravel(), np.repeat(area / 3, 3), minlength=len(v))
    return stiffness, mass


if __name__ == "__main__":
    v, f, keep = load_mesh()
    stiffness, mass = fem(v, f)
    scale = sp.diags(1 / np.sqrt(mass))
    H = (scale @ stiffness @ scale).toarray()
    lam, U = eigh((H + H.T) / 2, subset_by_index=[0, N_MODES], driver="evr")
    Psi = U / np.sqrt(mass)[:, None]

    error = np.abs(Psi.T @ (mass[:, None] * Psi) - np.eye(N_MODES + 1)).max()
    print(f"{len(v)} vertices, area {mass.sum():.0f} mm2, orthonormal to {error:.1e}")
    np.savez(RESULTS / "modes.npz", Psi=Psi[:, 1:], lam=lam[1:], mass=mass, v=v, f=f, keep=keep)
