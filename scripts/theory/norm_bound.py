"""Section 2.4: how far the norm of a surrogate can move when s = 1.

Rotation conserves the gradient energy of each eigengroup, so the power of the map in a group changes
by at most a factor kappa, the largest eigenvalue of the group over the smallest. This script finds
kappa on six template meshes, then compares the bound with rotations of the gene expression map.
"""

import nibabel as nib
import numpy as np
import scipy.sparse as sp
from neuromaps.datasets import fetch_atlas
from scipy.sparse.linalg import eigsh

from make_modes import N_MODES, fem, load_mesh
from paths import gene_map_file, save
from surface import Psi, groups, keep, lam, mass

MESHES = (("fsaverage", "10k", "pial"), ("fsaverage", "10k", "white"), ("fsLR", "32k", "midthickness"))
SURROGATES = 20_000


def eigenvalues(v, f):
    """The first non-constant eigenvalues of the Laplace-Beltrami operator"""
    stiffness, mass = fem(v, f)
    scale = sp.diags(1 / np.sqrt(mass))
    H = (scale @ stiffness @ scale).tocsc()
    values = eigsh((H + H.T) / 2, k=N_MODES + 1, sigma=-1e-4, return_eigenvectors=False)
    return np.sort(values)[1:]


def spread(lam):
    """Largest over smallest eigenvalue in each group"""
    return np.array([lam[g].max() / lam[g].min() for g in groups])


if __name__ == "__main__":
    order, kappa = np.arange(1, len(groups) + 1), {}
    for name, density, surface in MESHES:
        atlas = fetch_atlas(name, density, verbose=0)
        for side in "LR":
            mesh = load_mesh(getattr(atlas[surface], side), getattr(atlas["medial"], side))
            k = kappa[name, surface, side] = spread(eigenvalues(*mesh[:2]))
            print(name, surface, side, f"{len(mesh[0])} vertices, kappa", k[[0, 1, 4, 9, 19, 48]].round(3))
    print(f"largest (kappa - 1) x group number: {max(((k - 1) * order).max() for k in kappa.values()):.3f}")

    y = nib.load(gene_map_file()).agg_data()[keep].astype(float)
    y = np.where(np.isfinite(y) & (y != 0), y, y[np.isfinite(y) & (y != 0)].mean())
    beta = Psi.T @ (mass * (y - np.average(y, weights=mass)))
    share = np.array([(beta[g] ** 2).sum() for g in groups]) / (beta**2).sum()
    k = spread(lam)

    rng, power = np.random.default_rng(0), np.zeros(SURROGATES)
    for g in groups:
        q = rng.standard_normal((SURROGATES, len(g)))
        q /= np.linalg.norm(q, axis=1, keepdims=True)
        power += (lam[g] * beta[g] ** 2).sum() * (q**2 / lam[g]).sum(1)
    ratio = np.sqrt(power / (beta**2).sum())

    result = {
        "kappa": kappa,
        "share_first_group": share[0],
        "bound": (np.sqrt((share / k).sum()), np.sqrt((share * k).sum())),
        "range": (ratio.min(), ratio.max()),
        "mean": ratio.mean(),
        "sd": ratio.std(),
    }
    save("norm_bound", result)
    print({name: np.round(x, 3).tolist() for name, x in result.items() if name != "kappa"})
