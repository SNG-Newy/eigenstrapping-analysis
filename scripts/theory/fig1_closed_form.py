"""Fig. 1A and Table 3: conservation of gradient energy (Proposition 1) and the closed form (Theorem 2).

2,000 surrogates of the gene expression map are made with the rotation functions of the toolbox. Their
inner products with the Neurosynth gradient are compared with 200,000 draws from the closed form,
which needs no rotations.
"""

import nibabel as nib
import numpy as np
from eigenstrapping.rotations import rotate_matrix
from eigenstrapping.utils import eigen_decomposition, transform_to_ellipsoid, transform_to_spheroid
from joblib import Parallel, delayed
from scipy.stats import ks_2samp

from paths import cognitive_map_file, gene_map_file, save
from surface import Psi, groups, keep, lam, mass

N_SURROGATES, N_CLOSED = 2000, 200_000

genes = nib.load(gene_map_file()).agg_data()[keep]
terms = np.loadtxt(cognitive_map_file())[keep]
valid = np.isfinite(genes) & np.isfinite(terms) & (genes != 0)
y, z = (np.where(valid, x, x[valid].mean()) for x in (genes, terms))
y, z = y - y.mean(), z - z.mean()
beta = eigen_decomposition(y, Psi).squeeze()


def energy(beta):
    """Gradient energy in each eigengroup"""
    return np.array([(lam[g] * beta[g] ** 2).sum() for g in groups])


def surrogate(seed):
    """Inner product and correlation with z, energy per group, and SD of one surrogate"""
    np.random.seed(seed)
    modes = np.zeros_like(Psi)
    for g in groups:
        sphere = transform_to_spheroid(lam[g], Psi[:, g])
        modes[:, g] = transform_to_ellipsoid(lam[g], rotate_matrix(sphere, seed=np.random.randint(2**31)))
    x = beta @ modes.T
    return x @ z, np.corrcoef(x, z)[0, 1], energy(Psi.T @ (mass * x)), x.std()


if __name__ == "__main__":
    out = Parallel(-1)(delayed(surrogate)(i) for i in range(N_SURROGATES))
    product, r, energies, sd = (np.array(x) for x in zip(*out))

    # Theorem 2: sum over groups of |D^1/2 beta| |D^-1/2 gamma| T, with (T + 1) / 2 ~ Beta
    gamma = Psi.T @ z
    size = np.array([len(g) for g in groups])
    weight = np.array(
        [
            np.linalg.norm(np.sqrt(lam[g]) * beta[g]) * np.linalg.norm(gamma[g] / np.sqrt(lam[g]))
            for g in groups
        ]
    )
    T = 2 * np.random.default_rng(0).beta((size - 1) / 2, (size - 1) / 2, size=(N_CLOSED, len(size))) - 1
    closed = T @ weight
    closed_r = closed / (len(z) * z.std() * np.sqrt((sd**2).mean()))

    result = {
        "surrogates": product,
        "closed": closed,
        "energy_error": np.abs(energies / energy(beta) - 1).max(),
        "sd_ratio": product.std() / np.sqrt((weight**2 / size).sum()),
        "ks_p": ks_2samp(product, closed).pvalue,
        "sd_r_closed": closed_r.std(),
        "sd_r_surrogates": r.std(),
    }
    save("fig1_closed_form", result)
    print({k: float(x) for k, x in result.items() if np.ndim(x) == 0})
