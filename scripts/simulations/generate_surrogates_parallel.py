"""
Generates surrogates on simulated GRFs on the surface of fsaverage5 with a
specified correlation for use in "ground truth" testing of spatial null models.
Run from the top-level directory of the repository.
"""

from pathlib import Path

import numpy as np
from joblib import Parallel, delayed
from neuromaps import datasets, images

from eigenstrapping import SurfaceEigenstrapping
from eigenstrapping.geometry import calc_surface_eigenmodes
from eigenstrapping.stats import compare_maps

FSVERTS = 10242
N_SIM = 1000
N_PERMS = 1000
N_MODES = [
    2500, 2500, 2500, 1500, 500, 10, 3, 3, 3
]
ALPHAS = [
    0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0, 3.5, 4.0
]
N_ALPHAS = len(ALPHAS)
NPROC = 32
SIMDIR = Path('datasets/simulated').resolve()
OUTDIR = Path('eigenstrapping_analysis/results/simulations').resolve()


def load_sim(name, alpha, seed, mask):
    """
    Loads the left hemisphere of a simulated map, without the medial wall
    """
    data = np.loadtxt(SIMDIR / f'alpha-{alpha:0.1f}' / f'{name}_{seed:04d}.txt')[:FSVERTS]
    data[~mask] = np.nan

    return data


def gen_surrs(emodes, evals, mask, num_modes, alpha, seed):
    """
    Returns the p-value of one pair of simulated maps
    """
    x = load_sim('x', alpha, seed, mask)
    y = load_sim('y', alpha, seed, mask)

    eigen = SurfaceEigenstrapping(
        data=x,
        emodes=emodes,
        evals=evals,
        num_modes=num_modes,
        n_jobs=1,
        resample=False
    )
    surrs = eigen(n=N_PERMS)
    corr, pval = compare_maps(x, y, nulls=surrs)

    return pval


if __name__ == '__main__':
    fsaverage = datasets.fetch_fsaverage(density='10k')
    surface = str(fsaverage['pial'].L)
    mask = images.load_data(str(fsaverage['medial'].L)).astype(np.bool_)
    evals, emodes = calc_surface_eigenmodes(surface, mask, num_modes=max(N_MODES), use_cholmod=True)

    pvals = np.zeros((N_ALPHAS, N_SIM))
    for i, alpha in enumerate(ALPHAS):
        pvals[i] = Parallel(n_jobs=NPROC)(
            delayed(gen_surrs)(
                emodes, evals, mask, N_MODES[i], alpha, seed=n
            ) for n in range(N_SIM)
        )

    OUTDIR.mkdir(parents=True, exist_ok=True)
    np.save(OUTDIR / 'eigen_pvals.npy', pvals)
