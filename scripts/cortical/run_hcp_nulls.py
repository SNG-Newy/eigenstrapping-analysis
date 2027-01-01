import os.path as op
from pathlib import Path
import numpy as np

from brainspace.null_models.variogram import SampledSurrogateMaps
from eigenstrapping_analysis.utils import (
    get_rootdir, MSEED, join, save_npy, load_npy
)

from eigenstrapping.stats import compare_maps

ROOTDIR = get_rootdir()
DATADIR = Path(ROOTDIR, 'datasets', 'cortical').resolve()
MASKDIR = Path(DATADIR, 'masks').resolve()
OUTDIR = Path(ROOTDIR, 'results', 'cortical', parents=True, exist_ok=True).resolve()

nsurrs = 1000
seed = MSEED

def paired_variograms(model, brain_map, *null_sets):
    """
    Variograms of a map and of the nulls in each set. Each one is evaluated at a
    random sample of vertices, which the map and the nulls in the same position
    of each set have in common.

    Returns an array of shape (1 + number of sets, number of nulls, model.nh),
    where the map is first.
    """
    curves = []
    for nulls in zip(*null_sets):
        rows = model.sample(brain_map.size)
        distance = model._dist[rows]
        near = distance < np.percentile(distance, model.pv)
        for values in (brain_map, *nulls):
            v = model.compute_variogram(model._check_map(values), rows)
            curves.append(model.smooth_variogram(distance[near], v[near]))
    
    return np.reshape(curves, (-1, 1 + len(null_sets), model.nh)).swapaxes(0, 1)

# necessary files
D = join(DATADIR, 'distmat', 'distmat_32k.npy')
index = join(DATADIR, 'distmat', 'index_32k.npy')
hcp_data = load_npy(join(DATADIR, 'HCP_functional', 'space-fsLR_den-32k_hemi-lh_S255-ALLTASKS.npy'))
rand_nulls = load_npy(join(OUTDIR, 'hcp_random_nulls.npy'))
eigen_nulls = load_npy(join(OUTDIR, 'hcp_eigen_nulls.npy'))

# first and second subjects in EMOTION_FACES_SHAPES
hcp_data_source = hcp_data[0][0]
hcp_data_target = hcp_data[0][1]

# correlate target & surrogates
corr, _, rand_corrs = compare_maps(hcp_data_source, hcp_data_target, nulls=rand_nulls, return_nulls=True)
_, _, eigen_corrs = compare_maps(hcp_data_source, hcp_data_target, nulls=eigen_nulls, return_nulls=True)

# variograms of the map, the random nulls and the eigenstrapping nulls
model = SampledSurrogateMaps(nh=40, random_state=seed).fit(D, index)
var_map, surr_rand, surr_eigen = paired_variograms(
    model, hcp_data_source, rand_nulls[:nsurrs], eigen_nulls[:nsurrs])
emp_var = var_map.mean(axis=0)
u0 = model.h

# save for later
save_npy(join(OUTDIR, 'hcp_source_target_corr.npy'), corr)
save_npy(join(OUTDIR, 'hcp_random_corrs.npy'), rand_corrs)
save_npy(join(OUTDIR, 'hcp_eigen_corrs.npy'), eigen_corrs)
save_npy(join(OUTDIR, 'hcp_u0.npy'), u0)
save_npy(join(OUTDIR, 'hcp_emp_var.npy'), emp_var)
save_npy(join(OUTDIR, 'hcp_rand_nulls_var.npy'), surr_rand)
save_npy(join(OUTDIR, 'hcp_eigen_nulls_var.npy'), surr_eigen)

print('saved HCP analysis files to {}\n'.format(OUTDIR))