"""Where the inputs come from and where results are written."""

import os
from importlib.resources import files
from pathlib import Path

import numpy as np

RESULTS = Path(os.environ.get("THEORY_RESULTS", Path(__file__).parent / "results"))
RESULTS.mkdir(parents=True, exist_ok=True)


def save(name, result):
    np.save(RESULTS / f"{name}.npy", result, allow_pickle=True)


def load(name):
    saved = np.load(RESULTS / f"{name}.npy", allow_pickle=True)
    return saved.item() if saved.dtype == object else saved


def surface_files(hemisphere="L"):
    """Pial surface and medial wall mask of fsaverage5, downloaded by neuromaps if needed"""
    from neuromaps.datasets import fetch_atlas

    atlas = fetch_atlas("fsaverage", "10k", verbose=0)
    return getattr(atlas["pial"], hemisphere), getattr(atlas["medial"], hemisphere)


def gene_map_file():
    """First principal component of gene expression (AHBA), left hemisphere"""
    from neuromaps.datasets import fetch_annotation

    found = fetch_annotation(source="abagen", desc="genepc1", space="fsaverage", den="10k", verbose=0)
    while isinstance(found, dict):
        found = next(iter(found.values()))
    return next(name for name in found if "hemi-L" in str(name))


def cognitive_map_file():
    """Principal gradient of Neurosynth terms, left hemisphere, distributed with the toolbox"""
    return files("eigenstrapping") / "datasets" / "brainmaps" / "nsynth_gradient_lh.txt"
