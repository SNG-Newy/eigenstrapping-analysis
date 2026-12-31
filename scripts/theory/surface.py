"""The surface, its modes and eigengroups, shared by every script. Run make_modes.py first."""

import numpy as np
from eigenstrapping.utils import _get_eigengroups

from paths import RESULTS

if not (RESULTS / "modes.npz").exists():
    raise SystemExit("modes.npz not found: run make_modes.py first")

_saved = np.load(RESULTS / "modes.npz")
Psi, lam, mass, v, f, keep = (_saved[k] for k in ("Psi", "lam", "mass", "v", "f", "keep"))
groups = _get_eigengroups(Psi, True)

# front half of the hemisphere; front_face is the share of each triangle's corners in it
front = v[:, 1] > np.median(v[:, 1])
front_face = front[f].mean(1)


def front_weight(y):
    """Smooth step from 0 at the rear to 1 at the front, for front-back coordinates y in mm"""
    return 1 / (1 + np.exp(-(y - np.median(v[:, 1])) / 5.0))


def homogeneous_sd(slope, groups=groups):
    """SD of each coefficient so that power falls as lambda^-slope from group to group, while the
    scaled coefficients have equal variance within a group. Such maps are strictly homogeneous."""
    return np.concatenate([np.sqrt((lam[g] ** (1 - slope)).mean() / lam[g]) for g in groups])
