"""Fig. 3A and Table 4: homogeneous maps, with truncation and amplitude adjustment.

Also compares the FWHM estimate with Connectome Workbench, if wb_command is installed.
"""

import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import nibabel as nib
import numpy as np

from nulls import F32, STANDARD, fwhm, groups_for_pair, random_rotation, standardise
from paths import save
from surface import Psi, f, groups, homogeneous_sd, lam, mass, v

SLOPES = (1.0, 1.5, 2.0, 2.5)
PAIRS, SURROGATES = 2000, 199
pool = ThreadPoolExecutor()


def check_fwhm(maps):
    """FWHM of each map next to the estimate from Connectome Workbench"""
    if not shutil.which("wb_command"):
        print("wb_command not found: FWHM check skipped")
        return
    with tempfile.TemporaryDirectory() as folder:
        surface, metric = Path(folder) / "check.L.surf.gii", Path(folder) / "check.L.func.gii"

        def write(path, *arrays):
            arrays = [nib.gifti.GiftiDataArray(x, intent=f"NIFTI_INTENT_{name}") for x, name in arrays]
            nib.save(nib.GiftiImage(darrays=arrays), path)
            subprocess.run(["wb_command", "-set-structure", path, "CORTEX_LEFT"], check=True)

        write(surface, (v.astype(F32), "POINTSET"), (f.astype(np.int32), "TRIANGLE"))
        for y in maps:
            write(metric, (y.astype(F32), "NONE"))
            command = ["wb_command", "-metric-estimate-fwhm", surface, metric, "-whole-file"]
            workbench = subprocess.run(command, capture_output=True, text=True).stdout.strip()
            print(f"FWHM {fwhm(y[None])[0]:.2f} mm, Workbench: {workbench}")


def adjusted_correlation(X, reference, Z):
    """Correlation with Z after each surrogate takes the sorted values in reference"""

    def one(i):
        return reference[i] @ Z[i, np.argsort(X[i])]

    return np.array(list(pool.map(one, range(len(X)))))


def false_positive_rates(Y, Z, seed):
    rs = np.random.RandomState(seed)
    modes = Psi.T.astype(F32)
    beta = ((Y - (Y @ mass)[:, None] / mass.sum()) * mass) @ Psi
    kept = np.arange(len(lam))[None] < STANDARD.ends[groups_for_pair(Y, Z) - 1][:, None]
    n = kept.any(0).sum()
    y, z = standardise(Y), standardise(Z).astype(F32)
    reference = np.sort(y, 1).astype(F32)
    r = np.abs((y * z).sum(1))
    r_kept = np.abs((standardise((beta * kept).astype(F32) @ modes) * z).sum(1))

    names = ("all", "all, adjusted", "truncated", "truncated, matched", "truncated, adjusted")
    count = {name: np.ones(len(Y)) for name in names}
    scaled, B = beta * np.sqrt(lam), np.empty(beta.shape, F32)
    for _ in range(SURROGATES):
        for g in groups:
            B[:, g] = (scaled[:, g] @ random_rotation(len(g), rs)) / np.sqrt(lam[g])
        for name, X in (("all", B @ modes), ("truncated", (B[:, :n] * kept[:, :n]) @ modes[:n])):
            plain = np.abs((standardise(X) * z).sum(1))
            count[name] += plain >= r - 1e-9
            count[f"{name}, adjusted"] += np.abs(adjusted_correlation(X, reference, z)) >= r - 1e-9
            if name == "truncated":
                count["truncated, matched"] += plain >= r_kept - 1e-9
        for _ in range(2):  # used by two unreported variants, drawn to keep the random numbers in step
            rs.permutation(len(mass))
    return {k: float((c / (SURROGATES + 1) <= 0.05 + 1e-12).mean()) for k, c in count.items()}


if __name__ == "__main__":
    rng, result = np.random.default_rng(11), {}
    check_fwhm([(rng.standard_normal(len(lam)) * lam ** (-a / 2)) @ Psi.T for a in SLOPES])
    for a in SLOPES:
        sd = homogeneous_sd(a)
        Y, Z = (
            ((rng.standard_normal((PAIRS, len(lam))) * sd).astype(F32) @ Psi.T.astype(F32)).astype(float)
            for _ in range(2)
        )
        result[a] = false_positive_rates(Y, Z, seed=int(10 * a))
        print(a, result[a], flush=True)
    save("fig3_truncation", result)
