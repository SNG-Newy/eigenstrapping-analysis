"""Fig. 4: surrogates and running time of the toolbox, before and after coefficients were rotated.

Run once with each version of the toolbox on the Python path, and say which it is:

    python fig4_timing.py new
    PYTHONPATH=/path/to/old/eigenstrapping python fig4_timing.py old

The last version of the toolbox that rotated the modes is commit b916302.
"""

import contextlib
import io
import sys
import time

import eigenstrapping
import numpy as np
from eigenstrapping import SurfaceEigenstrapping
from eigenstrapping.rotations import rotate_matrix

from paths import RESULTS

MODES = (99, 224, 528, 1224, 2499)
SURROGATES = 1000
REPEATS = {"old": 1, "new": 3}
NULL_SEED = {"old": 100, "new": 200}  # different rotations, to compare the null distributions


def eigenstrap(y, n_modes, **options):
    with contextlib.redirect_stdout(io.StringIO()):
        return SurfaceEigenstrapping(y, evals=lam, emodes=Psi, num_modes=n_modes, **options)


if __name__ == "__main__":
    version = sys.argv[1]
    print(version, "version:", eigenstrapping.__file__)
    if version == "old":
        # that version did not pass `seed` on to the rotations; do so, to compare the same rotations
        SurfaceEigenstrapping.rotate_modes = lambda self, x, gen=True: rotate_matrix(x, seed=self._rs)
    saved = np.load(RESULTS / "modes.npz")
    Psi, lam = saved["Psi"], saved["lam"]
    rng = np.random.default_rng(1)
    x, y = (Psi @ (rng.standard_normal(len(lam)) / lam) for _ in range(2))

    out = {"x": x}
    for name, adjust in (("surrogates", False), ("adjusted", True)):
        out[name] = eigenstrap(x, len(lam), seed=11, resample=adjust)(n=3)
    null = eigenstrap(x, 528, seed=NULL_SEED[version])(n=SURROGATES)
    out["null"] = np.array([np.corrcoef(s, y)[0, 1] for s in null])

    seconds = []
    for n_modes in MODES:
        method = eigenstrap(x, n_modes, seed=0)
        method(n=2)
        runs = []
        for _ in range(REPEATS[version]):
            start = time.perf_counter()
            method(n=SURROGATES)
            runs.append(time.perf_counter() - start)
        seconds.append(np.median(runs))
        print(f"{n_modes} modes: {seconds[-1]:.2f} s", flush=True)
    np.savez(RESULTS / f"fig4_{version}.npz", modes=MODES, seconds=seconds, **out)
