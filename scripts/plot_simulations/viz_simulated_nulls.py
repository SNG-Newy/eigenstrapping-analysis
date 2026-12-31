"""
Plots the false positive rate against spatial autocorrelation for each number
of modes. Run from the top-level directory of the repository.
"""

from pathlib import Path

import numpy as np
import matplotlib.pyplot as plt

ALPHAS = [
    0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0,
]
RESDIR = Path('eigenstrapping_analysis/results/simulations').resolve()
npairs = 1000
nmodes = [3, 5, 8]
n = 0
for g in range(32):
    n += 2*g + 1
    if g <= 2:
        continue
    nmodes.append(n-1)

p = np.sum(
    np.array(
        [
            [
                np.loadtxt(RESDIR / f'eigen_pvals_alpha-{alpha:0.1f}_modes-{nmode}.txt')
                for nmode in nmodes
            ] for alpha in ALPHAS
        ]
    ) <= 0.05, axis=2
) / npairs

for i, nmode in enumerate(nmodes):
    plt.plot(np.arange(0, 3.5, 0.5), p[:, i], label=f'{nmode} modes')
plt.ylim([0, 0.25])
plt.xlabel('alpha')
plt.ylabel('FPR (P(p) < 0.05)')
plt.legend(loc=0)
plt.show()
