"""Fig. 6: false positive rate and power of the automatic test."""

import numpy as np
from matplotlib.collections import PolyCollection

from fig6_automatic import LARGE, SAME_LENGTH, SAME_SD, SMALL
from map_pairs import rejection_rates
from paths import RESULTS, load
from plot_fig5 import lateral_faces
from plotting import BLUE, GREY, ORANGE, RED, ci95, finish, nominal, plt, style
from surface import v

TESTS = (
    ("one map randomised, $s$ = 1", RED, "v"),
    ("larger $p$-value", ORANGE, "^"),
    ("automatic test", BLUE, "o"),
)
GROUPS = ("homogeneous", "no shared pattern", SAME_SD, SAME_LENGTH)


def italic(label):
    return label.replace("a = ", "$a$ = ")


def false_positive_rates(ax, result):
    y, ticks, labels = 0, [], []
    for group in GROUPS:
        where = {"transform": ax.get_yaxis_transform(), "ha": "right", "va": "center"}
        ax.text(-0.02, y, group[0].upper() + group[1:], weight="bold", **where)
        for key in (k for k in result if k[0] == group and len(k) == 2):
            y += 1
            ticks.append(y)
            labels.append(italic(key[1]))
            for i, (rate, (_, colour, marker)) in enumerate(zip(rejection_rates(result[key]), TESTS)):
                error = ci95(rate, len(result[key]))
                ax.errorbar(rate, y + 0.22 * (i - 1), xerr=error, color=colour, marker=marker, ms=4, lw=0.9)
        y += 1.5
    ax.axvline(0.05, color="k", lw=0.8, ls=":")
    ax.set_yticks(ticks, labels)
    ax.set(title="A  False positive rate", xlabel="false positive rate", xlim=(0, None), ylim=(y - 0.8, -0.8))


def pattern_map(ax, faces, x, title):
    corners = np.stack([-v[faces][:, :, 1], v[faces][:, :, 2]], -1)
    colours = np.log(x)[faces].mean(1)
    ax.add_collection(PolyCollection(corners, array=colours, cmap="viridis", edgecolors="face", lw=0.2))
    ax.autoscale()
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(f"{title}\n{x.max() / x.min():.0f}-fold", fontsize=7.5, fontweight="normal", loc="center")


def power(ax, result, spectrum, title):
    rhos = sorted({k[2] for k in result if len(k) == 3 and k[1] == spectrum})
    for group, line in (("homogeneous", "-"), (SAME_SD, "--")):
        rates = np.array([rejection_rates(result[group, spectrum, rho]) for rho in rhos]).T
        for rate, (_, colour, marker) in zip(rates, TESTS):
            fill = colour if line == "-" else "white"
            error = ci95(rate, len(result[group, spectrum, rhos[0]]))
            ax.errorbar(rhos, rate, error, color=colour, marker=marker, ms=4, lw=1.1, ls=line, mfc=fill)
    nominal(ax)
    ax.set(title=title, xlabel="true association, ρ", ylim=(0, 1.02), xticks=rhos)


def legend(ax):
    for label, colour, marker in TESTS:
        ax.plot([], [], color=colour, marker=marker, ms=4, lw=1.1, label=label)
    ax.plot([], [], color=GREY, lw=1.1, label="homogeneous maps")
    ax.plot([], [], color=GREY, lw=1.1, ls="--", marker="o", mfc="white", ms=4, label=f"{SAME_SD}\n({LARGE})")
    ax.axis("off")
    ax.legend(loc="center", fontsize=8)


if __name__ == "__main__":
    style()
    result, patterns = load("fig6_automatic"), np.load(RESULTS / "fig6_patterns.npz")
    fig = plt.figure(figsize=(10, 7))
    false_positive_rates(fig.add_axes((0.22, 0.065, 0.28, 0.905)), result)
    fig.text(0.545, 0.97, "B  Patterns of SD", weight="bold", size=9, va="bottom")
    row = fig.add_gridspec(1, 4, left=0.535, right=0.995, top=0.915, bottom=0.79, wspace=0.03)
    faces = lateral_faces()
    for i, name in enumerate(("bottom to top", "hotspot", LARGE, SMALL)):
        pattern_map(fig.add_subplot(row[i]), faces, patterns[name], name)
    grid = fig.add_gridspec(2, 2, left=0.58, right=0.985, top=0.715, bottom=0.065, wspace=0.25, hspace=0.38)
    for i, spectrum in enumerate(("a = 1.5", "a = 2.5", "8 mm FWHM")):
        ax = fig.add_subplot(grid[i])
        power(ax, result, spectrum, f"{'CDE'[i]}  Power, {italic(spectrum)}")
        if i != 1:
            ax.set_ylabel("rejection rate")
    legend(fig.add_subplot(grid[3]))
    finish(fig, "fig6.png", dpi=220)
