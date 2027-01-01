"""Fig. 5: rotating the coefficients gives the same surrogates as rotating the modes, in less time."""

import numpy as np
from matplotlib.collections import PolyCollection

from paths import RESULTS
from plotting import finish, plt, style
from surface import f, v

BLUE, ORANGE = "#2f6db5", "#d9822b"
OLD, NEW = "old: modes rotated", "new: coefficients rotated"


def lateral_faces():
    """Triangles facing the viewer in the left lateral view, farthest first"""
    normal = np.cross(v[f[:, 1]] - v[f[:, 0]], v[f[:, 2]] - v[f[:, 0]])
    outward = np.sign(np.sum(normal * (v[f].mean(1) - v.mean(0))))
    visible = f[outward * normal[:, 0] < 0]
    return visible[np.argsort(-v[visible][:, :, 0].mean(1))]


def duration(seconds):
    if seconds < 100:
        return f"{seconds:.1f} s" if seconds < 10 else f"{seconds:.0f} s"
    return f"{seconds / 60:.1f} min"


def surface_map(ax, faces, x, limit, title):
    corners = np.stack([-v[faces][:, :, 1], v[faces][:, :, 2]], -1)
    ax.add_collection(
        PolyCollection(
            corners,
            array=x[faces].mean(1),
            cmap="RdBu_r",
            clim=(-limit, limit),
            edgecolors="face",
            lw=0.2,
            rasterized=True,
        )
    )
    ax.autoscale()
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(title)


def same_values(ax, old, new):
    a, b = old["surrogates"].ravel(), new["surrogates"].ravel()
    ax.plot(a, b, ".", ms=2, color=BLUE, rasterized=True)
    ax.set(
        title="D  Same value at every vertex",
        xlabel="surrogate value, old method",
        ylabel="surrogate value, new method",
    )
    largest = np.abs(a - b).max()
    print(f"largest difference {largest:.1e}, on values of up to {np.abs(a).max():.0f}")
    print(f"after amplitude adjustment {np.abs(old['adjusted'] - new['adjusted']).max():.1e}")
    digit, power = f"{largest:.0e}".split("e")
    ax.text(0.05, 0.88, rf"largest difference ${digit}\times10^{{{int(power)}}}$", transform=ax.transAxes)


def null_distributions(ax, old, new):
    for result, colour, label in ((old, ORANGE, OLD), (new, BLUE, NEW)):
        ax.hist(result["null"], np.linspace(-1, 1, 41), histtype="step", color=colour, lw=1.4, label=label)
    ax.set(
        title="E  Same null distribution",
        xlabel="correlation with a second map",
        ylabel="surrogates out of 1,000",
    )
    ax.set_ylim(0, ax.get_ylim()[1] * 1.3)
    ax.legend(loc="upper left", fontsize=7.5)


def running_time(ax, old, new):
    modes = old["modes"]
    for result, colour, label, offset in ((old, ORANGE, OLD, 8), (new, BLUE, NEW, -13)):
        ax.loglog(modes, result["seconds"], "o-", color=colour, label=label, ms=4.5, lw=1.4)
        for n, s in zip(modes, result["seconds"]):
            shift = (-6 if offset > 0 and n == 1224 else 0, offset)
            ax.annotate(
                duration(s),
                (n, s),
                shift,
                textcoords="offset points",
                ha="center",
                fontsize=7.5,
                color=colour,
            )
    ax.set_xticks(modes, [f"{n:,}" for n in modes])
    ax.set_yticks([1, 10, 60, 600], ["1 s", "10 s", "1 min", "10 min"])
    ax.minorticks_off()
    ax.set(
        title="F  Time to make 1,000 surrogates",
        xlabel="number of modes",
        ylabel="time (log scale)",
        ylim=(0.5, 2500),
        xlim=(75, 3300),
    )
    ax.legend(loc="upper left", fontsize=7.5)
    for n, a, b in zip(modes, old["seconds"], new["seconds"]):
        print(f"{n} modes: old {a:.2f} s, new {b:.2f} s, ratio {a / b:.1f}")


if __name__ == "__main__":
    style()
    old, new = (np.load(RESULTS / f"fig5_{version}.npz") for version in ("old", "new"))
    fig = plt.figure(figsize=(10, 6.5))
    top = fig.add_gridspec(1, 3, left=0.02, right=0.98, top=0.94, bottom=0.57, wspace=0.02)
    bottom = fig.add_gridspec(1, 3, left=0.065, right=0.985, top=0.46, bottom=0.085, wspace=0.27)
    faces, limit = lateral_faces(), 0.7 * np.abs(old["x"]).max()
    for i, (x, title) in enumerate(
        (
            (old["x"], "A  Original map"),
            (old["adjusted"][0], "B  Surrogate, old method"),
            (new["adjusted"][0], "C  Surrogate, new method, same rotations"),
        )
    ):
        surface_map(fig.add_subplot(top[i]), faces, x, limit, title)
    same_values(fig.add_subplot(bottom[0]), old, new)
    null_distributions(fig.add_subplot(bottom[1]), old, new)
    running_time(fig.add_subplot(bottom[2]), old, new)
    finish(fig, "fig5.png", dpi=220)
