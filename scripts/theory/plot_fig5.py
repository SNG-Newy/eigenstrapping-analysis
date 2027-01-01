"""Fig. 5: Bartlett's formula, and the exact null against a single Beta law."""

import numpy as np
from matplotlib.lines import Line2D
from matplotlib.patches import Patch
from scipy.stats import beta, t

from fig5_bartlett import N_WHITE
from paths import load
from plotting import finish, plt, style

BLUE, ORANGE, GREY = "#1f6fb2", "#d9681d", "#444"


def variances(ax, rows):
    limits = [0.007, 0.1]
    ax.plot(limits, limits, color="0.7", lw=1, zorder=0)
    for periodic, name, colour, marker in (
        (True, "homogeneous", BLUE, "o"),
        (False, "not homogeneous", ORANGE, "^"),
    ):
        x, observed, surrogates = (
            [row[k] for row in rows if row["periodic"] == periodic]
            for k in ("bartlett", "observed", "surrogates")
        )
        ax.plot(x, observed, marker, mfc="none", mec=GREY, ms=9, label=f"simulated, {name}")
        ax.plot(x, surrogates, marker, color=colour, ms=5, label=f"surrogates, {name}")
    ticks = [0.01, 0.02, 0.05, 0.1]
    ax.set(
        title="A  Variance under the null hypothesis",
        xlabel="variance from Bartlett’s formula",
        ylabel="variance",
        xscale="log",
        yscale="log",
        xlim=limits,
        ylim=limits,
    )
    ax.set_xticks(ticks, ticks)
    ax.set_yticks(ticks, ticks)
    ax.minorticks_off()
    ax.legend(loc="upper left")


def no_autocorrelation(ax, r):
    x, df = np.linspace(-0.999, 0.999, 600), N_WHITE - 2
    from_t = t.pdf(x * np.sqrt(df / (1 - x**2)), df) * np.sqrt(df) * (1 - x**2) ** -1.5
    ax.hist(r, 90, (-1, 1), density=True, color=BLUE, alpha=0.3, label="rotated surrogates")
    ax.plot(x, beta.pdf((1 + x) / 2, df / 2, df / 2) / 2, color=BLUE, lw=3, label="Beta law (Theorem 2)")
    ax.plot(x, from_t, "--", color="k", lw=1.2, label=f"$t$ test, {df} degrees of freedom")
    ax.set(
        title=f"B  No autocorrelation, N = {N_WHITE}",
        xlabel="correlation with surrogate, r′",
        ylabel="density",
        ylim=(0, 1.75),
        xticks=[-1, -0.5, 0, 0.5, 1],
    )
    ax.legend(loc="upper right")


def autocorrelation(ax, result):
    fills = []
    for (slope, law), colour in zip(result.items(), (BLUE, ORANGE)):
        ax.hist(law["surrogates"], 90, (-1, 1), density=True, color=colour, alpha=0.3)
        ax.plot(law["x"], law["exact"], color=colour, lw=1.8)
        ax.plot(law["x"], law["single"], "--", color=colour, lw=1.3)
        fills.append(Patch(color=colour, alpha=0.6, lw=0, label=f"$a$ = {slope:g}"))
    styles = [
        Patch(color=GREY, alpha=0.3, lw=0, label="rotated surrogates"),
        Line2D([], [], color=GREY, lw=1.8, label="exact sum (Theorem 2)"),
        Line2D([], [], color=GREY, lw=1.3, ls="--", label="single Beta law"),
    ]
    ax.set(
        title="C  Autocorrelated maps on a sphere",
        xlabel="correlation with surrogate, r′",
        ylabel="density",
        ylim=(0, 1.75),
        xticks=[-1, -0.5, 0, 0.5, 1],
    )
    ax.add_artist(ax.legend(handles=fills, loc="upper left"))
    ax.legend(handles=styles, loc="upper right")


if __name__ == "__main__":
    style()
    result = load("fig5_bartlett")
    fig, axes = plt.subplots(1, 3, figsize=(10, 3.5))
    variances(axes[0], result["series"])
    no_autocorrelation(axes[1], result["white"])
    autocorrelation(axes[2], result["smooth"])
    fig.tight_layout()
    finish(fig, "fig5.png", dpi=220)
