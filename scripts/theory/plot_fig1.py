"""Fig. 1: exactness, heterogeneity and dimension."""

import numpy as np
from scipy.stats import chi2

from paths import load
from plotting import ci95, finish, nominal, plt, rate_bars, rate_line, style

BLUE, ORANGE, GREEN, GREY = "#1f6fb2", "#d9681d", "#2f8f4e", "#444"
PUBLISHED = np.array([0.02, 0.03, 0.03, 0.04, 0.09, 0.12, 0.10, 0.12, 0.09])  # read off Fig. 8
PUBLISHED_PAIRS = 100
DELTA = 0.1 + 0.2 * np.arange(9)


def closed_form(ax):
    result = load("fig1_closed_form")
    bins = np.linspace(-20, 20, 61)
    ax.hist(
        result["surrogates"], bins, density=True, color=BLUE, alpha=0.45, label="2,000 rotated surrogates"
    )
    density, _ = np.histogram(result["closed"], bins, density=True)
    ax.plot((bins[1:] + bins[:-1]) / 2, density, color=ORANGE, lw=1.8, label="closed form (no rotations)")
    ax.set(
        title="A  Null distribution in closed form",
        xlabel="inner product, AHBA gene PC1 × Neurosynth gradient",
        ylabel="density",
        ylim=(0, 0.095),
    )
    ax.legend(loc="upper right")


def heterogeneity(ax):
    result = load("fig1_heterogeneity")
    for name, label, colour, marker in (
        ("same pattern", "both maps, same pattern", ORANGE, "o"),
        ("opposite pattern", "both maps, opposite pattern", GREEN, "s"),
        ("rotated map only", "rotated map only", BLUE, "^"),
        ("other map only", "other map only", GREY, "v"),
    ):
        eps, fpr = map(np.array, zip(*((max(k[1:]), p) for k, p in result.items() if k[0] == name)))
        rate_line(ax, eps, fpr, 6000, fmt=marker, color=colour, label=label, ms=5)
        if name == "same pattern":
            slope = ((fpr - 0.05) * eps**2).sum() / (eps**4).sum()
            x = np.linspace(0, 1, 50)
            ax.plot(x, 0.05 + slope * x**2, color=ORANGE, lw=1, label=f"0.05 + {slope:.2f} ε²")
    nominal(ax, "--")
    ax.set(
        title="B  Both maps must be heterogeneous",
        xlabel="heterogeneity ε",
        ylabel="false positive rate",
        ylim=(0, 0.27),
    )
    ax.legend()


def lattice_maps(ax, result):
    truncated = np.array([result["independent", j]["fpr"] for j in range(9)])
    same_noise = np.array([result["same", j]["fpr"] for j in range(9)])
    all_modes = [result["independent", j]["fpr_by_groups"][-1] for j in range(9)]
    for name, p in (("separate noise", truncated), ("same noise", same_noise)):
        x2 = ((PUBLISHED - p) ** 2 / (p * (1 - p) / PUBLISHED_PAIRS)).sum()
        print(f"published values against {name}: chi2(9) = {x2:.1f}, p = {chi2.sf(x2, 9):.3f}")
    band = ci95(truncated, PUBLISHED_PAIRS)
    ax.fill_between(
        DELTA,
        truncated - band,
        truncated + band,
        color=BLUE,
        alpha=0.15,
        lw=0,
        label="95% range for 100 pairs",
    )
    ax.plot(DELTA, all_modes, "-o", color=ORANGE, ms=4, label="all 2,499 modes")
    ax.plot(DELTA, truncated, "-o", color=BLUE, ms=4, label="FWHM truncation")
    ax.plot(DELTA, same_noise, "--o", color=BLUE, mfc="w", ms=4, lw=1.1, label="same, no step at the join")
    ax.plot(DELTA, PUBLISHED, "x", color="k", ms=6, label="published Fig. 8 (read off plot)")
    nominal(ax, "--")
    ax.set(
        title="C  Truncation offsets heterogeneity", xlabel="Δα", ylabel="false positive rate", ylim=(0, 0.33)
    )
    ax.legend(loc="upper left")


def number_of_modes(ax, result):
    modes = (np.arange(1, 50) + 1) ** 2 - 1
    for j, colour in ((0, BLUE), (3, GREEN), (8, ORANGE)):
        cell = result["independent", j]
        kept = int(np.median(cell["kept"])) - 1
        ax.plot(modes, cell["fpr_by_groups"], color=colour, label=f"Δα = {DELTA[j]:.1f}")
        ax.plot(modes, cell["fpr_by_groups_matched"], color=colour, ls=":")
        ax.plot(modes[kept], cell["fpr_by_groups"][kept], "o", color=colour)
    ax.plot([], [], color=GREY, label="observed r uses full map")
    ax.plot([], [], color=GREY, ls=":", label="observed r uses truncated map")
    ax.plot([], [], "o", color=GREY, label="median FWHM choice")
    nominal(ax, "--")
    ax.set_xscale("log")
    ax.set(
        title="D  FPR against number of modes",
        xlabel="modes retained",
        ylabel="false positive rate",
        ylim=(0, 0.36),
    )
    ax.legend(fontsize=7.5, ncol=2, loc="upper left")


def adapted_modes(ax):
    result = load("fig1_adapted_modes")
    contrast = sorted(k for k in result if k != "standard")
    rate_line(
        ax,
        100 * np.array(contrast),
        [result[c] for c in contrast],
        1500,
        fmt="-o",
        color=BLUE,
        label="modes of the assumed operator",
        ms=5,
    )
    ax.axhline(result["standard"], color=ORANGE, label="standard LBO modes")
    ax.axvline(100, color=GREY, lw=0.6, ls=":")
    nominal(ax, "--")
    ax.set(
        title="E  Operator-adapted modes",
        xlabel="assumed smoothness contrast (% of true log-contrast)",
        ylabel="false positive rate",
        ylim=(0, 0.12),
    )
    ax.legend(loc="lower right")


def dimensions(ax):
    result = load("fig1_dimensions")
    series = [
        (name, colour, [result[d, name] for d in (1, 2, 3, 4)])
        for name, colour in (
            ("both homogeneous", BLUE),
            ("one heterogeneous", GREEN),
            ("both heterogeneous", ORANGE),
        )
    ]
    rate_bars(ax, series, 4000)
    nominal(ax, "--")
    ax.set_xticks(range(4), [1, 2, 3, 4])
    ax.set(
        title="F  Same behaviour in 1 to 4 dimensions",
        xlabel="dimension of domain",
        ylabel="false positive rate",
        ylim=(0, 0.22),
    )
    ax.legend(loc="upper left")


if __name__ == "__main__":
    style(font=9, legend=8, title=10)
    fig, axes = plt.subplots(2, 3, figsize=(13, 7.6))
    lattice = load("fig1_lattice")
    closed_form(axes[0, 0])
    heterogeneity(axes[0, 1])
    lattice_maps(axes[0, 2], lattice)
    number_of_modes(axes[1, 0], lattice)
    adapted_modes(axes[1, 1])
    dimensions(axes[1, 2])
    fig.tight_layout()
    finish(fig, "fig1.png", dpi=170)
