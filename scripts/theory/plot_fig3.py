"""Fig. 3: checking the model, the larger p-value, and randomising subjects."""

import numpy as np

from fig3_slope import SLOPES
from nulls import rate
from paths import load
from plotting import BLUE, GREEN, GREY, ORANGE, RED, finish, nominal, plt, rate_bars, rate_line, style

TESTS = (
    ("regions", "homogeneity test, 24 regions", BLUE, "s"),
    ("halves", "homogeneity test, front v rear", GREEN, "o"),
    ("fpr", "FPR of the map comparison", RED, "v"),
)


def standard_deviation(ax, result):
    ratios = [k[1] for k in result if k[0] == "sd ratio"]
    cells = [("homogeneous", 2.0)] + [("sd ratio", q) for q in ratios]
    nominal(ax)
    for name, label, colour, marker in (*TESTS, ("gated", "FPR, only if homogeneity passes", GREY, "D")):
        p = [result[c][name] for c in cells]
        rate_line(ax, range(len(cells)), p, 4000, marker=marker, color=colour, label=label)
    ax.set_xticks(range(len(cells)), [1, *(f"{q:g}" for q in ratios)])
    ax.set_yticks([0, 0.25, 0.5, 0.75, 1])
    ax.set(
        title="A  The check fires before the FPR moves",
        xlabel="front:rear ratio of standard deviation",
        ylabel="rejection rate",
        ylim=(0, 1.62),
    )
    ax.legend(loc="upper left")


def right_metric(ax, result):
    cells = [("homogeneous", 1.5)] + [
        (m, b) for m in ("length", "direction") for b in ("standard", "right metric")
    ]
    nominal(ax)
    rate_bars(
        ax, [(label, colour, [result[c][k] for c in cells]) for k, label, colour, _ in TESTS], 4000, 0.26
    )
    labels = ["homo-\ngeneous"] + [
        f"{m}\nvaries,\n{b}" for m in ("scale", "direction") for b in ("LBO", "right metric")
    ]
    ax.set_xticks(range(len(cells)), labels, fontsize=6.8)
    ax.set_yticks([0, 0.25, 0.5, 0.75, 1])
    ax.set(title="B  It clears the right metric", ylabel="rejection rate", ylim=(0, 1.4))
    ax.legend(loc="upper left")


def one_right_model(ax, result):
    short = {
        "standard": "LBO",
        "anisotropic": "aniso.",
        "variable exponent": "var. exp.",
        "estimated exponent": "est. exp.",
    }
    pairs = [
        ("standard", "standard"),
        ("anisotropic", "anisotropic"),
        ("anisotropic", "variable exponent"),
        ("standard", "variable exponent"),
        ("standard", "estimated exponent"),
        ("variable exponent", "variable exponent"),
    ]
    y, z = [np.array([result[side][m][0] for m in models]) for side, models in split(pairs)]
    nominal(ax)
    series = [
        (label, colour, [rate(p) for p in values])
        for label, colour, values in (
            ("randomise y", "#c9c9c9", y),
            ("randomise z", "#8d8d8d", z),
            ("larger p", BLUE, np.maximum(y, z)),
        )
    ]
    rate_bars(ax, series, 1500)
    ax.set_xticks(range(len(pairs)), [f"{short[a]}\n{short[b]}" for a, b in pairs], fontsize=7)
    ax.set(
        title="C  Larger p: one right model is enough",
        xlabel="model for y (top) and for z (bottom)",
        ylabel="false positive rate",
        ylim=(0, 0.45),
    )
    ax.legend(loc="upper right")


def power(ax, result):
    nominal(ax)
    for model_y, model_z, label, colour, marker, line in (
        ("standard", None, "LBO, randomise y only", RED, "v", "-"),
        ("standard", "standard", "larger p, LBO and LBO", ORANGE, "^", "-"),
        ("variable exponent", None, "variable exp., randomise y only", GREEN, "o", "-"),
        ("variable exponent", "standard", "larger p, variable exp. and LBO", BLUE, "s", "-"),
        ("estimated exponent", "estimated exponent", "larger p, both est. exp.", GREY, "D", "--"),
    ):
        p = [result["y"][model_y][i] for i in range(len(result["rho"]))]
        if model_z:
            p = [np.maximum(a, z[model_z][0]) for a, z in zip(p, result["z all"])]
        rate_line(
            ax, result["rho"], [rate(a) for a in p], 1500, color=colour, marker=marker, ls=line, label=label
        )
    ax.set(
        title="D  What the larger p costs in power",
        xlabel="true association, ρ",
        ylabel="rejection rate",
        ylim=(0, 1.05),
    )
    ax.legend(loc="upper left")


def subjects(ax):
    result = load("fig3_subjects")
    cells = [("both maps", noise, 20, 0.0) for noise in ("rougher", "similar", "smoother")]
    cells.append(next(k for k in result if k[0] == "one map" and k[2] == 20))
    nominal(ax)
    series = [
        (label, colour, [result[c][name] for c in cells])
        for name, label, colour in (
            ("sign flips", "subject sign-flipping (MaxDV)", ORANGE),
            ("eigenstrapping", "eigenstrapping (LBO)", RED),
            ("largest p", "larger of all p", BLUE),
        )
    ]
    rate_bars(ax, series, 4000)
    labels = [f"both maps,\n{noise}\nnoise" for noise in ("rougher", "similar", "smoother")]
    ax.set_xticks(range(4), [*labels, "one map,\nshared\nheterogeneity"], fontsize=7)
    ax.set(
        title="E  Subject flips and eigenstrapping, 20 subjects",
        xlabel="which maps have a population pattern",
        ylabel="false positive rate",
        ylim=(0, 0.45),
    )
    ax.legend(loc="upper right")


def slope(ax):
    result = load("fig3_slope")
    nominal(ax)
    for exponent, label, colour, marker in (
        (lambda a: 1.0, "s = 1 (published)", RED, "v"),
        (lambda a: a, "s = slope of the map", GREEN, "o"),
    ):
        rate_line(
            ax,
            SLOPES,
            [result[a, exponent(a)] for a in SLOPES],
            20000,
            color=colour,
            marker=marker,
            label=label,
        )
    ax.set(
        title="F  Matching the rescaling to the slope",
        xlabel="spectral slope of the map (power ∝ λ$^{-a}$), a",
        ylabel="false positive rate",
        ylim=(0, 0.14),
    )
    ax.legend(loc="upper left")


def split(pairs):
    first, second = zip(*pairs)
    return ("y", first), ("z", second)


if __name__ == "__main__":
    style()
    fig, axes = plt.subplots(2, 3, figsize=(11, 6.8))
    axes = axes.ravel()
    homogeneity = load("fig3_homogeneity")
    larger = load("fig3_larger_p")[8]  # largest difference in exponent
    larger = {"rho": larger["rho"], "y": larger["y"], "z": larger["z"][0], "z all": larger["z"]}
    standard_deviation(axes[0], homogeneity)
    right_metric(axes[1], homogeneity)
    one_right_model(axes[2], larger)
    power(axes[3], larger)
    subjects(axes[4])
    slope(axes[5])
    fig.tight_layout()
    finish(fig, "fig3.png")
