"""Fig. 2: truncation, anisotropic operators, and separating heterogeneity from association."""

import numpy as np

from paths import load
from plotting import BLUE, GREEN, GREY, ORANGE, RED, finish, nominal, plt, rate_bars, rate_line, style


def truncation(ax):
    result = load("fig2_truncation")
    nominal(ax)
    for name, label, colour, marker in (
        ("all", "all modes", GREEN, "o"),
        ("truncated, matched", "truncated, observed r truncated too", BLUE, "s"),
        ("truncated, adjusted", "truncated + AA", ORANGE, "^"),
        ("truncated", "truncated", RED, "v"),
    ):
        rate_line(
            ax,
            list(result),
            [r[name] for r in result.values()],
            2000,
            marker=marker,
            color=colour,
            label=label,
        )
    ax.set(
        title="A  Homogeneous maps: truncation causes it",
        xlabel="spectral slope of the map (power ∝ λ$^{-a}$), a",
        ylabel="false positive rate",
        ylim=(0, 0.115),
    )
    ax.legend(loc="upper left")


def variogram(ax):
    result = load("fig2_variogram")
    for name, label, colour, line in (
        ("data", "data", GREY, "-"),
        ("all", "all modes", GREEN, "-"),
        ("all, adjusted", "all modes + AA", GREEN, "--"),
        ("truncated", "truncated", RED, "-"),
        ("truncated, adjusted", "truncated + AA", RED, "--"),
    ):
        width = 2 if name == "data" else 1.3
        ax.plot(result["distance"], result[name], line, color=colour, label=label, lw=width)
    ax.set(title="B  AA restores variance lost to truncation", xlabel="separation (mm)", ylabel="variogram")
    ax.legend(loc="upper left")


def metric(ax):
    result = load("fig2_metric")
    series = [
        (label, colour, [result[pattern][name] for pattern in ("length", "direction")])
        for name, label, colour in (
            ("standard", "standard LBO", RED),
            ("anisotropic", "anisotropic LBO", GREEN),
            ("anisotropic, truncated", "anisotropic, truncated", ORANGE),
            ("estimated", "anisotropic, G estimated from one map", BLUE),
        )
    ]
    nominal(ax)
    rate_bars(ax, series, (12000, 12000, 4000, 2000), width=0.2)
    ax.set_xticks([0, 1], ["length scale varies\n(35 mm vs 7 mm)", "direction varies\n(4:1 elongation)"])
    ax.set(title="C  Anisotropic LBO: scale or direction", ylabel="false positive rate", ylim=(0, 0.125))
    ax.legend(loc="upper left")


def exponent(ax):
    result, estimated = load("fig2_exponent"), load("fig2_exponent_estimated")
    cells = np.array([0, 2, 4, 6, 8])
    delta = 0.1 + 0.2 * cells
    nominal(ax)
    for name, label, colour, marker in (
        ("anisotropic", "anisotropic LBO", ORANGE, "^"),
        ("standard", "standard LBO, all modes", RED, "v"),
        ("standard, truncated", "standard LBO, 2×FWHM", GREY, "s"),
        ("variable exponent", "variable-exponent operator", GREEN, "o"),
    ):
        p = [result["independent", j][name] for j in cells]
        rate_line(ax, delta, p, 1500, color=colour, marker=marker, label=label)
    rate_line(
        ax,
        delta[::2] + 0.04,
        [estimated["independent", j] for j in cells[::2]],
        1500,
        color=BLUE,
        marker="D",
        mfc="w",
        ls="--",
        label="same, exponents estimated from one map",
    )
    ax.set(
        title="D  Fig. 8 maps differ in exponent, not scale",
        xlabel="front–rear difference in exponent, Δα",
        ylabel="false positive rate",
    )
    ax.set_ylim(0, ax.get_ylim()[1] * 1.3)
    ax.legend(loc="upper left")


def association(moments, rates):
    result = load("fig2_association")["length and variance"]
    rho = np.array(list(result["moments by rho"]))
    x, V0 = np.arange(len(rho)), result["V0"]
    H = np.full(len(rho), result["H"] / V0)
    A = rho**2 * (result["trace"] ** 2 + V0 + result["H"]) / V0

    ax = moments
    ax.bar(x, np.ones(len(rho)), 0.6, color="#bbb", label="autocorrelation, V₀")
    ax.bar(x, H, 0.6, bottom=1, color=ORANGE, label="shared heterogeneity, H")
    ax.bar(x, A, 0.6, bottom=1 + H, color=BLUE, label="association, A")
    ratio, error, closed = np.array(list(result["moments by rho"].values())).T
    ax.errorbar(
        x,
        ratio * closed / V0,
        1.96 * error * closed / V0,
        fmt="ko",
        ms=3.5,
        capsize=2,
        label="simulated (80,000 pairs)",
    )
    ax.set_xticks(x, rho)
    ax.set(
        title="E  Two routes to a large r²", xlabel="true association, ρ", ylabel="E[T²] / V₀", ylim=(0, 3.3)
    )
    ax.legend(loc="upper left")

    ax = rates
    nominal(ax)
    for name, label, colour, marker in (
        ("standard", "standard LBO", RED, "v"),
        ("adapted", "adapted modes", GREEN, "o"),
        ("re-paired", "re-pairing with replicates", BLUE, "s"),
    ):
        rate_line(ax, rho, result["rates"][name], 4000, color=colour, marker=marker, label=label)
    ax.annotate(
        "shared heterogeneity\nread as association",
        (0, result["rates"]["standard"][0]),
        (0.012, 0.215),
        fontsize=7.2,
        color=RED,
        arrowprops={"arrowstyle": "-", "color": RED, "lw": 0.7},
    )
    ax.set(
        title="F  Separating the two", xlabel="true association, ρ", ylabel="rejection rate", ylim=(0, 0.36)
    )
    ax.legend(loc="upper left")


if __name__ == "__main__":
    style()
    fig, axes = plt.subplots(2, 3, figsize=(11, 6.6))
    axes = axes.ravel()
    truncation(axes[0])
    variogram(axes[1])
    metric(axes[2])
    exponent(axes[3])
    association(axes[4], axes[5])
    fig.tight_layout()
    finish(fig, "fig2.png")
