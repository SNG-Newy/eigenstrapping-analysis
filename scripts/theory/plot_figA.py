"""Figs. A1 and A2: tests with parameters fitted to the map, on a line and on the cortex."""

import sys

import numpy as np
from matplotlib.collections import PolyCollection
from matplotlib.ticker import MultipleLocator

from figA_valid import METHODS
from paths import load
from plotting import BLUE, GREY, ORANGE, ci95, finish, nominal, plt, style

TITLES = ("the map", r"surrogates, constant $\tau$ and $s$ = 1", "surrogates, fitted model")
LEVEL = {"lw": 0.8, "color": GREY, "ls": ":"}


def example_line(axes, example):
    x, sd = example["x"], example["true sd"]
    largest = 2.9 * sd.max()
    lines = ([example["map"]], example["standard"]["maps"], example["fitted model"]["maps"])
    spread = (sd, example["standard"]["sd"], example["fitted model"]["sd"])
    for ax, title, maps, band in zip(axes, TITLES, lines, spread):
        ax.fill_between(x, -2 * band, 2 * band, color="0.85", lw=0, label="±2 SD")
        ax.plot(x, 2 * sd, **LEVEL, label="±2 SD, true")
        ax.plot(x, -2 * sd, **LEVEL)
        for values, colour in zip(maps, (BLUE, ORANGE, "#1b7f5c")):
            ax.plot(x, values, color=colour, lw=1.1)
        ax.set(ylim=(-largest, largest), xlim=(0, 1), xlabel="position $x$", yticks=[])
        ax.set_xticks((0, 0.5, 1), ("0", "0.5", "1"))
        ax.set_title(title, fontweight="normal", fontsize=8, loc="center")
    axes[0].legend(loc="upper left", borderaxespad=0.1)


def example_cortex(fig, rows, example):
    from plot_fig5 import lateral_faces
    from surface import v

    faces = lateral_faces()
    corners = np.stack([-v[faces][:, :, 1], v[faces][:, :, 2]], -1)

    def draw(ax, x, cmap, limits):
        ax.add_collection(
            PolyCollection(
                corners, array=x[faces].mean(1), cmap=cmap, clim=limits, edgecolors="face", lw=0.2, rasterized=True
            )
        )
        ax.autoscale()
        ax.set_aspect("equal")
        ax.axis("off")

    sd = (example["true sd"], example["standard"]["sd"], example["fitted model"]["sd"])
    maps = (example["map"], example["standard"]["maps"][0], example["fitted model"]["maps"][0])
    size = np.percentile(np.abs(example["map"]), 99.5)
    for i, (spread, values, title) in enumerate(zip(sd, maps, TITLES)):
        ax = fig.add_subplot(rows[0, i])
        draw(ax, values, "RdBu_r", (-size, size))
        ax.set_title(title.replace("surrogates", "surrogate"), fontweight="normal", fontsize=8, loc="center")
        below = fig.add_subplot(rows[1, i])
        draw(below, np.log(spread), "viridis", (np.log(sd[0].min()), np.log(sd[0].max())))
        below.set_title("true SD" if i == 0 else "SD of surrogates", fontweight="normal", fontsize=8, loc="center")


def error(ax, domain, result):
    sizes = sorted({J for d, _, J in result if d == domain})
    place = np.arange(len(sizes))
    for kind, marker, shift, label in (("like y", "o", -0.03, "$z$ like $y$"), ("homogeneous", "s", 0.03, "$z$ homogeneous")):
        rates = np.array([result[domain, kind, J]["rate"][:, 1] for J in sizes])
        errors = 1.96 * np.array([result[domain, kind, J]["error"][:, 1] for J in sizes])
        for column, colour, source in ((1, BLUE, "fitted to $y$"), (2, ORANGE, "fitted to another map")):
            line = {"color": colour, "marker": marker, "ms": 4.5, "lw": 1.3}
            ax.errorbar(place + shift, rates[:, column], errors[:, column], **line, label=f"{source}, {label}")
        open_marker = {"marker": marker, "ls": "none", "mfc": "none", "color": "k", "ms": 9, "lw": 0.8}
        ax.errorbar(place + shift, rates[:, 3], errors[:, 3], **open_marker, label="predicted, (A9)")
    ax.axhline(0.05, **LEVEL)
    low, high = ax.get_ylim()
    ax.set(xlabel="number of modes $J$", ylabel="false positive rate", ylim=(low, high + 0.75 * (high - low)))
    ax.set_xticks(place, sizes)
    ax.yaxis.set_major_locator(MultipleLocator(0.005 if high - low > 0.005 else 0.001))
    handles, labels = ax.get_legend_handles_labels()
    order = [0, 1, 3, 4, 2]
    ax.legend([handles[i] for i in order], [labels[i] for i in order], loc="upper right", fontsize=6.3, borderaxespad=0)


def parameters(ax, result):
    place = np.arange(len(result["parameters"]))
    ax.errorbar(place, result["rate"], 1.96 * result["error"], color=BLUE, marker="o", ms=4.5, lw=1.3)
    ax.axhline(0.05, **LEVEL)
    ax.set(xlabel=r"parameters of $\log\,\tau$ fitted to $y$", ylabel="false positive rate")
    ax.set_xticks(place, result["parameters"])
    ax.set_ylim(0.04, None)


def calibration(ax, domain, result):
    fractions = [fraction for d, fraction in result if d == domain]
    place, width = np.arange(len(fractions)), 0.34
    for name, colour, label, shift in (
        ("fitted", ORANGE, "fitted", -0.5),
        ("calibrated", BLUE, "fitted and calibrated", 0.5),
    ):
        rate = np.array([result[domain, fraction][name] for fraction in fractions])
        half = ci95(rate, result[domain, fractions[0]]["pairs"])
        ax.bar(place + shift * (width + 0.02), rate, width, yerr=half, color=colour, label=label, error_kw={"lw": 0.8})
    ax.axhline(0.05, **LEVEL)
    ax.set(xlabel="fraction of the pattern that the estimate keeps", ylabel="false positive rate")
    ax.set_xticks(place, [f"{fraction:g}" for fraction in fractions])
    ax.legend()


def valid(ax, domain, result):
    rhos = [rho for d, rho in result if d == domain]
    looks = (
        (r"constant $\tau$, $s$ = 1", "0.55", "^", "--"),
        ("true parameters", "k", "s", "-"),
        ("fitted to $y$", ORANGE, "o", "-"),
        (r"Theorem 12, $p_\Theta$", BLUE, "D", "-"),
    )
    for method, (label, colour, marker, line) in zip(METHODS, looks):
        rate = np.array([result[domain, rho]["rate"][method] for rho in rhos])
        half = ci95(rate, np.array([result[domain, rho]["pairs"] for rho in rhos]))
        ax.errorbar(rhos, rate, half, color=colour, marker=marker, ls=line, ms=4.5, lw=1.3, label=label)
    nominal(ax)
    ax.set(xlabel="true association, ρ", ylabel="rejection rate", xticks=rhos, ylim=(0, None))
    ax.legend(loc="upper left")


if __name__ == "__main__":
    style(title=8)
    plt.rcParams["font.family"] = "Arial"
    examples = load("figA_examples")
    results = {name: load(f"figA_{name}") for name in ("error", "parameters", "calibration", "valid")}
    for number, domain in ((1, "line"), (2, "cortex")):
        if len(sys.argv) > 1 and domain not in sys.argv[1:]:
            continue
        line = domain == "line"
        fig = plt.figure(figsize=(7.2, 7.3 if line else 8.3))
        top, middle = (0.955, 0.79) if line else (0.965, 0.70)
        if line:
            row = fig.add_gridspec(1, 3, left=0.03, right=0.985, top=top, bottom=middle, wspace=0.08)
            example_line([fig.add_subplot(row[i]) for i in range(3)], examples[domain])
        else:
            rows = fig.add_gridspec(2, 3, left=0.03, right=0.985, top=top, bottom=middle, wspace=0.02, hspace=0.18)
            example_cortex(fig, rows, examples[domain])
        fig.text(0.012, 0.982, "A", weight="bold", size=11, va="center")
        grid = fig.add_gridspec(
            2, 2, left=0.095, right=0.985, top=middle - (0.085 if line else 0.05), bottom=0.06, wspace=0.27, hspace=0.33
        )
        axes = [fig.add_subplot(cell) for cell in grid]
        error(axes[0], domain, results["error"])
        parameters(axes[1], results["parameters"][domain])
        calibration(axes[2], domain, results["calibration"])
        valid(axes[3], domain, results["valid"])
        for letter, ax in zip("BCDE", axes):
            ax.text(-0.17, 1.03, letter, transform=ax.transAxes, weight="bold", size=11)
        finish(fig, f"figA{number}.png", dpi=250)
