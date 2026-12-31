"""Plotting helpers shared by the figure scripts."""

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

from paths import RESULTS

GREEN, BLUE, ORANGE, RED, GREY = "#1b7f5c", "#2f6db5", "#d9822b", "#b3324a", "#444"


def style(font=8.5, legend=7.2, title=9):
    plt.rcParams.update(
        {
            "font.size": font,
            "legend.fontsize": legend,
            "legend.frameon": False,
            "axes.titlesize": title,
            "axes.titleweight": "bold",
            "axes.titlelocation": "left",
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )


def ci95(p, n):
    """Half width of the 95% confidence interval of a rate from n simulations"""
    p = np.asarray(p)
    return 1.96 * np.sqrt(p * (1 - p) / n)


def nominal(ax, style=":"):
    ax.axhline(0.05, color="k", lw=0.8, ls=style)


def rate_line(ax, x, p, n, **options):
    options = {"capsize": 2, "ms": 4, "lw": 1.2} | options
    ax.errorbar(x, p, ci95(p, n), **options)


def rate_bars(ax, series, n, width=0.27):
    """Grouped bars; `series` is a list of (label, colour, rates), n one number or one per series"""
    n = np.broadcast_to(n, len(series))
    for i, (label, colour, p) in enumerate(series):
        x = np.arange(len(p)) + (i - (len(series) - 1) / 2) * width
        error = ci95(p, n[i])
        ax.bar(x, p, width - 0.01, yerr=error, color=colour, label=label, capsize=2, error_kw={"lw": 0.8})


def finish(fig, name, dpi=200):
    fig.savefig(RESULTS / name, dpi=dpi)
    print("saved", RESULTS / name)
