"""Tables 3 to 8, from the saved results. Tables whose results are missing are skipped."""

import numpy as np

from paths import RESULTS, load
from surface import lam


def heading(text):
    print(f"\n{text}\n{'-' * len(text)}")


def row(label, values):
    print(f"{label:48s}", *(f"{x:7.3f}" if isinstance(x, float) else f"{x:>7}" for x in values))


def table3():
    heading("Table 3. Numerical checks")
    c = load("fig1_closed_form")
    print(f"Prop. 1   relative error of gradient energy {c['energy_error']:.0e}")
    print(f"Thm 2     ratio of SDs {c['sd_ratio']:.3f}, KS p = {c['ks_p']:.2f}")
    print(f"Thm 2 (r) SD {c['sd_r_closed']:.3f} in closed form, {c['sd_r_surrogates']:.3f} in surrogates")
    h = load("fig1_heterogeneity")
    one = [p for k, p in h.items() if k[0] in ("rotated map only", "other map only")]
    print(f"Cor. 1    one map heterogeneous {min(one):.3f} to {max(one):.3f}")
    both = [(k[1], p) for k, p in h.items() if k[0] == "same pattern"]
    print("Thm 4     both maps heterogeneous", ", ".join(f"{e:g}: {p:.3f}" for e, p in both))
    observed, bound = [], []
    for cell in load("fig1_lattice").values():
        kept = int(np.median(cell["kept"])) - 1
        observed.append(cell["null_variance"][kept] / cell["null_variance"][-1])
        bound.append(1 / cell["power"][kept])
    print(f"Thm 5     null variance ratio {min(observed):.2f} to {max(observed):.2f}, ", end="")
    print(f"1/F_L {min(bound):.2f} to {max(bound):.2f}")
    a = load("fig1_adapted_modes")
    print(f"Cor. 3    standard modes {a['standard']:.3f}, adapted modes {a[1.0]:.3f}")
    d = load("fig1_dimensions")
    for name in ("both homogeneous", "one heterogeneous", "both heterogeneous"):
        print(f"Boxes     {name}", " ".join(f"{d[n, name]:.3f}" for n in (1, 2, 3, 4)))
    moments = [x for r in load("fig2_association").values() for x in r["moments"].values()]
    ratio, error = zip(*moments)
    print(f"Thm 6     simulated/closed form {min(ratio):.3f} to {max(ratio):.3f}, SE {max(error):.3f}")
    m = load("fig2_metric")
    for name in ("length", "direction"):
        print(f"Cor. 4    {name} varies: ", ", ".join(f"{k} {x:.3f}" for k, x in m[name].items()))


def table4():
    heading("Table 4. False positive rates for homogeneous maps")
    result = load("fig2_truncation")
    row("slope", list(result))
    names = ("all", "truncated", "truncated, matched", "all, adjusted", "truncated, adjusted")
    for name in names:
        row(name, [float(r[name]) for r in result.values()])


def table5():
    heading("Table 5. Rejection rates when both maps share the same heterogeneity")
    for pattern, result in load("fig2_association").items():
        print(f"{pattern} varies: eta = {result['eta']:.3f}, N = {result['N']:.1f}")
        row("rho", [0.0, 0.05, 0.1, 0.2])
        for name, p in result["rates"].items():
            row(name, map(float, p))
        print(f"null widened by the true eta: {result['widened null']:.3f}")


def table6():
    heading("Table 6. False positive rates for lattice fields")
    result, estimated = load("fig2_exponent"), load("fig2_exponent_estimated")
    cells = (0, 2, 4, 6, 8)
    for noise in ("independent", "same"):
        print(f"{noise} noise in the two halves")
        row("difference in exponent", [0.1 + 0.2 * j for j in cells])
        for name in result[noise, 0]:
            row(name, [float(result[noise, j][name]) for j in cells])
        row("variable exponent, estimated", [float(estimated.get((noise, j), np.nan)) for j in cells])


def table7():
    heading("Table 7. The homogeneity test")
    row("maps", ["FPR", "24 reg.", "halves", "gated"])
    for key, r in load("fig3_homogeneity").items():
        row(" ".join(map(str, key)), [float(r[k]) for k in ("fpr", "regions", "halves", "gated")])


def table8():
    heading("Table 8. Randomising subjects")
    row("pattern, noise, subjects, rho", ["flips", "eigen.", "largest"])
    for key, r in load("fig3_subjects").items():
        row(" ".join(map(str, key)), [float(r[k]) for k in ("sign flips", "eigenstrapping", "largest p")])


if __name__ == "__main__":
    print(f"{len(lam)} modes; results in {RESULTS}")
    for table in (table3, table4, table5, table6, table7, table8):
        try:
            table()
        except FileNotFoundError as missing:
            print("not run yet:", missing.filename)
