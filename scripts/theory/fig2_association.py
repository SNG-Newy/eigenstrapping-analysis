"""Fig. 2E, 2F and Table 5: shared heterogeneity against true association (Theorems 6 to 9).

y = F w and z = F (rho w + sqrt(1 - rho^2) xi), so both maps have covariance C = FF' and are
associated only through rho. The second moment of T = <y, z> is V0 + H + A:

    V0     = sum_g tr(D C)_g tr(D^-1 C)_g / n_g      autocorrelation, seen by the surrogates
    V0 + H = tr(C^2)                                 with shared heterogeneity
    A      = rho^2 (tr(C)^2 + tr(C^2))               association
"""

import numpy as np
from scipy.stats import special_ortho_group

from nulls import F32, unit
from operators import known_metric
from paths import save
from surface import Psi, front_weight, groups, lam, mass, v

RHO = (0.0, 0.05, 0.1, 0.2)
PATTERNS = {"length": 1.0, "length and variance": 3.0}  # front:rear ratio of standard deviations
PAIRS, SURROGATES, BLOCKS = 4000, 99, 20
root_lam = np.sqrt(lam)


def factor(sd_ratio):
    """F, in the standard modes: 35 mm at the front and 7 mm at the rear, times the local SD"""
    Phi, mu, _ = known_metric("length")
    sd = np.exp((front_weight(v[:, 1]) - 0.5) * np.log(sd_ratio))
    return ((Psi * (mass * sd)[:, None]).T @ Phi) / (1 + mu)


def rotate(y, rs):
    x = np.empty_like(y)
    for g in groups:
        x[:, g] = ((y[:, g] * root_lam[g]) @ special_ortho_group.rvs(len(g), random_state=rs)) / root_lam[g]
    return x


def rejection_rates(F):
    """The standard operator, adapted modes, re-paired replicates and the whitened correlation"""
    rng, rs = np.random.default_rng(5), np.random.RandomState(6)
    F = F.T.astype(F32)
    white, noise = (rng.standard_normal((PAIRS, len(F))).astype(F32) for _ in range(2))
    mixed = [rho * white + np.sqrt(1 - rho * rho) * noise for rho in RHO]
    y, Z = white @ F, [unit(x @ F) for x in mixed]
    observed = [np.abs((unit(y) * z).sum(1)) for z in Z]

    count = {k: np.ones((len(RHO), PAIRS)) for k in ("standard", "adapted", "re-paired")}
    scaled = y * root_lam.astype(F32)
    for _ in range(SURROGATES):
        rotated, rotated_white = np.empty_like(y), np.empty_like(white)
        for g in groups:
            Q, R = (special_ortho_group.rvs(len(g), random_state=rs).astype(F32) for _ in range(2))
            rotated[:, g] = (scaled[:, g] @ Q) / root_lam[g]
            rotated_white[:, g] = white[:, g] @ R
        surrogates = {
            "standard": unit(rotated),
            "adapted": unit(rotated_white @ F),
            "re-paired": unit(rng.standard_normal(white.shape).astype(F32) @ F),
        }
        for k, x in surrogates.items():
            for i, z in enumerate(Z):
                count[k][i] += np.abs((x * z).sum(1)) >= observed[i] - 1e-7
    out = {k: (c / (SURROGATES + 1) <= 0.05 + 1e-9).mean(1) for k, c in count.items()}
    limit = 1.96 / np.sqrt(len(F))
    out["whitened"] = np.array([(np.abs((unit(white) * unit(x)).sum(1)) > limit).mean() for x in mixed])
    return out


def second_moments(F, V0, V, trace):
    """Simulated / closed form and its standard error, from 80,000 pairs, at rho = 0 and 0.2"""
    rng = np.random.default_rng(123)
    F, squares = F.T.astype(F32), {"V0": [], "V0 + H": [], "V0 + H + A": []}
    for _ in range(BLOCKS):
        y, z = (rng.standard_normal((PAIRS, len(F))).astype(F32) @ F for _ in range(2))
        up, down = y * root_lam, z / root_lam
        squares["V0"].append(sum((up[:, g] ** 2).sum(1) * (down[:, g] ** 2).sum(1) / len(g) for g in groups))
        squares["V0 + H"].append((y * z).sum(1) ** 2)
        squares["V0 + H + A"].append((y * (0.2 * y + np.sqrt(0.96) * z)).sum(1) ** 2)
    closed = {"V0": V0, "V0 + H": V, "V0 + H + A": V + 0.04 * (trace**2 + V)}
    return {k: ratio_and_error(np.concatenate(x), closed[k]) for k, x in squares.items()}


def second_moments_by_rho(F, V, trace):
    """The same for V0 + H + A at every rho. Returns the ratio, its error and the closed form"""
    rng = np.random.default_rng(2024)
    F, own, other = F.T.astype(F32), [], []
    for _ in range(BLOCKS):
        y, x = (rng.standard_normal((PAIRS, len(F))).astype(F32) @ F for _ in range(2))
        own.append((y * y).sum(1))
        other.append((y * x).sum(1))
    own, other = np.concatenate(own).astype(float), np.concatenate(other).astype(float)
    out = {}
    for rho in RHO:
        closed = V + rho**2 * (trace**2 + V)
        ratio, error = ratio_and_error((rho * own + np.sqrt(1 - rho**2) * other) ** 2, closed)
        out[rho] = ratio, error, closed
    return out


def ratio_and_error(x, closed):
    x = x.astype(float)
    return x.mean() / closed, x.std() / np.sqrt(len(x)) / closed


def widened_null(F, eta):
    """False positive rate when the null is widened by sqrt(1 + eta), at the true eta = H / V0"""
    rng, rs = np.random.default_rng(123), np.random.RandomState(9)
    F = F.T.astype(F32)
    for _ in range(2 * BLOCKS):  # continue after the numbers used by second_moments
        rng.standard_normal((PAIRS, len(F)))
    y, z = (rng.standard_normal((PAIRS, len(F))).astype(F32) @ F for _ in range(2))
    z = unit(z)
    r, count = np.abs((unit(y) * z).sum(1)), np.ones(PAIRS)
    for _ in range(SURROGATES):
        count += np.abs((unit(rotate(y, rs)) * z).sum(1)) * np.sqrt(1 + eta) >= r - 1e-7
    return float((count / (SURROGATES + 1) <= 0.05 + 1e-9).mean())


if __name__ == "__main__":
    result = {}
    for name, sd_ratio in PATTERNS.items():
        F = factor(sd_ratio)
        C = F @ F.T
        V, trace, diagonal = (C * C).sum(), np.trace(C), np.diag(C)
        V0 = sum((lam[g] * diagonal[g]).sum() * (diagonal[g] / lam[g]).sum() / len(g) for g in groups)
        out = {"V0": V0, "H": V - V0, "eta": V / V0 - 1, "trace": trace, "N": trace**2 / V}
        out["rates"] = rejection_rates(F)
        out["moments"] = second_moments(F, V0, V, trace)
        out["widened null"] = widened_null(F, out["eta"])
        if name == "length and variance":
            out["moments by rho"] = second_moments_by_rho(F, V, trace)
        result[name] = out
        print(name, out, flush=True)
    save("fig2_association", result)
