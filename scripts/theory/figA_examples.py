"""Examples for Figs. A1 and A2: one map, and its surrogates from the standard model (constant tau and
s = 1) and from the model fitted to the map."""

import numpy as np

from fitted_models import TRUE, cortical_modes, get_model, pattern
from paths import save

SIZES = {"line": (96, 4), "cortex": (400, 6)}  # number of modes and seed
SURROGATES = 2000

if __name__ == "__main__":
    result = {}
    for domain, (J, seed) in SIZES.items():
        model, rng = get_model(domain, J), np.random.default_rng(seed)
        y = model.draw(rng, 1)
        fitted = model.fit(y)[0]
        directions = model.directions(rng, 1, SURROGATES)[0]
        show = (lambda X: X) if domain == "line" else (lambda X: X @ model.nodes.T @ cortical_modes(J)[0].T)
        out = {"map": show(y)[0], "fitted": fitted}
        for name, theta in (("standard", np.array([0.0, 1.0])), ("fitted model", fitted)):
            u = directions * model.power(model.scaled(y, theta[None]))
            X = show(model.maps(u[None], theta[None])[0])
            out[name] = {"maps": X[:3], "sd": X.std(0)}
        out["true sd"] = np.linalg.norm(show(model.synthesis(*TRUE).T), axis=0)
        out["x"] = model.x if domain == "line" else cortical_modes(J)[3]
        result[domain] = out
        print(f"{domain}: fitted a = {fitted[0]:.2f}, s = {fitted[1]:.2f}", end=", ")
        print("largest over smallest tau", np.exp(TRUE[0] * np.ptp(pattern(out["x"]))).round(2))
    save("figA_examples", result)
