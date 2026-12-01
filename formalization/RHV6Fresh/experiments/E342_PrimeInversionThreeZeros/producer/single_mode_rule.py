#!/usr/bin/env python3
"""E342-A PRODUCTEUR — règle d'extraction mode par mode (mécanisme explicite, sans ajustement global).

Pour chaque fenêtre fermée [2, x_b] et chaque pic aveugle de |P(ω)| (P calculé depuis les seuls premiers) :
  1. FRÉQUENCE : T̂ = position du maximum local de |P(ω)| (raffinement par recherche dorée) ;
  2. AMPLITUDE : A = |P(T̂)| ; quantum canonique ∫w ; rapport A/∫w ;
  3. POSITION RADIALE : à coefficient canonique (m = 1), le mode vaut au pic −[Ŵ(d) + Ŵ(d − 2iT̂)] ;
     Ŵ(d) = ∫ w(u) e^{du} du est strictement croissant en d (Lean : `modeValue_strictMono`, E341),
     donc d̂ est l'unique solution de |Ŵ(d) + Ŵ(d − 2iT̂)| = A, β̂ = 1/2 + d̂ ;
  4. PHASE : arg P(T̂) comparé à la phase canonique arg(−Ŵ(d̂) − Ŵ(d̂ − 2iT̂)) ≈ π ; l'écart mesure la contamination par
     les autres modes et le complément (aucune correction imposée).
Puis la même règle APRÈS retrait des deux autres modes estimés par la règle elle-même (deux itérations).
Aucune donnée de zéro (contrôlé par noncircularity_check.py).
"""
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import brentq, minimize_scalar

sys.path.insert(0, str(Path(__file__).resolve().parent))
from spectral_core import Window, prime_power_atoms  # noqa: E402

OUT = Path(__file__).resolve().parent.parent / "producer_out"
CUT = int(sys.argv[1]) if len(sys.argv) > 1 else 28


def main():
    atoms = prime_power_atoms(1_100_000)
    res30 = json.loads((OUT / f"inverse_results_cut{CUT}.json").read_text())
    rows = []
    for r in res30:
        if not r.get("resolved"):
            continue
        xb, K = r["window"][1], r["K"]
        win = Window(2, xb, K)
        intw = r["intw"]

        def Pof(om):
            return win.prime_side(atoms, np.atleast_1d(np.asarray(om, dtype=float)))[0][0]

        def extract(peaks, others_fn):
            est = []
            for j, t0 in enumerate(peaks):
                f = lambda om: -abs(Pof(om) - others_fn(j, om))
                T = minimize_scalar(f, bounds=(t0 - 0.3, t0 + 0.3), method="bounded",
                                    options=dict(xatol=1e-12)).x
                A = abs(Pof(T) - others_fn(j, T))
                g = lambda d: abs(win.W_hat(d) + win.W_hat(d - 2j * T)) - A
                try:
                    d = brentq(g, -0.5, 0.5, xtol=1e-15)
                except ValueError:
                    d = float("nan")
                ph = np.angle(Pof(T) - others_fn(j, T))
                ph_can = np.angle(-(win.W_hat(d) + win.W_hat(d - 2j * T))) if d == d else float("nan")
                est.append(dict(T=float(T), A=float(A), A_over_quantum=float(A / intw), beta=float(0.5 + d),
                                phase=float(ph), phase_canonical=float(ph_can),
                                phase_gap=float(np.angle(np.exp(1j * (ph - ph_can))))))
            return est

        e0 = extract(r["blind_peaks"], lambda j, om: 0.0)
        e = e0
        for _ in range(2):
            prev = e
            e = extract([x["T"] for x in prev],
                        lambda j, om, prev=prev: sum(win.mode(prev[k]["T"], prev[k]["beta"], np.array([om]))[0]
                                                     for k in range(3) if k != j and prev[k]["beta"] == prev[k]["beta"]))
        rows.append(dict(window=[2, xb], K=K, quantum=intw, isolated=e0, after_removal=e))
        print(json.dumps(dict(window=xb, T_iso=[round(x["T"], 9) for x in e0], beta_iso=[round(x["beta"], 9) for x in e0],
                              T_rule=[round(x["T"], 10) for x in e], beta_rule=[round(x["beta"], 10) for x in e],
                              phase_gap=[round(x["phase_gap"], 6) for x in e])))
        sys.stdout.flush()
    (OUT / f"single_mode_rule_cut{CUT}.json").write_text(json.dumps(rows, indent=1))


if __name__ == "__main__":
    main()
