#!/usr/bin/env python3
"""E342-A PRODUCTEUR — encadrement autour de l'ajustement pondéré (weighted_fit_cut28.json).

Ensemble admissible  Adm = {θ : |P(ω) − M_θ(ω)| <= B(ω) en toute sonde ω}  (P : premiers ; B : complément borné).
(a) Encadrement CONJOINT linéarisé : pour chaque coordonnée i, max / min δ_i sous
       |Re, Im de (P − M_θ̂ − J δ)(ω)| <= B(ω)  (programme linéaire, contrainte en norme sup par composante,
       légèrement plus forte que le module : boîte intérieure à √2 près, signalé) ;
    contrôle de non-linéarité : |M_{θ̂+δ} − M_θ̂ − Jδ| / B aux sommets de la boîte.
(b) Tranches 2D conditionnelles (autres modes fixés à θ̂ pondéré), grille raffinée.
Numérique, non certifié (pas d'arithmétique d'intervalles) ; aucune donnée de zéro.
"""
import json
import sys
from itertools import product
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parent))
from spectral_core import Window, complement_bound, prime_power_atoms  # noqa: E402
from inverse_e342 import model, PROBE, D_MAX, N_CUT, jacobian_at  # noqa: E402

OUT = Path(__file__).resolve().parent.parent / "producer_out"
CUT = float(sys.argv[1]) if len(sys.argv) > 1 else 28.0


def main():
    atoms = prime_power_atoms(1_100_000)
    wf = json.loads((OUT / f"weighted_fit_cut{int(CUT)}.json").read_text())
    out = []
    for r in wf:
        win = Window(2, r["window"][1], r["K"])
        probe = PROBE[PROBE < CUT]
        Pp, _ = win.prime_side(atoms, probe)
        Bp, _ = complement_bound(win, probe, CUT, D_MAX, n_cut_exact=N_CUT)
        th = np.array(r["theta_weighted"])
        r0 = Pp - model(win, th, probe)
        J = jacobian_at(win, th, probe)                     # (2m, 6) : Re puis Im
        rv = np.concatenate([r0.real, r0.imag]); Bv = np.concatenate([Bp, Bp])
        # mise à l'échelle (B peut valoir 1e-10) : lignes divisées par B, variables δ = S·η
        Jw = J / Bv[:, None]; rw = rv / Bv
        S = np.maximum(np.abs(np.linalg.pinv(Jw)).sum(1), 1e-300)
        Js = Jw * S[None, :]
        A_ub = np.vstack([Js, -Js]); b_ub = np.concatenate([1 + rw, 1 - rw])   # |rw − Js η| <= 1
        box = np.zeros((6, 2)); ok_lp = True
        for i in range(6):
            for k, sgn in enumerate((+1, -1)):
                c = np.zeros(6); c[i] = -sgn
                lp = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)] * 6, method="highs")
                ok_lp &= lp.status == 0
                box[i, 0 if sgn < 0 else 1] = lp.x[i] * S[i] if lp.status == 0 else np.nan
        # sommets : contrôle du terme non linéaire
        nl = 0.0
        for signs in product((0, 1), repeat=6):
            d = np.array([box[i, s] for i, s in enumerate(signs)])
            lin = J @ d
            true = np.concatenate([(model(win, th + d, probe) - model(win, th, probe)).real,
                                   (model(win, th + d, probe) - model(win, th, probe)).imag])
            nl = max(nl, float(np.max(np.abs(true - lin) / Bv)))
        enc = dict(T=[[float(th[2 * j] + box[2 * j, 0]), float(th[2 * j] + box[2 * j, 1])] for j in range(3)],
                   beta=[[float(th[2 * j + 1] + box[2 * j + 1, 0]), float(th[2 * j + 1] + box[2 * j + 1, 1])] for j in range(3)])
        rec = dict(window=r["window"], K=r["K"], theta=th.tolist(), lp_ok=bool(ok_lp), joint_linearized=enc,
                   nonlinear_over_B_at_vertices=nl,
                   T_disjoint=all(enc["T"][j][1] < enc["T"][j + 1][0] for j in range(2)),
                   quantum=float(win.W_hat(0.0).real), B_at_modes=complement_bound(win, th[0::2], CUT, D_MAX, n_cut_exact=N_CUT)[0].tolist())
        out.append(rec)
        print(json.dumps(dict(window=r["window"][1], T=[[round(a, 11) for a in t] for t in enc["T"]],
                              beta=[[round(a, 11) for a in t] for t in enc["beta"]], nonlin=round(nl, 4), disjoint=rec["T_disjoint"])))
        sys.stdout.flush()
    (OUT / f"weighted_enclosure_cut{int(CUT)}.json").write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
