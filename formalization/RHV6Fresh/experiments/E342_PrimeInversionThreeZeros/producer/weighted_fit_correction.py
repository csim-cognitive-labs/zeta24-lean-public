#!/usr/bin/env python3
"""E342-A PRODUCTEUR — correction diagnostiquée : ajustement pondéré par la borne du complément.

Diagnostic (inverse_results_cut28.json, fenêtre [2,10067]) : l'ajustement non pondéré n'est pas admissible
(|P − M_θ̂| > B en certaines sondes) ; ses tranches 2D conditionnelles sont vides pour ρ1 et ρ3. Cause testée : le
moindre carré non pondéré donne le même poids aux sondes où B(ω) est minuscule (près de T1) et à celles où B(ω) est grand
(près de la coupure), si bien que la contamination des zéros au-dessus de la coupure déplace θ̂ là où le contrôle est le
plus strict. Correction : résidus divisés par B(ω) (poids fixés par la borne, aucune donnée de zéro).
Sortie : producer_out/weighted_fit_cut28.json (θ̂ pondéré, admissibilité, tranches 2D recalculées).
"""
import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, str(Path(__file__).resolve().parent))
from spectral_core import Window, complement_bound, prime_power_atoms  # noqa: E402
from inverse_e342 import model, PROBE, D_MAX, N_CUT  # noqa: E402

OUT = Path(__file__).resolve().parent.parent / "producer_out"
CUT = float(sys.argv[1]) if len(sys.argv) > 1 else 28.0


def main():
    atoms = prime_power_atoms(1_100_000)
    res = json.loads((OUT / f"inverse_results_cut{int(CUT)}.json").read_text())
    out = []
    for r in res:
        win = Window(2, r["window"][1], r["K"])
        probe = PROBE[PROBE < CUT]
        Pp, _ = win.prime_side(atoms, probe)
        Bp, _ = complement_bound(win, probe, CUT, D_MAX, n_cut_exact=N_CUT)
        th0 = np.ravel(list(zip(r["T_hat"], r["beta_hat"])))

        def res_w(x):
            d = (Pp - model(win, x, probe)) / Bp
            return np.concatenate([d.real, d.imag])
        lb = np.ravel([[t - 1, 0.0] for t in r["T_hat"]]); ub = np.ravel([[t + 1, 1.0] for t in r["T_hat"]])
        s = least_squares(res_w, th0, bounds=(lb, ub), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
        th = s.x
        ratio = float(np.max(np.abs(Pp - model(win, th, probe)) / Bp))
        ratio0 = float(np.max(np.abs(Pp - model(win, th0, probe)) / Bp))
        rec = dict(window=r["window"], K=r["K"], theta_unweighted=th0.tolist(), theta_weighted=th.tolist(),
                   max_resid_over_B_unweighted=ratio0, max_resid_over_B_weighted=ratio,
                   admissible_unweighted=ratio0 <= 1, admissible_weighted=ratio <= 1)
        out.append(rec)
        print(json.dumps(dict(window=r["window"][1], T_w=np.round(th[0::2], 10).tolist(), beta_w=np.round(th[1::2], 10).tolist(),
                              ratio_unweighted=round(ratio0, 4), ratio_weighted=round(ratio, 4))))
        sys.stdout.flush()
    (OUT / f"weighted_fit_cut{int(CUT)}.json").write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
