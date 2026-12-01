#!/usr/bin/env python3
"""E342-A VALIDATEUR — diagnostic de la remontée de l'erreur sur ρ3 à [2, 999959] (ajustement pondéré).
Cause testée : fuite des zéros AU-DESSUS de la coupure (γ4 ≈ 30.42, γ5 ≈ 32.94, ...) dans la bande ]5, 28[ ; elle croît
avec x_b (facteur e^{b/2} de la fenêtre) alors que B la majore sans la retirer. Test (validateur seulement, il utilise
les zéros publiés) : retirer de P les contributions des zéros 4..N publiés, réajuster les trois modes, comparer."""
import json, sys
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE / "producer")); sys.path.insert(0, str(HERE / "validator"))
from spectral_core import Window, complement_bound, prime_power_atoms
from inverse_e342 import model, PROBE, D_MAX, N_CUT
from validate_e342 import load_zeros
Tc, _, Tall = load_zeros()
atoms = prime_power_atoms(1_100_000)
wf = {r["window"][1]: r for r in json.loads((HERE / "producer_out" / "weighted_fit_cut28.json").read_text())}
out = {}
for xb in (100019, 999959):
    r = wf[xb]; win = Window(2, xb, r["K"]); probe = PROBE[PROBE < 28]
    P, _ = win.prime_side(atoms, probe); B, _ = complement_bound(win, probe, 28.0, D_MAX, n_cut_exact=N_CUT)
    res = {}
    for nrem in (0, 2, 50, 1000):
        Pc = P - sum(win.mode(t, 0.5, probe) for t in Tall[3:3 + nrem]) if nrem else P
        f = lambda x: np.concatenate([((Pc - model(win, x, probe)) / B).real, ((Pc - model(win, x, probe)) / B).imag])
        s = least_squares(f, np.array(r["theta_weighted"]), xtol=1e-15, ftol=1e-15, gtol=1e-15)
        res[nrem] = dict(err_T3=float(s.x[4] - Tc[2]), err_b3=float(s.x[5] - 0.5), err_T2=float(s.x[2] - Tc[1]))
    out[xb] = res
    print(xb, json.dumps(res))
(HERE / "validator_out" / "diag_rho3_leakage.json").write_text(json.dumps(out, indent=1))

# Second test : arrêt prématuré de l'optimiseur (coût pondéré ~1e-12, critères relatifs satisfaits d'emblée).
# Itérations de Gauss–Newton explicites sur les résidus pondérés (sans données de zéros dans l'itération).
from inverse_e342 import jacobian_at
gn = {}
for xb in (100019, 999959):
    r = wf[xb]; win = Window(2, xb, r["K"]); probe = PROBE[PROBE < 28]
    P, _ = win.prime_side(atoms, probe); B, _ = complement_bound(win, probe, 28.0, D_MAX, n_cut_exact=N_CUT)
    x = np.array(r["theta_weighted"]); hist = []
    for it in range(6):
        rr = (P - model(win, x, probe)) / B
        J = jacobian_at(win, x, probe) / np.concatenate([B, B])[:, None]
        d, *_ = np.linalg.lstsq(J, np.concatenate([rr.real, rr.imag]), rcond=None)
        x = x + d
        hist.append(dict(it=it, err_T3=float(x[4] - Tc[2]), err_b3=float(x[5] - 0.5), step=float(np.max(np.abs(d)))))
    gn[xb] = hist
    print("GN", xb, json.dumps(hist[-1]), "pas initial", hist[0]["step"])
out["gauss_newton"] = gn
(HERE / "validator_out" / "diag_rho3_leakage.json").write_text(json.dumps(out, indent=1))
