#!/usr/bin/env python3
"""E342-A PRODUCTEUR — tranches 2D de l'ensemble admissible (remplace l'extrémisation locale, peu fiable).

Pour chaque fenêtre et chaque mode j, les deux autres modes étant fixés à leur estimation θ̂, on balaie une grille
(T_j, β_j) et l'on garde les points où |P(ω) − M_θ(ω)| <= B(ω) en TOUTE sonde ω (P depuis les seuls premiers,
B borne du complément sous (E1), (E2), (E3)). Résultat : étendue de la tranche admissible en T et en β, et
séparation des tranches en T entre modes. Numérique (grille), non certifié ; tranche conditionnelle aux autres modes.
Usage : python3 admissible_slices.py CUT
"""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from spectral_core import Window, complement_bound, prime_power_atoms  # noqa: E402
from inverse_e342 import model, PROBE, D_MAX, N_CUT  # noqa: E402

OUT = Path(__file__).resolve().parent.parent / "producer_out"
CUT = float(sys.argv[1]) if len(sys.argv) > 1 else 28.0
WEIGHTED = len(sys.argv) > 2 and sys.argv[2] == "weighted"   # centre = ajustement pondéré (correction diagnostiquée)


def main():
    atoms = prime_power_atoms(1_100_000)
    res = json.loads((OUT / f"inverse_results_cut{int(CUT)}.json").read_text())
    global WF
    WF = json.loads((OUT / "weighted_fit_cut28.json").read_text()) if WEIGHTED else []
    out = []
    for r in res:
        if not r.get("resolved"):
            continue
        win = Window(2, r["window"][1], r["K"])
        probe = PROBE[PROBE < CUT]
        Pp, _ = win.prime_side(atoms, probe)
        Bp, _ = complement_bound(win, probe, CUT, D_MAX, n_cut_exact=N_CUT)
        th = np.array(r["theta_hat"] if "theta_hat" in r else np.ravel(list(zip(r["T_hat"], r["beta_hat"]))))
        if WEIGHTED:
            th = np.array(next(w["theta_weighted"] for w in WF if w["window"] == r["window"]))
        rec = dict(window=r["window"], cut=CUT, K=r["K"], slices=[])
        for j in range(3):
            others = np.delete(th, [2 * j, 2 * j + 1])
            base = Pp - model(win, others, probe)
            def scan(cT, cb, hT, hb, n=121):
                Tg = np.linspace(cT - hT, cT + hT, n)
                bg = np.linspace(max(cb - hb, 0.0), min(cb + hb, 1.0), n)
                ok = np.zeros((n, n), dtype=bool)
                for a_, T in enumerate(Tg):
                    M = np.array([win.mode(T, be, probe) for be in bg])
                    ok[a_] = np.all(np.abs(base[None, :] - M) <= Bp[None, :], axis=1)
                return Tg, bg, ok
            cT, cb = th[2 * j], th[2 * j + 1]
            hT = hb = max(r["halfwidth_T_lin"][j], 1e-7) * 3
            found = None
            for it in range(14):
                Tg, bg, ok = scan(cT, cb, hT, hb)
                if not ok.any():
                    if found is None:
                        hT *= 3; hb *= 3          # élargir (région peut-être hors grille)
                        if hT > 20:
                            break
                        continue
                    break
                ia, ib = np.where(ok)
                tT = ia.min() == 0 or ia.max() == len(Tg) - 1
                tb = (ib.min() == 0 and bg[0] > 0) or (ib.max() == len(bg) - 1 and bg[-1] < 1)
                found = dict(T=[float(Tg[ia.min()]), float(Tg[ia.max()])], beta=[float(bg[ib.min()]), float(bg[ib.max()])],
                             step_T=float(Tg[1] - Tg[0]), step_beta=float(bg[1] - bg[0]), n_ok=int(ok.sum()),
                             touches_border=bool(tT or tb))
                if tT or tb:
                    hT *= 2 if tT else 1; hb *= 2 if tb else 1
                    if hT > 20:
                        break
                    continue
                if found["n_ok"] < 400:          # zoom : recentrer et resserrer la grille sur la région trouvée
                    cT = 0.5 * (Tg[ia.min()] + Tg[ia.max()]); cb = 0.5 * (bg[ib.min()] + bg[ib.max()])
                    hT = 0.5 * (Tg[ia.max()] - Tg[ia.min()]) + 2 * (Tg[1] - Tg[0])
                    hb = 0.5 * (bg[ib.max()] - bg[ib.min()]) + 2 * (bg[1] - bg[0])
                    continue
                break
            if found is None:
                rec["slices"].append(dict(j=j + 1, empty=True))
            else:
                rec["slices"].append(dict(j=j + 1, empty=False, **found))
        s = [x for x in rec["slices"] if not x.get("empty")]
        rec["T_slices_disjoint"] = len(s) == 3 and all(s[k]["T"][1] < s[k + 1]["T"][0] for k in range(2))
        out.append(rec)
        print(json.dumps(rec)); sys.stdout.flush()
    (OUT / (f"admissible_slices_weighted_cut{int(CUT)}.json" if WEIGHTED else f"admissible_slices_cut{int(CUT)}.json")).write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
