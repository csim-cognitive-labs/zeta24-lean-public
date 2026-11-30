#!/usr/bin/env python3
"""E342-A PRODUCTEUR — contrôle des modes FANTÔMES (aucune donnée de zéro).

Un fantôme est un pic ou un mode que l'inversion produirait sans zéro correspondant : lobe secondaire de la fenêtre,
fuite d'un mode voisin ou d'un zéro au-dessus de la coupure, ou quatrième mode caché dans le résidu.
Pour chaque fenêtre (ajustement pondéré weighted_fit_cut28.json) :
  1. tous les maxima locaux de |P(ω)| sur ]0, 32[, avec leur hauteur relative au quantum ∫w, classés en
     « expliqués par les trois modes » (|P − M_θ̂| <= B au pic) ou « non expliqués » ;
  2. résidu après retrait des trois modes : max |P − M_θ̂| / B sur la bande ]5, 28[ (<= 1 : aucun mode supplémentaire requis) ;
  3. quatrième mode hypothétique de hauteur T ∈ ]5, 28[ : amplitude minimale d'un zéro isolé ON, |Ŵ(0) + Ŵ(−2iT)|, et
     d'une paire miroir (β, 1 − β), >= 2 quanta (Lean `pair_value_ge_two_quanta`), comparée à |résidu(T)| + B(T).
     Un mode supplémentaire est EXCLU par les données premières seules si son amplitude minimale dépasse |résidu| + B.
     (Un zéro supplémentaire sous 28 est déjà exclu par le comptage Lean N(28) = 3 ; ce test est indépendant du comptage.)
"""
import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from spectral_core import Window, complement_bound, prime_power_atoms  # noqa: E402
from inverse_e342 import model, D_MAX, N_CUT  # noqa: E402

OUT = Path(__file__).resolve().parent.parent / "producer_out"
CUT = 28.0
OM = np.arange(0.05, 32.0, 0.01)


def intervals(x, mask):
    out, start = [], None
    for xi, m in zip(x, mask):
        if m and start is None:
            start = xi
        if not m and start is not None:
            out.append([round(float(start), 2), round(float(prev), 2)]); start = None
        prev = xi
    if start is not None:
        out.append([round(float(start), 2), round(float(prev), 2)])
    return out


def main():
    atoms = prime_power_atoms(1_100_000)
    wf = json.loads((OUT / "weighted_fit_cut28.json").read_text())
    out = []
    for r in wf:
        win = Window(2, r["window"][1], r["K"])
        th = np.array(r["theta_weighted"])
        P, _ = win.prime_side(atoms, OM)
        M = model(win, th, OM)
        q = float(win.W_hat(0.0).real)
        a = np.abs(P)
        loc = [i for i in range(1, len(OM) - 1) if a[i] >= a[i - 1] and a[i] >= a[i + 1] and a[i] > 1e-3 * q]
        band = (OM > 5) & (OM < CUT)
        Bb, _ = complement_bound(win, OM[band], CUT, D_MAX, n_cut_exact=N_CUT)
        res = np.abs(P[band] - M[band])
        ratio = res / Bb
        peaks = []
        for i in loc:
            inband = bool(5 < OM[i] < CUT)
            if inband:
                k = np.searchsorted(OM[band], OM[i])
                k = min(k, len(Bb) - 1)
                expl = bool(res[k] <= Bb[k])
            else:
                expl = None
            peaks.append(dict(omega=float(OM[i]), abs_over_quantum=float(a[i] / q), in_band=inband, explained_by_3_modes=expl))
        # quatrième mode : amplitude minimale (ON isolé) et paire miroir (>= 2 quanta, Lean)
        Tb = OM[band]
        amp_on = np.abs(win.W_hat(0.0 + 0j) + win.W_hat(-2j * Tb))
        dgrid = np.linspace(0.0, 0.5, 51)
        amp_pair = np.min([np.abs(win.W_hat(d) + win.W_hat(-d) + win.W_hat(d - 2j * Tb) + win.W_hat(-d - 2j * Tb))
                           for d in dgrid], axis=0)
        excl_on = amp_on > res + Bb
        excl_pair = amp_pair > res + Bb
        rec = dict(window=r["window"], K=r["K"], quantum=q, n_peaks=len(peaks), peaks=peaks,
                   max_resid_over_B_band=float(ratio.max()),
                   fourth_mode_ON_excluded_fraction=float(excl_on.mean()),
                   fourth_pair_excluded_fraction=float(excl_pair.mean()),
                   fourth_ON_not_excluded_intervals=intervals(Tb, ~excl_on),
                   fourth_pair_not_excluded_intervals=intervals(Tb, ~excl_pair))
        out.append(rec)
        print(json.dumps(dict(window=r["window"][1], n_peaks=len(peaks),
                              peaks=[(round(p["omega"], 2), round(p["abs_over_quantum"], 3), p["explained_by_3_modes"]) for p in peaks if p["abs_over_quantum"] > 0.05],
                              max_resid_over_B=round(rec["max_resid_over_B_band"], 4),
                              excl_ON=round(rec["fourth_mode_ON_excluded_fraction"], 4),
                              excl_pair=round(rec["fourth_pair_excluded_fraction"], 4),
                              ON_not_excl=rec["fourth_ON_not_excluded_intervals"])))
        sys.stdout.flush()
    (OUT / "ghost_check_cut28.json").write_text(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
