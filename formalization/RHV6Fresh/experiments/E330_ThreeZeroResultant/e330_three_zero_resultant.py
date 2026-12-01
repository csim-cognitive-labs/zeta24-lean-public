#!/usr/bin/env python3
"""E330 — trois zéros : la résultante Q_3 construit exactement la somme des contributions S_3^J (Ei = intégration)."""
import json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from run_resultant import run, six_views
from resultant_common import to_json
LOG = []
def log(*a):
    s = " ".join(map(str, a)); print(s, flush=True); LOG.append(s)
R, d = run(3, log)
six_views(d, HERE / "E330_six_vues", "E330 — trois zéros : oscillations q_j, résultante Q_3 = A_3 e^{iΦ_3}, intégration vers S_3^J, comptage J0")
(HERE / "E330_resultats.json").write_text(json.dumps(to_json(R), indent=1, ensure_ascii=False))
with open(HERE / "E330_parametres_initiaux.csv", "w") as f:
    f.write("j,T,amplitude_mode,phase_u0,frequence_u,frequence_x_x0,module_coef_psi,arg_coef_psi,b_x0,b_prime_x0\n")
    for r in R["initial"]["per_zero"]:
        f.write(",".join(f"{r[k]:.15g}" if isinstance(r[k], float) else str(r[k]) for k in
                ("j", "T", "mode_amplitude", "mode_phase_at_u0", "freq_u", "freq_x_at_x0", "psi_coefficient_abs",
                 "psi_coefficient_arg", "b_at_x0", "b_prime_at_x0")) + "\n")
with open(HERE / "E330_ecarts.csv", "w") as f:
    f.write("p_n,p_n1,milieu_gauche,milieu_droit,dF,dJ0,dS3,dE3\n")
    import numpy as np
    m, PX = d["mids"], d["PX"]
    for i in range(len(m) - 1):
        f.write(f"{int(PX[i+1])},{int(PX[i+2]) if i+2 < len(PX) else ''},{m[i]:.1f},{m[i+1]:.1f},"
                f"{d['Fm'][i+1]-d['Fm'][i]:.10f},{d['J0m'][i+1]-d['J0m'][i]:.10f},{d['Sm'][i+1]-d['Sm'][i]:.10f},{d['Em'][i+1]-d['Em'][i]:.10f}\n")
(HERE / "E330_journal.txt").write_text("\n".join(LOG) + "\n")
