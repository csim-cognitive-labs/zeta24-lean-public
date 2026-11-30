#!/usr/bin/env python3
"""E325 — post-traitement de results.json : modes validés, lecture linéarisée de la rencontre, accord A/C avec barres d'erreur."""
import json, numpy as np
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
d = json.load(open("results.json")); rows = d["T2"]
UBAR = 12.7   # ordre de grandeur de log x moyen (phase référencée à x = 1)
out = []; tab = []
for r in rows:
    T = r["T_lu"]; dth_db = -T/(0.25+T*T) - T/(2.25+T*T)       # dθ_s/dβ à β = 1/2
    dphase = r["meet_shift_logx"] * T                            # θ_lu − θ_ligne (mod 2π)
    b_meet = 0.5 + dphase/dth_db
    s_ph = abs(r["sT"]) * UBAR
    s_meet = s_ph/abs(dth_db)
    ok = abs(T - r["T_pub"]) < 0.2 and abs(r["T_pic"] - r["T_pub"]) < 0.5
    tab.append(dict(j=r["j"], T_lu=T, T_pub=r["T_pub"], validated=bool(ok), beta_env=r["beta_env"], sig_env=r["sig_beta_env"],
                    beta_meet_lin=b_meet, sig_meet=s_meet, dtheta_dbeta=dth_db, diff=b_meet-r["beta_env"], amp_ratio=r["amp_read"]/r["amp_line"]))
V = [t for t in tab if t["validated"]]
lines = ["", "## Post-traitement (modes validés : |T_lu − T_pub| < 0,2 ; comparaison à la hauteur publiée seule)", "",
         "| j | T lu | T publié | validé | β enveloppe ± σ | β rencontre (linéarisé) ± σ_T | écart A−C | |a| lu/ligne |", "|---|---|---|---|---|---|---|---|"]
for t in tab:
    lines.append(f"| {t['j']} | {t['T_lu']:.3f} | {t['T_pub']:.3f} | {'oui' if t['validated'] else 'non'} | {t['beta_env']:.3f} ± {t['sig_env']:.3f} | {t['beta_meet_lin']:.2f} ± {t['sig_meet']:.2f} | {t['diff']:+.2f} | {t['amp_ratio']:.2f} |")
be = np.array([t["beta_env"] for t in V]); bm = np.array([t["beta_meet_lin"] for t in V]); sm = np.array([t["sig_meet"] for t in V])
tot = lambda x: f"{np.median(x):.3f}"
cons = np.abs(bm-be) <= 2*np.sqrt(sm**2 + np.array([t['sig_env'] for t in V])**2)
lines += ["", f"Modes validés : {len(V)}/20. β enveloppe : médiane {tot(be)}, min {be.min():.3f}, max {be.max():.3f}. "
          f"β rencontre linéarisé : médiane {tot(bm)}, σ_T médian {np.median(sm):.2f}. "
          f"Accord A/C à 2σ (σ combinées) : {int(cons.sum())}/{len(V)} modes validés ; modes où la rencontre est informative (σ_T < 0,1) : {[t['j'] for t in V if t['sig_meet']<0.1]}.",
          f"Enveloppe des modes validés j ≤ 12 : |β−1/2| max = {max(abs(t['beta_env']-.5) for t in V if t['j']<=12):.3f}."]
open("e325_output.md", "a").write("\n".join(lines) + "\n")
json.dump(tab, open("results_postprocess.json", "w"), indent=1)
fig, ax = plt.subplots(figsize=(9, 5))
for t in tab:
    c = "C0" if t["validated"] else "0.7"
    ax.errorbar(t["j"]-.1, t["beta_env"], yerr=t["sig_env"], fmt="o", color=c)
    ax.errorbar(t["j"]+.1, t["beta_meet_lin"], yerr=t["sig_meet"], fmt="s", color="C1" if t["validated"] else "0.8")
ax.axhline(.5, color="k", lw=.8); ax.set_ylim(-0.5, 1.5); ax.set_xlabel("j (grisé : fréquence lue non validée)")
ax.set_ylabel("β lu depuis les premiers"); ax.set_title("E325 : β par enveloppe (rond) et par rencontre linéarisée (carré, barre = incertitude de T)")
plt.tight_layout(); plt.savefig("e325_beta_env_vs_meeting_errors.png", dpi=110)
print("\n".join(lines))
