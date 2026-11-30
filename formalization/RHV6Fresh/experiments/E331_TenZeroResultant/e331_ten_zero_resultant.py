#!/usr/bin/env python3
"""E331 — dix zéros : même construction qu'E330 ; comparaison 3 contre 10 (compléments, écarts, fenêtres locales,
canal pi) ; extension secondaire 100 / 1000 / 5000 zéros (Odlyzko) ; test des lois candidates sur le complément."""
import json, math, sys
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "E330_ThreeZeroResultant"))
from run_resultant import run, six_views, INK, MUTED, GRID, CAT, P_ALL
from resultant_common import to_json, zeros, S_ei, S_resultant, Fbg, counts
LOG = []
def log(*a):
    s = " ".join(map(str, a)); print(s, flush=True); LOG.append(s)

R3, d3 = run(3, log)
R10, d10 = run(10, log)
six_views(d10, HERE / "E331_six_vues", "E331 — dix zéros : oscillations q_j, résultante Q_10 = A_10 e^{iΦ_10}, intégration vers S_10^J, comptage J0")
OUT = {"N3": R3, "N10": R10}

# ---------------------------------------------------------------- comparaison 3 contre 10 (mêmes milieux d'écarts)
E3, E10 = d3["Em"], d10["Em"]; mids = d3["mids"]
dC = np.diff(d3["J0m"] - d3["Fm"])
cmp = {}
for lab, d in (("3", d3), ("10", d10)):
    dS = np.diff(d["Sm"])
    cmp[lab] = dict(rms_mid=float(np.sqrt(np.mean(d["Em"] ** 2))), max_mid=float(np.max(np.abs(d["Em"]))),
                    corr_gap=float(np.corrcoef(dS, dC)[0, 1]), sign_gap=float(np.mean(np.sign(dS) == np.sign(dC))),
                    rms_grid=float(np.sqrt(np.mean(d["Eg"] ** 2))), max_grid=float(np.max(np.abs(d["Eg"]))))
W = 20
r = np.array([np.sqrt(np.mean(E10[i:i + W] ** 2)) / np.sqrt(np.mean(E3[i:i + W] ** 2)) for i in range(len(E3) - W + 1)])
worse_pts = np.abs(E10) > np.abs(E3)
cmp["local"] = dict(window_gaps=W, n_windows=int(len(r)), frac_windows_worse=float(np.mean(r > 1)),
                    worst_ratio=float(r.max()), worst_window_x=[float(mids[int(np.argmax(r))]), float(mids[int(np.argmax(r)) + W - 1])],
                    frac_midpoints_worse=float(np.mean(worse_pts)),
                    worse_windows=[[float(mids[i]), float(mids[i + W - 1]), float(r[i])] for i in np.flatnonzero(r > 1)[::5]])
# canal pi par écart
for lab, d in (("3", d3), ("10", d10)):
    cmp["pi_" + lab] = dict(rms_mid=float(np.sqrt(np.mean(d["Epi"] ** 2))))
cmp["pi_frac_midpoints_worse"] = float(np.mean(np.abs(d10["Epi"]) > np.abs(d3["Epi"])))
# amplitudes et fréquences résultantes
cmp["resultant"] = {k: dict(mean_A2=OUT["N" + k]["resultant"]["mean_A2"], max_A=OUT["N" + k]["resultant"]["max_A"],
                            min_A=OUT["N" + k]["resultant"]["min_A"],
                            frac_omega_outside=OUT["N" + k]["resultant"]["frac_omega_outside_Tmin_Tmax"]) for k in ("3", "10")}
OUT["comparison_3_10"] = cmp
log(f"[3→10] complément aux milieux RMS {cmp['3']['rms_mid']:.4f} → {cmp['10']['rms_mid']:.4f} ; max {cmp['3']['max_mid']:.3f} → {cmp['10']['max_mid']:.3f} ; "
    f"corr par écart {cmp['3']['corr_gap']:.3f} → {cmp['10']['corr_gap']:.3f} ; signes {cmp['3']['sign_gap']:.3f} → {cmp['10']['sign_gap']:.3f}")
log(f"[3→10] fenêtres de {W} écarts où l'ajout dégrade : {100*cmp['local']['frac_windows_worse']:.1f} % (pire rapport {cmp['local']['worst_ratio']:.2f} sur x ∈ "
    f"[{cmp['local']['worst_window_x'][0]:.0f}, {cmp['local']['worst_window_x'][1]:.0f}]) ; milieux où |E10| > |E3| : {100*cmp['local']['frac_midpoints_worse']:.1f} %")
log(f"[3→10] canal pi RMS {cmp['pi_3']['rms_mid']:.4f} → {cmp['pi_10']['rms_mid']:.4f} ; milieux dégradés {100*cmp['pi_frac_midpoints_worse']:.1f} %")

# ---------------------------------------------------------------- extension secondaire et lois candidates
ext = {}
Ns = [3, 10, 30, 100, 300, 1000, 5000]
for X in (1000.0, 10000.0, 100000.0):
    P = P_ALL[P_ALL <= 2 * X]; PX = P[P <= X]; m = 0.5 * (PX[:-1] + PX[1:])
    _, J0 = counts(P, m); C = J0 - Fbg(m)
    row = {}
    for N in Ns:
        T = zeros(N); S = S_ei(T, m); E = C - S
        lx = np.log(m)
        row[N] = dict(rms=float(np.sqrt(np.mean(E ** 2))), max_abs=float(np.max(np.abs(E))),
                      max_scaled_sqrt=float(np.max(np.abs(E) * lx / np.sqrt(m))),
                      max_scaled_perron=float(np.max(np.abs(E) * T.max() / (m * lx ** 2))),
                      corr_gap=float(np.corrcoef(np.diff(S), np.diff(C))[0, 1]))
        # exposant de l'enveloppe du complément : régression de log max|E| par décade
        dec = np.floor(np.log10(m))
        pts = [(math.log(10 ** (k + 0.5)), math.log(np.max(np.abs(E[dec == k])))) for k in np.unique(dec) if np.sum(dec == k) > 3 and k >= 1]
        if len(pts) >= 3:
            a = np.polyfit(*zip(*pts), 1)[0]; row[N]["envelope_exponent_per_decade"] = float(a)
        log(f"[ext X={X:.0e}] N={N:5d} : RMS {row[N]['rms']:.4f} max {row[N]['max_abs']:.3f} max|E|log x/√x {row[N]['max_scaled_sqrt']:.3f} "
            f"max|E|T_N/(x log² x) {row[N]['max_scaled_perron']:.3f} corr écart {row[N]['corr_gap']:.3f} exposant {row[N].get('envelope_exponent_per_decade', float('nan')):.3f}")
    ext[str(int(X))] = row
    if X == 1000.0:
        CURVES = {N: C - S_ei(zeros(N), m) for N in (3, 10, 100, 1000, 5000)}; MID = m; CORR = C
# méthode 2 pour N = 100 (contrôle de l'égalité au-delà de 10 zéros)
T100 = zeros(100); xe = np.exp(np.linspace(math.log(2), math.log(1000), 1500))
from resultant_common import b_ei_mp
S0 = sum(b_ei_mp(T100, 2.0))
ext["method_equality_N100_max_abs"] = float(np.max(np.abs(S_resultant(T100, xe, 2.0, S0) - S_ei(T100, xe))))
log(f"[ext] N = 100 : max |Ei − intégration de Q_100| = {ext['method_equality_N100_max_abs']:.2e}")
OUT["extension"] = ext

# ---------------------------------------------------------------- figures de comparaison
fig, ax = plt.subplots(4, 1, figsize=(12, 13), sharex=False)
for a in ax:
    a.grid(True, color=GRID, lw=0.6)
    for s in ("top", "right"): a.spines[s].set_visible(False)
xg = d3["xg"]
ax[0].plot(xg, d3["J0g"] - d3["Fg"], color=MUTED, lw=0.7, label="J0 − F (premiers)")
ax[0].plot(xg, d3["Sg"], color=CAT[0], lw=1.2, label="S_3^J")
ax[0].plot(xg, d10["Sg"], color=CAT[1], lw=1.2, label="S_10^J")
ax[0].set_xscale("log"); ax[0].legend(fontsize=8, frameon=False, loc="upper left")
ax[0].set_title("Corrections S_3^J, S_10^J et correction arithmétique J0 − F", fontsize=10, loc="left")
ax[1].plot(xg, d3["Eg"], color=CAT[0], lw=0.7, label=f"E_3^J (RMS {cmp['3']['rms_grid']:.3f})")
ax[1].plot(xg, d10["Eg"], color=CAT[1], lw=0.7, label=f"E_10^J (RMS {cmp['10']['rms_grid']:.3f})")
ax[1].set_xscale("log"); ax[1].legend(fontsize=8, frameon=False, loc="upper left")
ax[1].set_title("Compléments E_N^J = J0 − F − S_N^J", fontsize=10, loc="left")
ax[2].plot(mids[:len(r)], r, color=INK, lw=0.9); ax[2].axhline(1, color=CAT[1], lw=0.8, ls="--")
ax[2].set_xscale("log")
ax[2].set_title(f"Rapport local RMS(E_10)/RMS(E_3) sur {W} écarts consécutifs (> 1 : l'ajout de 7 zéros dégrade localement ; {100*cmp['local']['frac_windows_worse']:.0f} % des fenêtres)", fontsize=10, loc="left")
for N, c in CURVES.items():
    ax[3].plot(MID, c, lw=0.6, label=f"N = {N} (RMS {np.sqrt(np.mean(c**2)):.3f})",
               color={3: CAT[0], 10: CAT[1], 100: CAT[2], 1000: MUTED, 5000: INK}[N])
ax[3].set_xscale("log"); ax[3].legend(fontsize=8, frameon=False, ncol=5, loc="upper left")
ax[3].set_title("Extension (aux milieux d'écarts) : complément E_N^J pour N = 3, 10, 100, 1000, 5000 ; troncature, pas convergence démontrée", fontsize=10, loc="left")
ax[3].set_xlabel("x")
fig.tight_layout()
for e in ("png", "svg"): fig.savefig(HERE / ("E331_comparaison_3_10." + e), dpi=130)
plt.close(fig)

fig, ax = plt.subplots(2, 1, figsize=(12, 7))
for a in ax:
    a.grid(True, color=GRID, lw=0.6)
    for s in ("top", "right"): a.spines[s].set_visible(False)
dS3, dS10 = np.diff(d3["Sm"]), np.diff(d10["Sm"])
ax[0].plot(dC, dS3, "o", ms=3, color=CAT[0], label=f"N = 3 (corr {cmp['3']['corr_gap']:.2f})")
ax[0].plot(dC, dS10, "o", ms=3, color=CAT[1], label=f"N = 10 (corr {cmp['10']['corr_gap']:.2f})")
lim = np.max(np.abs(dC)); ax[0].plot([-lim, lim], [-lim, lim], color=MUTED, lw=0.7)
ax[0].set_xlabel("Δ(J0 − F) sur l'écart (milieu à milieu)"); ax[0].set_ylabel("ΔS_N^J"); ax[0].legend(fontsize=8, frameon=False)
ax[0].set_title("Variations par écart premier, canal J", fontsize=10, loc="left")
ax[1].plot(mids, d3["Epi"], color=CAT[0], lw=0.8, label=f"π0 − B − A_3 (RMS {cmp['pi_3']['rms_mid']:.3f})")
ax[1].plot(mids, d10["Epi"], color=CAT[1], lw=0.8, label=f"π0 − B − A_10 (RMS {cmp['pi_10']['rms_mid']:.3f})")
ax[1].set_xscale("log"); ax[1].legend(fontsize=8, frameon=False); ax[1].set_xlabel("x (milieux d'écarts)")
ax[1].set_title("Canal π (inversion de Möbius, E205) : compléments aux milieux d'écarts", fontsize=10, loc="left")
fig.tight_layout()
for e in ("png", "svg"): fig.savefig(HERE / ("E331_ecarts_canal_pi." + e), dpi=130)
plt.close(fig)

(HERE / "E331_resultats.json").write_text(json.dumps(to_json(OUT), indent=1, ensure_ascii=False))
with open(HERE / "E331_parametres_initiaux.csv", "w") as f:
    f.write("j,T,amplitude_mode,phase_u0,frequence_x_x0,module_coef_psi,b_x0,b_prime_x0\n")
    for q in R10["initial"]["per_zero"]:
        f.write(f"{q['j']},{q['T']:.15g},1,{q['mode_phase_at_u0']:.15g},{q['freq_x_at_x0']:.15g},{q['psi_coefficient_abs']:.15g},{q['b_at_x0']:.15g},{q['b_prime_at_x0']:.15g}\n")
with open(HERE / "E331_ecarts.csv", "w") as f:
    f.write("milieu_gauche,milieu_droit,dF,dJ0,dS3,dS10,E3_droit,E10_droit,Epi3_droit,Epi10_droit\n")
    for i in range(len(mids) - 1):
        f.write(f"{mids[i]:.1f},{mids[i+1]:.1f},{d3['Fm'][i+1]-d3['Fm'][i]:.10f},{d3['J0m'][i+1]-d3['J0m'][i]:.10f},"
                f"{dS3[i]:.10f},{dS10[i]:.10f},{E3[i+1]:.10f},{E10[i+1]:.10f},{d3['Epi'][i+1]:.10f},{d10['Epi'][i+1]:.10f}\n")
(HERE / "E331_journal.txt").write_text("\n".join(LOG) + "\n")
