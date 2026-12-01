#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""E265 — RECONSTRUCTION ÉCART PAR ÉCART : S_n^(N) et E_n^(N) pour N ∈ {1,…,300} et référence 5000, chaque écart
enregistré ; signes, compensations internes, Tours dominantes, table de convergence ; effet de la convention des sauts
(valeurs ponctuelles J0(p) : milieu / gauche / droite contre la formule explicite). Figures D et F."""
import sys, os, csv, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e264_e267_common import *

T0 = time.time()
OUT = os.path.join(HERE, "E265_reconstruction")
d = np.load(os.path.join(DATA, "e264_matrix.npz"))
CJ, CPSI, DJ0, DLI, RTR, DRPSI, SJ_ALL, SPSI_ALL = (d[k] for k in ["CJ", "CPSI", "DJ0", "DLI", "RTR", "DRPSI", "SJ_ALL", "SPSI_ALL"])
LOGL = []
def log(s): print(s); LOGL.append(s)

CUMJ = np.cumsum(CJ, axis=0); CUMP = np.cumsum(CPSI, axis=0)
BASE = DLI + RTR
S = {N: BASE + CUMJ[N - 1] for N in N_LIST}; S[5000] = BASE + SJ_ALL
E = {N: DJ0 - S[N] for N in S}
SP = {N: CUMP[N - 1] for N in N_LIST}; SP[5000] = SPSI_ALL
EP = {N: DRPSI - SP[N] for N in SP}
NS = N_LIST + [5000]

# ---------------------------------------------------------------- toutes les erreurs locales (CSV)
with open(os.path.join(OUT, "e265_errors_per_gap.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["n", "p_n", "p_n1", "g_n", "Delta_J0", "Delta_li_plus_R"] + [f"S_J_{N}" for N in NS] + [f"E_J_{N}" for N in NS]
               + ["Delta_Rpsi"] + [f"E_psi_{N}" for N in NS])
    for n in range(NGAP):
        w.writerow([n + 1, int(PA[n]), int(PB[n]), int(G[n]), f"{DJ0[n]:.10f}", f"{BASE[n]:.10f}"]
                   + [f"{S[N][n]:.10f}" for N in NS] + [f"{E[N][n]:.6e}" for N in NS] + [f"{DRPSI[n]:.10f}"]
                   + [f"{EP[N][n]:.6e}" for N in NS])

# ---------------------------------------------------------------- table de convergence (plages d'écarts)
RANGES = [("1-50 (p ≤ 233)", 0, 50), ("1-300 (p ≤ 1993)", 0, 300), ("1-1000 (p ≤ 7927)", 0, 1000), ("1001-5000 (p ≤ 48619)", 1000, 5000)]
conv_rows = []
for N in NS:
    for lab, lo, hi in RANGES:
        e = np.abs(E[N][lo:hi]); ep = np.abs(EP[N][lo:hi])
        conv_rows.append({"N": N, "plage": lab, "J_mediane": np.median(e), "J_p95": np.percentile(e, 95), "J_max": e.max(),
                          "psi_mediane": np.median(ep), "psi_p95": np.percentile(ep, 95), "psi_max": ep.max()})
with open(os.path.join(OUT, "e265_convergence_table.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(conv_rows[0].keys())); w.writeheader()
    for r in conv_rows: w.writerow({k: (f"{v:.4e}" if isinstance(v, float) else v) for k, v in r.items()})
log("[E265] table de convergence |E_n^(N)| (J / psi) :")
log("| N | plage | J médiane | J p95 | J max | ψ médiane | ψ p95 | ψ max |")
log("|---|---|---|---|---|---|---|---|")
for r in conv_rows:
    log(f"| {r['N']} | {r['plage']} | {r['J_mediane']:.2e} | {r['J_p95']:.2e} | {r['J_max']:.2e} | {r['psi_mediane']:.2e} | {r['psi_p95']:.2e} | {r['psi_max']:.2e} |")

# résolution : largeur logarithmique de l'écart contre pi/T_N
res = {}
for N in [300, 5000]:
    T = TS[N - 1]; w = LB - LA
    res[N] = {"pi_sur_T": math.pi / T, "fraction_ecarts_resolus_1000": float(np.mean(w[:1000] > math.pi / T)),
              "dernier_ecart_resolu_p": float(PA[np.nonzero(w > math.pi / T)[0].max()]) if np.any(w > math.pi / T) else None}
    log(f"[E265] résolution N={N} : pi/T_N = {math.pi/T:.2e} ; écarts (≤1000) de largeur log > pi/T_N : {res[N]['fraction_ecarts_resolus_1000']:.3f}")

# ---------------------------------------------------------------- signes, compensations, Tours dominantes (N = 300, 1000 écarts)
M = CJ[:, :1000]
tot = M.sum(axis=0); absmax = np.abs(M).max(axis=0); imax = np.abs(M).argmax(axis=0)
share = absmax / np.abs(M).sum(axis=0)
canc = np.abs(tot) / np.abs(M).sum(axis=0)
internal_comp = np.abs(tot) < absmax
dominant = share > 0.5
pos_frac = np.mean(M > 0)
sign_changes_along_height = np.mean(np.diff(np.sign(M), axis=0) != 0)
log(f"[E265] N=300, 1000 écarts : fraction de contributions > 0 : {pos_frac:.3f} ; changements de signe entre zéros consécutifs (par cellule) : {sign_changes_along_height:.3f}")
log(f"[E265] écarts avec compensation interne (|Σ| < max_j |C|) : {internal_comp.mean():.3f} ; écarts dominés par une Tour (part > 50 %) : {dominant.mean():.4f} ({dominant.sum()}/1000)")
log(f"[E265] rapport d'annulation |Σ|/Σ|C| : médiane {np.median(canc):.3f}, p5 {np.percentile(canc,5):.3f}, p95 {np.percentile(canc,95):.3f}")
log(f"[E265] indice du zéro dominant : zéro 1 sur {np.mean(imax==0):.3f} des écarts ; zéros 1–3 sur {np.mean(imax<3):.3f} ; zéros > 100 sur {np.mean(imax>=100):.3f}")
# évolution avec la hauteur : |C_{j,n}| moyen sur 1000 écarts par zéro, pente log-log en T
meanabs = np.abs(M).mean(axis=1)
slopeT = np.polyfit(np.log(TS[:300]), np.log(meanabs), 1)[0]
log(f"[E265] |C_{{j,n}}| moyen (1000 écarts) : zéro 1 {meanabs[0]:.4f}, zéro 10 {meanabs[9]:.4f}, zéro 100 {meanabs[99]:.4f}, zéro 300 {meanabs[299]:.4f} ; pente log-log en T_j : {slopeT:.3f} (enveloppe locale 2g p^(-1/2)/log p indépendante de T tant que T g/p << 1, puis ∝ 1/T : la pente mesurée est intermédiaire)")
with open(os.path.join(OUT, "e265_gap_structure_N300.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["n", "p_n", "somme_300", "max_abs", "j_dominant", "part_dominante", "annulation", "compensation_interne"])
    for n in range(1000):
        w.writerow([n + 1, int(PA[n]), f"{tot[n]:.6e}", f"{absmax[n]:.6e}", imax[n] + 1, f"{share[n]:.4f}", f"{canc[n]:.4f}", int(internal_comp[n])])

# ---------------------------------------------------------------- convention des sauts : différences et valeurs ponctuelles
t = time.time()
# (a) différences par écart : les trois conventions coïncident (les bornes sont des premiers, les puissances sont intérieures)
dj_g = J0(PB, "gauche") - J0(PA, "gauche"); dj_d = J0(PB, "droite") - J0(PA, "droite"); dj_m = J0(PB, "milieu") - J0(PA, "milieu")
log(f"[E265] convention, DIFFÉRENCES par écart : max|milieu−gauche| {np.abs(dj_m-dj_g).max():.1e}, max|milieu−droite| {np.abs(dj_m-dj_d).max():.1e}, max|milieu−DJ0| {np.abs(dj_m-DJ0).max():.1e}")
# (b) valeurs ponctuelles aux premiers p ≤ 233 (50 premiers) : F(p) + somme 5000 zéros contre J0(p) selon la convention
pts = PA[:50]
recon = F_point(pts) + bJ_point(pts, 5000)
err_conv = {c: np.abs(J0(pts, c) - recon) for c in ["milieu", "gauche", "droite"]}
for c in err_conv:
    log(f"[E265] convention « {c} », valeurs ponctuelles J0(p), p ≤ 233, 5000 zéros : médiane |J0 − recon| {np.median(err_conv[c]):.3e}, max {err_conv[c].max():.3e}")
log(f"[E265] convention — {time.time()-t:.1f} s")
with open(os.path.join(OUT, "e265_convention_points.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["p", "recon_5000", "J0_milieu", "J0_gauche", "J0_droite"])
    for i, p in enumerate(pts):
        w.writerow([int(p), f"{recon[i]:.8f}", f"{J0(p,'milieu')[0]:.4f}", f"{J0(p,'gauche')[0]:.4f}", f"{J0(p,'droite')[0]:.4f}"])

# ---------------------------------------------------------------- Figure D : reconstruction progressive, p de 2 à 233
fig, axs = plt.subplots(3, 2, figsize=(11, 9), sharex=True, sharey=True)
xs = PA[:50]
for ax, N in zip(axs.ravel(), [3, 10, 50, 100, 200, 300]):
    ax.step(xs, DJ0[:50], where="post", color="black", lw=1.1, label="cible exacte ΔJ0 (milieu des sauts)")
    ax.step(xs, BASE[:50], where="post", color=GREY, lw=0.9, ls="--", label="fond Δli + correctif trivial R")
    ax.step(xs, S[N][:50], where="post", color=PAL[0], lw=1.0, label=f"reconstruction partielle N = {N}")
    ax.step(xs, S[5000][:50], where="post", color=PAL[1], lw=0.7, alpha=0.8, label="référence 5000 zéros (troncature)")
    ax.set_title(f"N = {N} zéros — médiane |E| = {np.median(np.abs(E[N][:50])):.2e}", fontsize=9)
    ax.set_ylim(0.3, 2.3)
axs[0, 0].legend(fontsize=7, loc="upper left")
for ax in axs[-1]: ax.set_xlabel("p_n (écart [p_n, p_{n+1}], valeur portée à gauche)")
for ax in axs[:, 0]: ax.set_ylabel("ΔJ0 par écart")
fig.suptitle("E265 — Reconstruction progressive écart par écart, canal J, p de 2 à 233 (50 écarts)", fontsize=10)
savefig(fig, "E265_D_reconstruction_progressive")

# ---------------------------------------------------------------- Figure F : zooms de synchronisation (même échelle y par ligne)
big = np.argsort(-G[:5000])
big_idx = [i for i in big if PA[i] >= 1000][:2]
high_idx = [np.searchsorted(PA, 7000), np.searchsorted(PA, 40000)]
windows = [[("p 2–53", 0, 16), ("p 53–149", 16, 35), ("p 149–233", 35, 51)],
           [(f"grand écart g={int(G[i])} autour de p={int(PA[i])}", max(0, i - 6), i + 7) for i in big_idx],
           [(f"haute abscisse p ≈ {int(PA[i])}", i - 6, i + 7) for i in high_idx]]
fig = plt.figure(figsize=(13, 10))
gs = fig.add_gridspec(3, 6)
for r, row in enumerate(windows):
    ncol = len(row); span = 6 // ncol
    axes = [fig.add_subplot(gs[r, c * span:(c + 1) * span]) for c in range(ncol)]
    lo_all = min(min(DJ0[a:b].min(), S[300][a:b].min(), S[5000][a:b].min(), BASE[a:b].min()) for _, a, b in row)
    hi_all = max(max(DJ0[a:b].max(), S[300][a:b].max(), S[5000][a:b].max(), BASE[a:b].max()) for _, a, b in row)
    for ax, (lab, a, b) in zip(axes, row):
        n = np.arange(a, b)
        ax.plot(n + 1, DJ0[a:b], "o-", color="black", ms=3, lw=0.8, label="cible ΔJ0")
        ax.plot(n + 1, BASE[a:b], "s--", color=GREY, ms=2.5, lw=0.7, label="fond Δli + R")
        ax.plot(n + 1, S[300][a:b], "^-", color=PAL[0], ms=3, lw=0.8, label="partielle N = 300")
        ax.plot(n + 1, S[5000][a:b], "v-", color=PAL[1], ms=3, lw=0.8, label="référence 5000")
        ax.set_ylim(lo_all - 0.05 * (hi_all - lo_all), hi_all + 0.05 * (hi_all - lo_all))
        ax.set_title(lab, fontsize=9); ax.set_xlabel("rang n de l'écart")
        if r == 1:
            ax.axvline(big_idx[row.index((lab, a, b))] + 1, color=PAL[3], lw=0.8, alpha=0.6)
    axes[0].set_ylabel("ΔJ0 par écart"); axes[0].legend(fontsize=7)
fig.suptitle("E265 — Zooms de synchronisation, canal J (même échelle y par ligne ; ligne 2 : trait jaune = grand écart)", fontsize=10)
fig.tight_layout()
savefig(fig, "E265_F_zooms_synchronisation")

dump_json({"convergence": conv_rows, "resolution": res,
           "N300_1000_ecarts": {"fraction_contrib_positives": float(pos_frac), "changements_signe_entre_zeros_consecutifs": float(sign_changes_along_height),
                                "fraction_compensation_interne": float(internal_comp.mean()), "fraction_dominee_par_une_Tour": float(dominant.mean()),
                                "annulation_mediane": float(np.median(canc)), "zero1_dominant_fraction": float(np.mean(imax == 0)),
                                "zeros_1_3_dominant_fraction": float(np.mean(imax < 3)), "pente_loglog_absC_en_T": float(slopeT)},
           "convention": {"differences_identiques_max": float(max(np.abs(dj_m - dj_g).max(), np.abs(dj_m - dj_d).max())),
                          "points": {c: {"mediane": float(np.median(v)), "max": float(v.max())} for c, v in err_conv.items()}},
           "grands_ecarts_idx": [int(i) + 1 for i in big_idx], "haute_abscisse_idx": [int(i) + 1 for i in high_idx],
           "duree_s": time.time() - T0}, os.path.join(OUT, "e265_summary.json"))
with open(os.path.join(OUT, "e265_log.md"), "w") as f: f.write("\n".join(LOGL) + "\n")
log(f"[E265] terminé en {time.time()-T0:.1f} s")
