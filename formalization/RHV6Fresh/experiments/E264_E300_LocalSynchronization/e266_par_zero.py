#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""E266 — UN ZÉRO SUR TOUS LES ÉCARTS : suites C_{j,1..N}, signature oscillatoire (période 2π/T_j en log p),
alternances de signe, pente log-log de |C| en p_n (comparée à −1/2 après normalisation par g_n/log p_n), relation aux
largeurs, petits/grands écarts, matrice de corrélation des 300 lignes sur 1000 écarts (groupes)."""
import sys, os, csv, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e264_e267_common import *

T0 = time.time()
OUT = os.path.join(HERE, "E266_par_zero")
d = np.load(os.path.join(DATA, "e264_matrix.npz"))
CJ, CNT = d["CJ"], d["CNT"]
LOGL = []
def log(s): print(s); LOGL.append(s)
DETAIL = [1, 2, 3, 5, 10, 50, 100, 200, 300]
NW = 1000
M = CJ[:, :NW]; pa, g, la = PA[:NW], G[:NW], LA[:NW]
norm = g / (np.sqrt(pa) * np.log(pa))          # enveloppe locale (régime T g/p << 1), facteur 2 omis

rows = []
for j in range(300):
    T = TS[j]; c = M[j]
    s = np.sign(c); alt = int(np.sum(s[1:] != s[:-1]))
    # changements de signe attendus : (T/π)·log(p_1000/p_1) demi-périodes, tant que les écarts résolvent la phase
    expected_alt = T / math.pi * (la[-1] - la[0])
    # période locale en log p : espacement moyen des changements de signe sur les 100 premiers écarts (p ≤ 547) × 2
    idx = np.nonzero(s[1:100] != s[:99])[0]
    per_meas = 2 * np.mean(np.diff(la[idx])) if len(idx) > 2 else float("nan")
    # période robuste : seulement sur les plages où tous les écarts sont plus fins que le quart de période (pas d'aliasing)
    fine = (LB[:NW] - la) < math.pi / (2 * T)
    idx2 = np.nonzero((s[1:] != s[:-1]) & fine[1:] & fine[:-1])[0]
    dd = np.diff(la[idx2]); dd = dd[dd < 1.5 * math.pi / T]      # on ne garde que les paires consécutives résolues
    per_fine = 2 * np.mean(dd) if len(dd) > 3 else float("nan")
    # pentes log-log
    ok = np.abs(c) > 1e-12
    slope_raw = np.polyfit(np.log(pa[ok]), np.log(np.abs(c[ok])), 1)[0]
    slope_norm = np.polyfit(np.log(pa[ok]), np.log(np.abs(c[ok]) / (g[ok] / np.log(pa[ok]))), 1)[0]
    # régime : fraction d'écarts avec T g/p < 1 (écart « non résolu » par la Tour)
    unres = np.mean(T * g / pa < 1)
    # relation aux largeurs : corrélation de |C|/norm... avec g (après avoir ôté l'enveloppe en p)
    corr_g = np.corrcoef(np.abs(c) * np.sqrt(pa) * np.log(pa), g)[0, 1]
    small = np.abs(c[g <= 4]).mean(); large = np.abs(c[g >= 10]).mean()
    rows.append({"j": j + 1, "T_j": T, "alternances": alt, "alternances_attendues_T_logratio_sur_pi": expected_alt,
                 "periode_logp_mesuree_100": per_meas, "periode_logp_resolue": per_fine, "periode_2pi_sur_T": 2 * math.pi / T, "pente_loglog_abs_C": slope_raw,
                 "pente_loglog_normalisee_g_sur_logp": slope_norm, "fraction_Tg_sur_p_inf_1": unres, "corr_absC_x_sqrtp_logp_vs_g": corr_g,
                 "moy_absC_petits_ecarts_g_le_4": small, "moy_absC_grands_ecarts_g_ge_10": large, "contacts_total_1000": int(CNT[j, :NW].sum()),
                 "moy_absC": np.abs(c).mean(), "max_absC": np.abs(c).max()})
with open(os.path.join(OUT, "e266_per_zero_stats.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader()
    for r in rows: w.writerow({k: (f"{v:.6g}" if isinstance(v, float) else v) for k, v in r.items()})
R = {k: np.array([r[k] for r in rows]) for k in rows[0]}
log("[E266] statistiques par zéro (1000 écarts, p ≤ 7927) :")
log("| j | T_j | alternances | attendues T·Δlog p/π | période mesurée (log p, p≤547) | période résolue (écarts < π/2T) | 2π/T | pente |C| | pente normalisée | frac. T g/p < 1 |")
log("|---|---|---|---|---|---|---|---|---|---|")
for j in DETAIL:
    r = rows[j - 1]
    log(f"| {j} | {r['T_j']:.3f} | {r['alternances']} | {r['alternances_attendues_T_logratio_sur_pi']:.0f} | {r['periode_logp_mesuree_100']:.4f} | {r['periode_logp_resolue']:.4f} | {r['periode_2pi_sur_T']:.4f} | {r['pente_loglog_abs_C']:.3f} | {r['pente_loglog_normalisee_g_sur_logp']:.3f} | {r['fraction_Tg_sur_p_inf_1']:.2f} |")
sel = R["fraction_Tg_sur_p_inf_1"] > 0.9
log(f"[E266] pente normalisée : médiane sur les 300 zéros {np.median(R['pente_loglog_normalisee_g_sur_logp']):.3f} ; sur les zéros dont > 90 % des écarts ont T g/p < 1 ({sel.sum()} zéros) : {np.median(R['pente_loglog_normalisee_g_sur_logp'][sel]):.3f} (valeur de référence −1/2 pour β = 1/2)")
log(f"[E266] alternances : zéro 1 {rows[0]['alternances']} (attendu {rows[0]['alternances_attendues_T_logratio_sur_pi']:.0f}) ; rapport mesuré/attendu médian sur 300 : {np.median(R['alternances']/R['alternances_attendues_T_logratio_sur_pi']):.3f} (< 1 dès que les écarts ne résolvent plus la demi-période π/T)")
log(f"[E266] période locale en log p (p ≤ 547, brute) : rapport mesuré/(2π/T) médian sur les 50 premiers zéros {np.nanmedian((R['periode_logp_mesuree_100']/R['periode_2pi_sur_T'])[:50]):.3f} (biaisé vers le haut par les écarts plus larges que la demi-période) ; période RÉSOLUE (écarts < π/2T, paires consécutives) : rapport médian {np.nanmedian(R['periode_logp_resolue']/R['periode_2pi_sur_T']):.3f} sur {np.isfinite(R['periode_logp_resolue']).sum()} zéros")
log(f"[E266] corrélation |C|·√p·log p contre g : médiane {np.median(R['corr_absC_x_sqrtp_logp_vs_g']):.3f} (zéro 1 : {rows[0]['corr_absC_x_sqrtp_logp_vs_g']:.3f}, zéro 300 : {rows[299]['corr_absC_x_sqrtp_logp_vs_g']:.3f})")
log(f"[E266] |C| moyen petits écarts (g ≤ 4) / grands (g ≥ 10) : zéro 1 {rows[0]['moy_absC_petits_ecarts_g_le_4']:.4f} / {rows[0]['moy_absC_grands_ecarts_g_ge_10']:.4f} ; zéro 300 {rows[299]['moy_absC_petits_ecarts_g_le_4']:.4f} / {rows[299]['moy_absC_grands_ecarts_g_ge_10']:.4f}")

# ---------------------------------------------------------------- corrélations entre lignes
CORR = np.corrcoef(M)
off = CORR[np.triu_indices(300, 1)]
log(f"[E266] corrélation des lignes (300 zéros × 1000 écarts) : médiane {np.median(off):.4f}, |corr| médian {np.median(np.abs(off)):.4f}, max {off.max():.3f}, min {off.min():.3f} ; paires |corr| > 0,5 : {(np.abs(off)>0.5).sum()} / {len(off)} ; > 0,3 : {(np.abs(off)>0.3).sum()}")
# la corrélation en fonction de l'écart de hauteur
jj, kk = np.triu_indices(300, 1); dT = TS[kk] - TS[jj]
for lo, hi in [(0, 1), (1, 3), (3, 10), (10, 100), (100, 2000)]:
    m = (dT >= lo) & (dT < hi)
    if m.any():
        log(f"[E266] |corr| médian pour ΔT ∈ [{lo},{hi}[ : {np.median(np.abs(off[m])):.4f} (n = {m.sum()})")
# groupes : valeurs propres de la matrice de corrélation
ev = np.linalg.eigvalsh(CORR)[::-1]
log(f"[E266] valeurs propres de la corrélation : {ev[:5].round(2).tolist()} … part des 5 premières {ev[:5].sum()/300:.3f} (300 lignes indépendantes donneraient ≈ 1 chacune)")
np.savez_compressed(os.path.join(OUT, "e266_row_correlation.npz"), CORR=CORR, TS=TS[:300])

# ---------------------------------------------------------------- figure : suites C_{j,n} pour des zéros choisis (3–4 par panneau)
fig, axs = plt.subplots(3, 1, figsize=(12, 9), sharex=True)
groups = [[1, 2, 3], [5, 10, 50], [100, 200, 300]]
for ax, grp in zip(axs, groups):
    for c, j in zip(PAL, grp):
        ax.plot(pa[:120], M[j - 1, :120], "-", color=c, lw=0.9, label=f"zéro {j} (T = {TS[j-1]:.2f})")
    ax.plot(pa[:120], 2 * norm[:120], color=GREY, ls=":", lw=0.8, label="enveloppe 2 g p^(−1/2)/log p")
    ax.plot(pa[:120], -2 * norm[:120], color=GREY, ls=":", lw=0.8)
    ax.axhline(0, color="black", lw=0.5); ax.legend(fontsize=7, ncol=4, loc="upper right"); ax.set_ylabel("C_{j,n}")
axs[-1].set_xlabel("p_n (120 premiers écarts, p ≤ 661)")
fig.suptitle("E266 — Contribution locale d'un zéro sur les écarts successifs, canal J (échelle linéaire, aucune transformation)", fontsize=10)
savefig(fig, "E266_suites_par_zero")

# figure : pentes et alternances
fig, axs = plt.subplots(1, 3, figsize=(13, 3.8))
axs[0].scatter(TS[:300], R["pente_loglog_normalisee_g_sur_logp"], s=8, color=PAL[0], label="pente de |C|/(g/log p) en p")
axs[0].axhline(-0.5, color=PAL[1], lw=0.9, label="−1/2 (β = 1/2)"); axs[0].set_xlabel("T_j"); axs[0].set_ylabel("pente log-log"); axs[0].legend(fontsize=7)
axs[1].scatter(TS[:300], R["alternances"] / R["alternances_attendues_T_logratio_sur_pi"], s=8, color=PAL[2], label="alternances mesurées / T·Δlog p / π")
axs[1].axhline(1, color=GREY, lw=0.8, label="rapport 1"); axs[1].set_xlabel("T_j"); axs[1].set_ylabel("rapport"); axs[1].legend(fontsize=7)
axs[2].hist(off, bins=80, color=PAL[4], alpha=0.85, label="paires de lignes (44 850)")
axs[2].set_xlabel("corrélation entre deux lignes (1000 écarts)"); axs[2].set_ylabel("effectif"); axs[2].legend(fontsize=7)
fig.suptitle("E266 — Pentes, alternances et corrélations entre zéros (1000 écarts)", fontsize=10)
fig.tight_layout()
savefig(fig, "E266_pentes_alternances_correlations")

dump_json({"detail": [rows[j - 1] for j in DETAIL],
           "pente_normalisee_mediane_300": float(np.median(R["pente_loglog_normalisee_g_sur_logp"])),
           "pente_normalisee_mediane_regime_non_resolu": float(np.median(R["pente_loglog_normalisee_g_sur_logp"][sel])), "n_zeros_regime_non_resolu": int(sel.sum()),
           "alternances_rapport_median": float(np.median(R["alternances"] / R["alternances_attendues_T_logratio_sur_pi"])),
           "periode_rapport_median_50": float(np.nanmedian((R["periode_logp_mesuree_100"] / R["periode_2pi_sur_T"])[:50])),
           "periode_resolue_rapport_median": float(np.nanmedian(R["periode_logp_resolue"] / R["periode_2pi_sur_T"])),
           "corr_lignes": {"mediane": float(np.median(off)), "abs_mediane": float(np.median(np.abs(off))), "max": float(off.max()), "min": float(off.min()),
                           "paires_abs_sup_0_5": int((np.abs(off) > 0.5).sum()), "paires_abs_sup_0_3": int((np.abs(off) > 0.3).sum()),
                           "valeurs_propres_5": ev[:5].tolist()},
           "duree_s": time.time() - T0}, os.path.join(OUT, "e266_summary.json"))
with open(os.path.join(OUT, "e266_log.md"), "w") as f: f.write("\n".join(LOGL) + "\n")
log(f"[E266] terminé en {time.time()-T0:.1f} s")
