#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""E267 — CONJOINT : par écart, vecteur C_n ∈ R^300, somme, sommes partielles, dominantes, annulations, groupes, autocorrélation
entre écarts successifs ; identités locales exactes testées : (i) télescopage, (ii) linéarité (gap_sum_linear), (iii) rapport
somme 5000 / cible, (iv) facteur hyperbolique de la paire miroir (countingGapTerm_mirror_pair). Figure B (contributions locales)."""
import sys, os, csv, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e264_e267_common import *

T0 = time.time()
OUT = os.path.join(HERE, "E267_conjoint")
d = np.load(os.path.join(DATA, "e264_matrix.npz"))
CJ, CPSI, DJ0, DLI, RTR, DRPSI, SJ_ALL, SPSI_ALL = (d[k] for k in ["CJ", "CPSI", "DJ0", "DLI", "RTR", "DRPSI", "SJ_ALL", "SPSI_ALL"])
LOGL = []
def log(s): print(s); LOGL.append(s)
NW = 1000
M = CJ[:, :NW]; BASE = DLI + RTR
tot = M.sum(axis=0); S300 = BASE[:NW] + tot; E300 = DJ0[:NW] - S300; E5000 = DJ0 - BASE - SJ_ALL
absum = np.abs(M).sum(axis=0); imax = np.abs(M).argmax(axis=0); share = np.abs(M).max(axis=0) / absum
canc = np.abs(tot) / absum
cum = np.cumsum(M, axis=0)
# rang auquel la somme partielle atteint 90 % de l'énergie Σ_j C² (ordre des hauteurs)
en = np.cumsum(M ** 2, axis=0); en90 = (en >= 0.9 * en[-1]).argmax(axis=0) + 1
with open(os.path.join(OUT, "e267_per_gap_vectors.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["n", "p_n", "g_n", "somme_300", "somme_abs_300", "annulation", "j_dominant", "part_dominante", "rang_90pct_energie",
                "S_partielle_10", "S_partielle_50", "S_partielle_100", "cible_DJ0", "E_300", "E_5000"])
    for n in range(NW):
        w.writerow([n + 1, int(PA[n]), int(G[n]), f"{tot[n]:.6e}", f"{absum[n]:.6e}", f"{canc[n]:.4f}", imax[n] + 1, f"{share[n]:.4f}", en90[n],
                    f"{cum[9,n]:.6e}", f"{cum[49,n]:.6e}", f"{cum[99,n]:.6e}", f"{DJ0[n]:.6f}", f"{E300[n]:.6e}", f"{E5000[n]:.6e}"])
log(f"[E267] 1000 écarts, N = 300 : annulation |Σ|/Σ|C| médiane {np.median(canc):.3f} (p5 {np.percentile(canc,5):.3f}, p95 {np.percentile(canc,95):.3f}) ; part dominante médiane {np.median(share):.3f}, max {share.max():.3f} ; rang 90 % énergie médian {np.median(en90):.0f}")
# dépendance entre écarts successifs
def acf(x, k):
    x = x - x.mean(); return float(np.dot(x[:-k], x[k:]) / np.dot(x, x))
log(f"[E267] autocorrélation (décalages 1, 2, 5) : somme totale {acf(tot,1):.3f}, {acf(tot,2):.3f}, {acf(tot,5):.3f} ; E^(300) {acf(E300,1):.3f}, {acf(E300,2):.3f}, {acf(E300,5):.3f} ; E^(5000) (1000 écarts) {acf(E5000[:NW],1):.3f}, {acf(E5000[:NW],2):.3f}")
log(f"[E267] corrélation (somme totale, cible − fond ΔJ0 − Δli − R) : {np.corrcoef(tot, DJ0[:NW]-BASE[:NW])[0,1]:.4f} ; (somme 5000, cible − fond) : {np.corrcoef(SJ_ALL[:NW], DJ0[:NW]-BASE[:NW])[0,1]:.4f}")
log(f"[E267] corrélation (E^(300), g_n) : {np.corrcoef(E300, G[:NW])[0,1]:.3f} ; (E^(5000), g_n) : {np.corrcoef(E5000[:NW], G[:NW])[0,1]:.3f} ; (E^(5000), ΔJ0 − 1) : {np.corrcoef(E5000[:NW], DJ0[:NW]-1)[0,1]:.3f}")
# structures répétitives : corrélation des vecteurs C_n de deux écarts successifs
cc = np.array([np.corrcoef(M[:, n], M[:, n + 1])[0, 1] for n in range(NW - 1)])
log(f"[E267] corrélation des vecteurs C_n, C_{{n+1}} (300 composantes) : médiane {np.median(cc):.3f}, p5 {np.percentile(cc,5):.3f}, p95 {np.percentile(cc,95):.3f}")
# groupes de Tours : corrélation des lignes restreinte aux 300 premiers écarts vs 1000 (voir E266) — ici : part de la variance par Tour
var_share = (M ** 2).sum(axis=1) / (M ** 2).sum()
log(f"[E267] part d'énergie Σ_n C² par Tour : zéro 1 {var_share[0]:.4f}, zéros 1–10 {var_share[:10].sum():.3f}, zéros 1–100 {var_share[:100].sum():.3f}, zéros 201–300 {var_share[200:].sum():.3f}")

# ---------------------------------------------------------------- identités locales exactes
res = {}
# (i) télescopage : Σ_{n ∈ fenêtre} C_{j,n} = -2 Re[Ei(rho log p_fin) − Ei(rho log p_debut)] (300 zéros × 20 fenêtres)
rng = np.random.default_rng(267); errs = []
for _ in range(20):
    a = int(rng.integers(0, NGAP - 40)); L = int(rng.integers(2, 40))
    direct = -2 * np.real(ei(RHO[:300] * LB[a + L - 1]) - ei(RHO[:300] * LA[a]))
    errs.append(np.abs(CJ[:, a:a + L].sum(axis=1) - direct).max())
res["telescopage_max"] = float(max(errs)); log(f"[E267] (i) télescopage, 20 fenêtres × 300 zéros : écart max {max(errs):.2e} (seuil 1e−12)")
# (ii) linéarité : Σ_j c_j·gapTerm(rho_j) = ∫ Σ_j c_j e^{rho_j t} dt (gap_sum_linear), c_j réels aléatoires, 5 écarts, mpmath
lin = []
for n in [0, 10, 100, 500, 999]:
    cj = rng.normal(size=5); rs = [mp.mpc(0.5, TS[j]) for j in range(5)]; a, b = mp.log(PA[n]), mp.log(PB[n])
    lhs = sum(cj[j] * (mp.exp(rs[j] * b) - mp.exp(rs[j] * a)) / rs[j] for j in range(5))
    rhs = mp.quad(lambda t: sum(cj[j] * mp.exp(rs[j] * t) for j in range(5)), [a, b])
    lin.append(float(abs(lhs - rhs)))
res["linearite_max"] = float(max(lin)); log(f"[E267] (ii) linéarité (gap_sum_linear, 5 zéros, 5 écarts, mpmath) : écart max {max(lin):.2e}")
# (iii) somme 5000 zéros vs cible − fond − correctif
num = SJ_ALL; den = DJ0 - BASE
ratio = num / den
m1000 = np.abs(den[:NW]) > 0.05
res["ratio_5000_sur_cible"] = {"mediane_1000": float(np.median(ratio[:NW][m1000])), "p5": float(np.percentile(ratio[:NW][m1000], 5)),
                               "p95": float(np.percentile(ratio[:NW][m1000], 95)), "mediane_50": float(np.median(ratio[:50])),
                               "corr_1000": float(np.corrcoef(num[:NW], den[:NW])[0, 1]), "pente_regression_1000": float(np.polyfit(den[:NW], num[:NW], 1)[0])}
log(f"[E267] (iii) somme 5000 zéros / (ΔJ0 − Δli − R) : médiane {res['ratio_5000_sur_cible']['mediane_50']:.4f} (50 écarts), {res['ratio_5000_sur_cible']['mediane_1000']:.4f} (1000 écarts, |cible−fond| > 0,05 ; p5 {res['ratio_5000_sur_cible']['p5']:.3f}, p95 {res['ratio_5000_sur_cible']['p95']:.3f}) ; pente de régression {res['ratio_5000_sur_cible']['pente_regression_1000']:.4f}")
# (iv) facteur hyperbolique : C_{rho-} + C_{rho+} − 2 C_{rho0} = −2 Re ∫ 2(cosh(d t) − 1) e^{rho0 t}/t dt, t = log x, T = T_1, 10 écarts
hyp = {}
for dd in [0.05, 0.25]:
    T = TS[0]; r0 = mp.mpc(0.5, T); rm = mp.mpc(0.5 - dd, T); rp = mp.mpc(0.5 + dd, T); e = []
    for n in range(10):
        a, b = mp.log(PA[n]), mp.log(PB[n])
        lhs = -2 * mp.re(mp.ei(rm * b) - mp.ei(rm * a) + mp.ei(rp * b) - mp.ei(rp * a) - 2 * (mp.ei(r0 * b) - mp.ei(r0 * a)))
        rhs = -2 * mp.re(mp.quad(lambda t: 2 * (mp.cosh(dd * t) - 1) * mp.exp(r0 * t) / t, [a, b]))
        e.append(float(abs(lhs - rhs)))
        if n == 0: samp = (float(lhs), float(rhs))
    hyp[str(dd)] = {"ecart_max": max(e), "exemple_ecart_1": samp}
    log(f"[E267] (iv) facteur hyperbolique d = {dd}, T = T_1, 10 écarts : écart max {max(e):.2e} ; écart 1 : paire − 2·double = {samp[0]:.6e}, intégrale = {samp[1]:.6e}")
res["facteur_hyperbolique"] = hyp
# même vérification sur le canal psi (fermée) : (q^rho − p^rho)/rho pour rho±, rho0
e = []
for dd in [0.05, 0.25]:
    for n in range(10):
        a, b = mp.log(PA[n]), mp.log(PB[n]); r0 = mp.mpc(0.5, TS[0]); rm, rp = mp.mpc(0.5 - dd, TS[0]), mp.mpc(0.5 + dd, TS[0])
        gt = lambda r: (mp.exp(r * b) - mp.exp(r * a)) / r
        lhs = gt(rm) + gt(rp) - 2 * gt(r0); rhs = mp.quad(lambda t: 2 * (mp.cosh(dd * t) - 1) * mp.exp(r0 * t), [a, b])
        e.append(float(abs(lhs - rhs)))
res["facteur_hyperbolique_psi_max"] = max(e); log(f"[E267] (iv bis) même identité pour gapTerm (canal ψ, sans 1/t) : écart max {max(e):.2e}")

# ---------------------------------------------------------------- Figure B : contributions locales par fenêtres de 10 écarts
big = [i for i in np.argsort(-G) if PA[i] >= 1000][0]
wins = [("p 2–53", 0), ("p 53–149", 16), ("p 149–233", 35), (f"grand écart g = {int(G[big])} à p = {int(PA[big])}", big - 4), ("haute abscisse p ≈ 7000", int(np.searchsorted(PA, 7000)) - 4)]
sel = [1, 2, 3, 10, 100]
fig, axs = plt.subplots(5, 1, figsize=(13, 16))
for ax, (lab, a) in zip(axs, wins):
    idx = np.arange(a, a + 10); x = np.arange(10); wdt = 0.13
    for k, (c, j) in enumerate(zip(PAL, sel)):
        ax.bar(x + (k - 2) * wdt, CJ[j - 1, idx], width=wdt, color=c, label=f"zéro {j}")
    ax.plot(x, DJ0[idx] - BASE[idx], "k_", ms=18, mew=1.6, label="cible − fond : ΔJ0 − Δli − R")
    ax.plot(x, CJ[:, idx].sum(axis=0), "D", color="black", ms=4, mfc="none", label="somme partielle N = 300")
    ax.plot(x, DJ0[idx] - BASE[idx] - CJ[:, idx].sum(axis=0), "x", color="#555555", ms=6, label="résidu E^(300) (reste de troncature)")
    ax.set_xticks(x); ax.set_xticklabels([f"[{int(PA[i])}, {int(PB[i])}]" for i in idx], fontsize=7)
    ax.axhline(0, color="black", lw=0.5); ax.set_title(lab + f" — Δli médian {np.median(DLI[idx]):.3f}, ΔJ0 médian {np.median(DJ0[idx]):.3f}", fontsize=9)
    ax.set_ylabel("contribution")
h, l = axs[0].get_legend_handles_labels(); fig.legend(h, l, fontsize=8, ncol=8, loc="lower center", bbox_to_anchor=(0.5, -0.005))
fig.suptitle("E267 — Contributions locales par écart (barres : Tours choisies ; traits : cible − fond ; losanges : somme 300 ; croix : résidu)", fontsize=10)
fig.tight_layout(rect=(0, 0.015, 1, 1))
savefig(fig, "E267_B_contributions_locales")

dump_json({"annulation": {"mediane": float(np.median(canc)), "p5": float(np.percentile(canc, 5)), "p95": float(np.percentile(canc, 95))},
           "part_dominante": {"mediane": float(np.median(share)), "max": float(share.max()), "fraction_sup_0_5": float(np.mean(share > 0.5))},
           "rang_90pct_energie_median": float(np.median(en90)),
           "autocorr": {"somme_1": acf(tot, 1), "somme_2": acf(tot, 2), "E300_1": acf(E300, 1), "E5000_1": acf(E5000[:NW], 1)},
           "corr_vecteurs_successifs_mediane": float(np.median(cc)), "part_energie_zero1": float(var_share[0]), "part_energie_1_10": float(var_share[:10].sum()),
           "identites": res, "duree_s": time.time() - T0}, os.path.join(OUT, "e267_summary.json"))
with open(os.path.join(OUT, "e267_log.md"), "w") as f: f.write("\n".join(LOGL) + "\n")
log(f"[E267] terminé en {time.time()-T0:.1f} s")
