#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""E264–E267, complément (correction de l'auteur) — CONTRIBUTIONS PARTIELLES dans l'écart.
Formule exacte du canal J (auteur) : C_j(a, b) = −2 ∫_a^b t^{β_j−1} cos(T_j log t)/log t dt
  = −2 Re ∫_a^b x^{ρ_j−1}/log x dx = −2 Re[Ei(ρ_j log b) − Ei(ρ_j log a)]  (vérifiée numériquement, mpmath).
Aucune oscillation harmonique à amplitude fixe n'est utilisée. Fond L(a, b) = li(b) − li(a) ; reconstruction partielle
F_N(a, b) = L(a, b) + Σ_{j≤N} C_j(a, b) (+ correctif trivial R(a, b) quand on la compare à ΔJ0).
Sommation SYMÉTRIQUE : chaque C_j regroupe ρ_j et son conjugué (2 Re), ordre des hauteurs croissantes.
Demi-sauts : J0(x) − J0(p_n) pour p_n < x < p_{n+1} vaut 1/2 (demi-saut en p_n) + Σ 1/k sur les q^k ∈ ]p_n, x] (demi-poids si x = q^k).
Objets : (2) C_j(p_n, x) en 9 positions équiréparties + borne ; (3) densité D_j(x) = −2 x^{β−1} cos(T log x)/log x ;
(4) annulations de la densité x_{j,k} = exp((π/2 + kπ)/T_j) dans l'écart, distinguées des contacts de phase
C_k = exp((arctan 2T + kπ)/T) et des zéros de la contribution ponctuelle −2 Re li(x^ρ) ; (5) |C_j(p_n,x)|/|L(p_n,x)| ;
(8) figures G. 300 zéros × 200 écarts (tous p < 233 + 150 écarts échantillonnés jusqu'à p_5001)."""
import sys, os, csv, time, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e264_e267_common import *
from scipy.optimize import brentq
import matplotlib.ticker

T0 = time.time()
OUT = os.path.join(HERE, "E267_conjoint")
d = np.load(os.path.join(DATA, "e264_matrix.npz")); CJ, DJ0, DLI, RTR, SJ_ALL = d["CJ"], d["DJ0"], d["DLI"], d["RTR"], d["SJ_ALL"]
LOGL = []
def log(s): print(s); LOGL.append(s)
rng = np.random.default_rng(268)
gaps = np.concatenate([np.arange(0, 50), np.sort(rng.choice(np.arange(50, NGAP), 150, replace=False))])
NPOS = 10   # 9 positions intérieures + la borne p_{n+1}
XPOS = np.array([PA[n] + np.arange(1, NPOS + 1) * G[n] / NPOS for n in gaps])   # (200, 10)
LX = np.log(XPOS)

# ---------------------------------------------------------------- (vérification) formule exacte de l'auteur = Ei (≥ 20 cellules)
errs = []
for (j, n) in [(0, 0), (1, 1), (2, 3), (0, 10), (9, 20), (49, 30), (99, 49), (199, 60), (299, 100), (4, 5), (0, 1), (2, 2),
               (19, 7), (29, 15), (0, 199), (149, 120), (1, 180), (249, 40), (0, 2), (99, 199), (0, 150), (59, 90)]:
    gi = gaps[n]; T = TS[j]; r = mp.mpc(0.5, T); a, b = mp.mpf(PA[gi]), mp.mpf(XPOS[n, 4])     # portion [p_n, x_5]
    author = -2 * mp.quad(lambda t: t ** mp.mpf(-0.5) * mp.cos(T * mp.log(t)) / mp.log(t), mp.linspace(a, b, 10))
    eiform = -2 * mp.re(mp.ei(r * mp.log(b)) - mp.ei(r * mp.log(a)))
    errs.append(float(abs(author - eiform)))
log(f"[E267bis] formule exacte de l'auteur −2∫ t^(β−1) cos(T log t)/log t dt = −2 Re[Ei(ρ log b) − Ei(ρ log a)] : {len(errs)} cellules (portions), écart max {max(errs):.2e}")

# ---------------------------------------------------------------- (2) (3) (5) contributions partielles, densité, rapport au fond
t0 = time.time()
CP = np.zeros((300, len(gaps), NPOS)); DEN = np.zeros_like(CP)
for j in range(300):
    r = RHO[j]
    CP[j] = -2 * np.real(ei(r * LX) - ei(r * np.log(PA[gaps]))[:, None])
    DEN[j] = -2 * np.cos(TS[j] * LX) / (np.sqrt(XPOS) * LX)
LPART = np.array([li_vec(XPOS[i]) - float(mp.li(PA[gaps[i]])) for i in range(len(gaps))])   # (200, 10)
err_end = np.abs(CP[:, :, -1] - CJ[:, gaps]).max()
log(f"[E267bis] cohérence : C_j(p_n, p_{{n+1}}) partielle = C_{{j,n}} de la matrice E264 : écart max {err_end:.2e} ; {time.time()-t0:.1f} s")
RATIO = np.abs(CP) / np.abs(LPART)[None]
log(f"[E267bis] rapport |C_j(p_n,x)|/|L(p_n,x)| : médiane {np.median(RATIO):.4f}, p95 {np.percentile(RATIO,95):.4f}, max {RATIO.max():.3f} (zéro 1 : médiane {np.median(RATIO[0]):.4f}) ; portion la plus courte (x_1) : médiane {np.median(RATIO[:,:,0]):.4f}")
# somme sur les 300 zéros de la contribution partielle vs J0(x) − J0(p_n) − L − R (reste de troncature dans la portion)
SUMP = CP.sum(axis=0)
RP = np.array([[-quad(tail_integrand, PA[gaps[i]], XPOS[i, k])[0] for k in range(NPOS)] for i in range(len(gaps))])
J0P = np.array([J0(XPOS[i], "milieu") - J0(PA[gaps[i]], "milieu") for i in range(len(gaps))])
EP300 = J0P - LPART - RP - SUMP
log(f"[E267bis] portions, N = 300 : |J0(x) − J0(p_n) − L − R − Σ_300 C| médiane {np.median(np.abs(EP300)):.3e} (écarts p < 233 : {np.median(np.abs(EP300[:50])):.3e}) — reste de troncature, aucun transfert entre écarts")

import gzip
with gzip.open(os.path.join(OUT, "e267bis_partial_contributions.csv.gz"), "wt", newline="") as f:
    w = csv.writer(f)
    w.writerow(["j", "T_j", "n", "p_n", "p_n1", "k_pos", "x", "L_p_x", "C_j_p_x", "D_j_x", "abs_C_sur_abs_L", "J0x_moins_J0p_milieu", "somme_300_C_p_x", "R_p_x"])
    for j in range(300):
        for i, n in enumerate(gaps):
            for k in range(NPOS):
                w.writerow([j + 1, f"{TS[j]:.9f}", n + 1, int(PA[n]), int(PB[n]), k + 1, f"{XPOS[i,k]:.6f}", f"{LPART[i,k]:.10g}",
                            f"{CP[j,i,k]:.10e}", f"{DEN[j,i,k]:.10e}", f"{RATIO[j,i,k]:.6f}", f"{J0P[i,k]:.6f}", f"{SUMP[i,k]:.10e}", f"{RP[i,k]:.6e}"])
log(f"[E267bis] CSV contributions partielles : {300*len(gaps)*NPOS} lignes")

# ---------------------------------------------------------------- (4) annulations de la densité, contacts, zéros de la contribution ponctuelle
t0 = time.time()
rows = []; offs_contact = []; offs_point = []; n_sign = 0; n_contact = 0
for j in range(300):
    T = TS[j]; r = RHO[j]; a = math.atan(2 * T)
    for n in gaps:
        la, lb = LA[n], LB[n]
        ks = np.arange(math.floor((T * la - math.pi / 2) / math.pi) + 1, math.ceil((T * lb - math.pi / 2) / math.pi))
        xs = np.exp((math.pi / 2 + ks * math.pi) / T); xs = xs[(xs > PA[n]) & (xs < PB[n])]
        kc = np.arange(math.floor((T * la - a) / math.pi) + 1, math.ceil((T * lb - a) / math.pi))
        cs = np.exp((a + kc * math.pi) / T); cs = cs[(cs > PA[n]) & (cs < PB[n])]
        n_sign += len(xs); n_contact += len(cs)
        # zéros de la contribution ponctuelle b_j(x) = −2 Re Ei(ρ log x) dans l'écart (grille + Brent)
        gx = np.exp(np.linspace(la, lb, 64)); bv = -2 * np.real(ei(r * np.log(gx))); zs = []
        for i in np.nonzero(np.sign(bv[1:]) != np.sign(bv[:-1]))[0]:
            zs.append(brentq(lambda u: -2 * np.real(ei(r * u)), np.log(gx[i]), np.log(gx[i + 1]), xtol=1e-14))
        zs = np.exp(np.array(zs))
        for x in xs:
            k = int(round((T * math.log(x) - math.pi / 2) / math.pi))
            ck = math.exp((a + k * math.pi) / T)                      # contact de MÊME indice k
            offs_contact.append(math.log(x) - math.log(ck))
            dz = (np.log(x) - np.log(zs)) if len(zs) else np.array([np.nan])
            offs_point.append(dz[np.nanargmin(np.abs(dz))] if len(zs) else np.nan)
            rows.append([j + 1, f"{T:.9f}", n + 1, int(PA[n]), int(PB[n]), k, f"{x:.8f}", f"{(x-PA[n])/G[n]:.5f}", f"{ck:.8f}",
                         f"{math.log(x)-math.log(ck):.6e}", (f"{np.exp(np.log(x)-dz[np.nanargmin(np.abs(dz))]):.8f}" if len(zs) else ""),
                         (f"{dz[np.nanargmin(np.abs(dz))]:.6e}" if len(zs) else "")])
offs_contact = np.array(offs_contact); offs_point = np.array(offs_point)
with open(os.path.join(OUT, "e267bis_density_sign_changes.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["j", "T_j", "n", "p_n", "p_n1", "k", "x_jk_annulation_densite", "position_relative", "C_k_contact_meme_indice",
                "log_x_jk_moins_log_C_k", "zero_contribution_ponctuelle_le_plus_proche", "log_x_jk_moins_log_zero_ponctuel"])
    w.writerows(rows)
pred = np.array([math.atan(1 / (2 * TS[int(r[0]) - 1])) / TS[int(r[0]) - 1] for r in rows])
log(f"[E267bis] annulations de la densité dans les 200 écarts : {n_sign} points (contacts de phase : {n_contact}) ; décalage log x_jk − log C_k : min {offs_contact.min():.3e}, max {offs_contact.max():.3e}, jamais nul ; = arctan(1/(2T))/T à {np.abs(offs_contact-pred).max():.1e} près (identité `extremum_contact_offset`)")
log(f"[E267bis] décalage log x_jk − log(zéro le plus proche de −2 Re li(x^ρ)) : médiane {np.nanmedian(np.abs(offs_point)):.3e}, max {np.nanmax(np.abs(offs_point)):.3e} ; fraction < 1e−6 : {np.nanmean(np.abs(offs_point)<1e-6):.3f} (les trois familles de points sont distinctes) — {time.time()-t0:.1f} s")

# ---------------------------------------------------------------- aucun résidu transféré : E d'une fenêtre = Σ E_n (télescopage de la reconstruction)
BASE = DLI + RTR; E300 = DJ0 - BASE - CJ.sum(axis=0)
terr = []
for a0, L in [(0, 16), (16, 19), (35, 16), (0, 50), (100, 30)]:
    direct = (J0(PB[a0 + L - 1]) - J0(PA[a0]))[0] - (float(mp.li(PB[a0 + L - 1]) - mp.li(PA[a0]))) + quad(tail_integrand, PA[a0], PB[a0 + L - 1])[0] \
             - (-2 * np.real(ei(RHO[:300] * LB[a0 + L - 1]) - ei(RHO[:300] * LA[a0]))).sum()
    terr.append(abs(direct - E300[a0:a0 + L].sum()))
log(f"[E267bis] aucun résidu transféré : E^(300)(fenêtre) − Σ_n E_n^(300) sur 5 fenêtres : max {max(terr):.2e}")

# ---------------------------------------------------------------- figures G : 6 écarts × 3 panneaux
sel_gaps = [0, 3, 8, int(np.nonzero(PA == 113)[0][0]), int(np.nonzero(PA == 997)[0][0]), int(np.nonzero(PA == 6997)[0][0])]
sel_z = [1, 2, 3, 10, 100]
for part, grp in [("G1", sel_gaps[:3]), ("G2", sel_gaps[3:])]:
    fig, axs = plt.subplots(3, 3, figsize=(14, 10))
    for c, n in enumerate(grp):
        p, q = PA[n], PB[n]; xg = np.exp(np.linspace(math.log(p), math.log(q), 400)); lg = np.log(xg)
        Lx = li_vec(xg) - float(mp.li(p))
        ax = axs[0, c]; ax.plot(xg, Lx, color=GREY, lw=1.2, label="fond L(p_n, x) = li(x) − li(p_n)")
        ax.set_title(f"écart [{int(p)}, {int(q)}] (g = {int(q-p)})", fontsize=9); ax.legend(fontsize=7); ax.set_ylabel("fond")
        ax = axs[1, c]
        for col, j in zip(PAL, sel_z):
            T = TS[j - 1]; r = RHO[j - 1]; cum = -2 * np.real(ei(r * lg) - ei(r * math.log(p)))
            ax.plot(xg, cum, color=col, lw=0.9, label=f"zéro {j}")
            ks = np.arange(math.floor((T * math.log(p) - math.pi / 2) / math.pi) + 1, math.ceil((T * math.log(q) - math.pi / 2) / math.pi))
            xs = np.exp((math.pi / 2 + ks * math.pi) / T); xs = xs[(xs > p) & (xs < q)]
            if len(xs) <= 40:
                ax.plot(xs, -2 * np.real(ei(r * np.log(xs)) - ei(r * math.log(p))), "|", color=col, ms=9, mew=1.2)
        ax.axhline(0, color="black", lw=0.5); ax.legend(fontsize=7, ncol=3); ax.set_ylabel("C_j(p_n, x) cumulée")
        ax.set_title("traits verticaux : annulations de la densité x_{j,k} = exp((π/2 + kπ)/T_j)", fontsize=8)
        ax = axs[2, c]
        J0x = J0(xg, "milieu") - J0(p, "milieu")
        ax.step(xg, J0x, where="post", color="black", lw=1.1, label="J0(x) − J0(p_n) (demi-sauts)")
        for col, N in zip(PAL[:4], [3, 10, 50, 300]):
            FN = Lx + (-2 * np.real(ei(RHO[:N, None] * lg[None, :]) - ei(RHO[:N, None] * math.log(p)))).sum(axis=0)
            ax.plot(xg, FN, color=col, lw=0.9, label=f"F_N, N = {N}")
        ax.legend(fontsize=7, ncol=2); ax.set_ylabel("reconstruction partielle"); ax.set_xlabel("x")
        for a_ in axs[:, c]: a_.xaxis.set_major_locator(matplotlib.ticker.MaxNLocator(6))
    fig.suptitle(f"E267bis ({part}) — Fond, contributions cumulées depuis p_n et reconstruction partielle F_N(p_n, x) = L + Σ_{{j≤N}} C_j (sans correctif R, échelle linéaire)", fontsize=10)
    fig.tight_layout()
    savefig(fig, f"E267bis_{part}_local_partial_reconstruction")

dump_json({"exact_integral_equals_ei_max": float(max(errs)), "n_cellules_verifiees": len(errs), "coherence_borne_max": float(err_end),
           "ratio_C_sur_L": {"mediane": float(np.median(RATIO)), "p95": float(np.percentile(RATIO, 95)), "max": float(RATIO.max()), "mediane_zero1": float(np.median(RATIO[0]))},
           "portion_E300_mediane": float(np.median(np.abs(EP300))), "portion_E300_mediane_p_lt_233": float(np.median(np.abs(EP300[:50]))),
           "annulations_densite": {"n_points": int(n_sign), "n_contacts": int(n_contact), "offset_log_min": float(offs_contact.min()), "offset_log_max": float(offs_contact.max()),
                                   "offset_vs_arctan_identity_max": float(np.abs(offs_contact - pred).max()),
                                   "offset_vs_zero_ponctuel_mediane": float(np.nanmedian(np.abs(offs_point))), "fraction_coincidence_1e-6": float(np.nanmean(np.abs(offs_point) < 1e-6))},
           "no_residual_transfer_max": float(max(terr)), "gaps_used": [int(g) + 1 for g in gaps], "duree_s": time.time() - T0}, os.path.join(OUT, "e267bis_summary.json"))
with open(os.path.join(OUT, "e267bis_log.md"), "w") as f: f.write("\n".join(LOGL) + "\n")
log(f"[E267bis] terminé en {time.time()-T0:.1f} s")
