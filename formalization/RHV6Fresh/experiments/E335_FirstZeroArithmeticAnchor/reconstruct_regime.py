"""E335 - extension (producteur) : trois premieres arrivees, arrivee suivante, transitions, matrice locale-globale.

Execute APRES reconstruct_anchor (memes donnees en memoire), sous le meme controle de non-circularite.
Aucune hauteur de reference n'est lue ; seuls les parametres reconstruits depuis les premiers servent.
"""
import json
import os

import numpy as np

import reconstruct_anchor as RA
from common_e335 import GaussWindow, b_mode, d_mode_quad

check, log, save_csv = RA.check, RA.log, RA.save_csv
PRIMES, D_ALL, GAP = RA.PRIMES, RA.D_ALL, RA.GAP
modes = RA.SUMMARY["modes_1_4"]
comps = RA.fref["comps"]
RHO = np.array([(0.5 + c[1]) + 1j * c[0] for c in comps])           # toutes les composantes reconstruites (< 60)
OUT = {}

# ---------------------------------------------------------------------------
# 1. Contributions locales d_{j,n} et complement R_{n,N} sur les 30 premiers ecarts (parametres reconstruits)
# ---------------------------------------------------------------------------
log("regime : 30 premiers ecarts, contributions reconstruites")
NG = 30
pa, pb = PRIMES[:NG].astype(float), PRIMES[1:NG + 1].astype(float)
Dn = D_ALL[:NG]
dj = np.array([b_mode(r, pb) - b_mode(r, pa) for r in RHO])          # (K, NG)
rows = []
for n in range(NG):
    Rk = [Dn[n] - dj[:k, n].sum() for k in (1, 2, 3, 4, len(RHO))]
    rows.append((n + 1, int(pa[n]), int(pb[n]), int(pb[n] - pa[n]), Dn[n], dj[0, n], dj[1, n], dj[2, n], dj[3, n])
                + tuple(Rk))
save_csv("R_gaps30_reconstructed.csv", ["n", "p_n", "p_n+1", "ecart", "D_n", "d_1n", "d_2n", "d_3n", "d_4n",
                                        "R_n1", "R_n2", "R_n3", "R_n4", f"R_n{len(RHO)}"], rows)
rms = {k: float(np.sqrt(np.mean((Dn - dj[:k].sum(axis=0)) ** 2))) for k in (0, 1, 2, 3, 4, len(RHO))}
OUT["rms_R_by_K_30gaps"] = rms
log("RMS R (30 ecarts) par K : " + ", ".join(f"K={k}:{v:.4f}" for k, v in rms.items()))

# transitions entre ecarts consecutifs (types par taille d'ecart)
T_rows = []
for n in range(NG - 1):
    lab = f"{int(GAP[n])}->{int(GAP[n + 1])}"
    dD = Dn[n + 1] - Dn[n]
    dd = dj[:3, n + 1] - dj[:3, n]
    dR = (Dn[n + 1] - dj[:3, n + 1].sum()) - (Dn[n] - dj[:3, n].sum())
    T_rows.append((n + 1, lab, dD, dd[0], dd[1], dd[2], dR, int(np.sign(dD)), int(np.sign(dd[0])), int(np.sign(dR))))
save_csv("transitions_gaps30_reconstructed.csv", ["n", "transition_ecarts", "Delta_D", "Delta_d1", "Delta_d2",
                                                  "Delta_d3", "Delta_R3", "signe_D", "signe_d1", "signe_R3"], T_rows)
agree = np.mean([r[7] == r[8] for r in T_rows])
OUT["sign_agreement_DeltaD_Deltad1_30gaps"] = float(agree)

# ---------------------------------------------------------------------------
# 2. Matrice locale-globale : sensibilite radiale par ecart contre complement
#    d d_{j,n}/d beta = -2 [Re x^{rho}/rho]_{p_n}^{p_{n+1}}  (identite : derivee sous l'integrale)
# ---------------------------------------------------------------------------
def sens(rho, a, b):
    return -2.0 * np.real(b ** rho / rho - a ** rho / rho)


S = np.array([sens(r, pa, pb) for r in RHO[:4]])
RK = Dn - dj.sum(axis=0)
frac = float(np.mean(np.abs(S[0]) < np.abs(RK)))
M_rows = [(n + 1, Dn[n], S[0, n], S[1, n], S[2, n], S[3, n], RK[n], abs(RK[n] / S[0, n])) for n in range(NG)]
save_csv("matrix_local_global_30gaps.csv", ["n", "D_n", "dd1_dbeta", "dd2_dbeta", "dd3_dbeta", "dd4_dbeta",
                                            f"R_n{len(RHO)}", "|R|/|dd1_dbeta| (beta non resolu localement)"], M_rows)
check("X7", frac >= 0.5, f"30 premiers ecarts : |d d_1n/d beta| < |R_n,K={len(RHO)}| sur {frac:.0%} des ecarts "
      f"(mediane |R|/|sensibilite| = {np.median(np.abs(RK / S[0])):.2f})")
OUT["matrix_frac_sensitivity_below_residual"] = frac
OUT["matrix_median_R_over_sens"] = float(np.median(np.abs(RK / S[0])))

# ---------------------------------------------------------------------------
# 3. Transitions grammaticales sur tout l'horizon : estimateur brut restreint a chaque classe
#    (g_{n-1} mod 6, g_n mod 6) ; mesure discrete des seules D_n de la classe.
# ---------------------------------------------------------------------------
log("regime : estimateur brut par classe de transition grammaticale")
g6 = (GAP % 6).astype(int)
prev = np.concatenate(([-1], g6[:-1]))
U = RA.U_MID
cl_rows = []
for a_ in (0, 2, 4):
    for b_ in (0, 2, 4):
        mask = (prev == a_) & (g6 == b_)
        if mask.sum() < 1000:
            continue

        def tr(c, mask=mask):
            Wk = GaussWindow(c, RA.sw, 5.0)
            sel = mask & (U >= Wk.a) & (U <= Wk.b)
            return RA.taylor_transform(U[sel], (D_ALL[sel] * Wk(U[sel])).astype(complex), RA.taus_w)

        bv, se, aa, _ = RA.multiwindow_slope(RA.cent_d, tr, RA.raw_basis, 0.0)
        cl_rows.append((f"{a_}->{b_}", int(mask.sum()), bv[0], se[0], bv[1], bv[2], bv[3],
                        float(np.abs(aa[0]).mean())))
        log(f"classe {a_}->{b_} ({mask.sum()} ecarts) : beta1={bv[0]:.6f} (se {se[0]:.1e}), |a1|={np.abs(aa[0]).mean():.4f}")
save_csv("transitions_classes_beta.csv", ["classe_g(n-1)->g(n)_mod6", "n_ecarts", "beta1_brut", "se_beta1",
                                          "beta2_brut", "beta3_brut", "beta4_brut", "abs_coef1_moyen"], cl_rows)
bglob = RA.SUMMARY["A"]["beta1_iib_Dn"]
check("X6", all(abs(r[2] - bglob) < 0.05 for r in cl_rows),
      "beta1 brut par classe de transition : " + ", ".join(f"{r[0]}:{r[2]:.4f}" for r in cl_rows)
      + f" (global D_n : {bglob:.6f})")
OUT["classes"] = [list(r) for r in cl_rows]

with open(os.path.join(RA.RES, "regime_summary.json"), "w") as f:
    json.dump(OUT, f, indent=1, default=float)
with open(os.path.join(RA.RES, "checks_reconstruction.json"), "w") as f:
    json.dump(RA.CHECKS, f, indent=1)
np.savez(os.path.join(RA.RES, "recovered_modes.npz"), rho=RHO, Dn30=Dn, dj30=dj)
log("extension producteur terminee")
