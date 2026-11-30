#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""E264 — MATRICE des contributions locales : 300 zéros × 5000 écarts premiers, canal J (Ei) et canal psi lissé.
Produit data/e264_matrix.npz (matrices, cibles, référence 5000 zéros), E264_matrice/e264_cells.csv.gz (une ligne par
cellule j <= 300, n <= 1000), métadonnées JSON, contrôles de précision (scipy vs mpmath 30 déc., quadrature)."""
import sys, os, csv, gzip, time, math, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e264_e267_common import *

T0 = time.time()
OUT = os.path.join(HERE, "E264_matrice")
LOGL = []
def log(s): print(s); LOGL.append(s)
rng = np.random.default_rng(264)

# ---------------------------------------------------------------- cibles arithmétiques et fond
t = time.time()
DJ0 = delta_J0()
DLI = li_vec(PB) - li_vec(PA)
RTR = R_trivial()
log(f"[E264] cibles J : Delta J0 (milieu), Delta li (mpmath), R_n (quad scipy) — {time.time()-t:.1f} s")
# contrôle R_n contre mpmath sur 30 écarts
idx = rng.choice(NGAP, 30, replace=False)
errR = max(abs(RTR[i] + float(mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [PA[i], PB[i]]))) for i in idx)
log(f"[E264] R_n scipy vs mpmath (30 écarts) : écart max {errR:.2e}")

t = time.time()
RPSI = R_psi_points(P)
DRPSI = RPSI[1:] - RPSI[:-1]
log(f"[E264] cible psi : Delta Rpsi (convention Lean, terme 1,985/x inclus) — {time.time()-t:.1f} s")

# ---------------------------------------------------------------- matrices 300 × 5000
t = time.time()
CJ = CJ_block(RHO[:NZ_MAT])            # (300, 5000)
CPSI = CPSI_block(RHO[:NZ_MAT])
log(f"[E264] matrices 300×{NGAP} (J et psi) — {time.time()-t:.1f} s")
t = time.time()
SJ_ALL = CJ_sum_all(5000)
SPSI_ALL = CPSI_sum_all(5000)
log(f"[E264] référence 5000 zéros (sommes par écart, J et psi) — {time.time()-t:.1f} s")

# ---------------------------------------------------------------- précision : scipy vs mpmath 30 décimales (240 cellules)
t = time.time()
js = np.concatenate([np.arange(0, 10), rng.integers(10, 300, 210)])
ns = np.concatenate([np.arange(0, 10), rng.integers(10, NGAP, 210)])
cells = list(zip(js, ns))
errJ, errPSI = [], []
for j, n in cells:
    r = mp.mpc(0.5, TS[j])
    exact = -2 * mp.re(mp.ei(r * mp.log(PB[n])) - mp.ei(r * mp.log(PA[n])))
    errJ.append(abs(float(exact) - CJ[j, n]))
    gap = (mp.exp(r * mp.log(PB[n])) - mp.exp(r * mp.log(PA[n]))) / r
    exactp = 2 * mp.re(-gap / (r + 1))
    errPSI.append(abs(float(exactp) - CPSI[j, n]))
errJ, errPSI = np.array(errJ), np.array(errPSI)
log(f"[E264] précision J ({len(cells)} cellules réparties, mpmath 30 déc.) : max {errJ.max():.2e}, médiane {np.median(errJ):.2e}")
log(f"[E264] précision psi ({len(cells)} cellules) : max {errPSI.max():.2e}, médiane {np.median(errPSI):.2e} — {time.time()-t:.1f} s")

# ---------------------------------------------------------------- équivalence intégrale : Ei-différence = -2 Re int x^{rho-1}/log x (20 cellules)
t = time.time()
eq_err = []
for j, n in cells[:20]:
    r = mp.mpc(0.5, TS[j]); a, b = mp.mpf(PA[n]), mp.mpf(PB[n])
    integ = -2 * mp.re(mp.quad(lambda x: mp.power(x, r - 1) / mp.log(x), mp.linspace(a, b, 8)))
    eq_err.append(abs(float(integ) - CJ[j, n]))
    # forme t = log x : int e^{rho t}/t dt
    integ2 = -2 * mp.re(mp.quad(lambda u: mp.exp(r * u) / u, mp.linspace(mp.log(a), mp.log(b), 8)))
    eq_err.append(abs(float(integ2) - CJ[j, n]))
eq_err = np.array(eq_err)
log(f"[E264] équivalence Ei ↔ intégrale (20 cellules, deux formes) : max {eq_err.max():.2e} — {time.time()-t:.1f} s")
# convergence de la quadrature : 4 contre 16 sous-intervalles sur 5 cellules
conv = []
for j, n in cells[:5]:
    r = mp.mpc(0.5, TS[j]); a, b = mp.mpf(PA[n]), mp.mpf(PB[n])
    v4 = mp.quad(lambda x: mp.power(x, r - 1) / mp.log(x), mp.linspace(a, b, 4))
    v16 = mp.quad(lambda x: mp.power(x, r - 1) / mp.log(x), mp.linspace(a, b, 16))
    conv.append(float(abs(v4 - v16)))
log(f"[E264] convergence quadrature (4 vs 16 sous-intervalles, mpmath 30 déc.) : max {max(conv):.2e}" + (" (différence nulle à la précision de travail, ≤ 1e−25)" if max(conv) == 0 else ""))

# ---------------------------------------------------------------- contacts de phase dans chaque écart (300 × 5000)
t = time.time()
CNT = np.zeros((NZ_MAT, NGAP), int); KMIN = np.zeros((NZ_MAT, NGAP), int)
for j in range(NZ_MAT):
    CNT[j], KMIN[j], _ = contacts_in_gap(TS[j], LA, LB)
log(f"[E264] contacts ON dans les écarts : total {CNT.sum()} ; cellules avec ≥1 contact {np.mean(CNT>0):.3f} — {time.time()-t:.1f} s")

# ---------------------------------------------------------------- sauvegarde npz
np.savez_compressed(os.path.join(DATA, "e264_matrix.npz"), TS=TS[:NZ_MAT], PA=PA, PB=PB, G=G, DJ0=DJ0, DLI=DLI, RTR=RTR,
                    DRPSI=DRPSI, CJ=CJ, CPSI=CPSI, SJ_ALL=SJ_ALL, SPSI_ALL=SPSI_ALL, CNT=CNT, KMIN=KMIN)

# ---------------------------------------------------------------- CSV par cellule (j <= 300, n <= 1000)
t = time.time()
NCSV = 1000
with gzip.open(os.path.join(OUT, "e264_cells.csv.gz"), "wt", newline="") as f:
    w = csv.writer(f)
    w.writerow(["j", "T_j", "beta", "n", "p_n", "p_n1", "g_n", "Delta_li_n", "C_J_signee", "abs_C_J", "C_psi_signee",
                "phase_Tlogp_mod2pi", "phase_Tlogq_mod2pi", "n_contacts", "contacts_pos_relative", "enveloppe_J",
                "C_J_sur_enveloppe"])
    for j in range(NZ_MAT):
        T = TS[j]; a = math.atan(2 * T)
        ph0 = np.mod(T * LA[:NCSV], 2 * np.pi); ph1 = np.mod(T * LB[:NCSV], 2 * np.pi)
        env = envelope_J(T, PA[:NCSV], G[:NCSV])
        for n in range(NCSV):
            c = CNT[j, n]
            if c:
                ks = np.arange(KMIN[j, n], KMIN[j, n] + c)
                pos = (np.exp((a + ks * np.pi) / T) - PA[n]) / G[n]
                poss = ";".join(f"{v:.4f}" for v in pos[:6]) + (";…" if c > 6 else "")
            else:
                poss = ""
            w.writerow([j + 1, f"{T:.9f}", 0.5, n + 1, int(PA[n]), int(PB[n]), int(G[n]), f"{DLI[n]:.12g}",
                        f"{CJ[j, n]:.12e}", f"{abs(CJ[j, n]):.12e}", f"{CPSI[j, n]:.12e}", f"{ph0[n]:.6f}", f"{ph1[n]:.6f}",
                        c, poss, f"{env[n]:.6e}", f"{CJ[j, n]/env[n]:.6f}"])
log(f"[E264] CSV 300×{NCSV} cellules écrit — {time.time()-t:.1f} s")

# ---------------------------------------------------------------- tables résumées
with open(os.path.join(OUT, "e264_targets_per_gap.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["n", "p_n", "p_n1", "g_n", "Delta_J0_milieu", "Delta_li", "R_trivial", "S_J_300", "S_J_5000", "E_J_300", "E_J_5000",
                "Delta_Rpsi_Lean", "S_psi_300", "S_psi_5000", "E_psi_300", "E_psi_5000"])
    SJ300 = CJ.sum(axis=0); SP300 = CPSI.sum(axis=0)
    for n in range(NGAP):
        w.writerow([n + 1, int(PA[n]), int(PB[n]), int(G[n]), f"{DJ0[n]:.10f}", f"{DLI[n]:.12g}", f"{RTR[n]:.6e}",
                    f"{DLI[n]+RTR[n]+SJ300[n]:.10f}", f"{DLI[n]+RTR[n]+SJ_ALL[n]:.10f}",
                    f"{DJ0[n]-DLI[n]-RTR[n]-SJ300[n]:.6e}", f"{DJ0[n]-DLI[n]-RTR[n]-SJ_ALL[n]:.6e}",
                    f"{DRPSI[n]:.10f}", f"{SP300[n]:.10f}", f"{SPSI_ALL[n]:.10f}", f"{DRPSI[n]-SP300[n]:.6e}",
                    f"{DRPSI[n]-SPSI_ALL[n]:.6e}"])

meta = {
    "experience": "E264 matrice des contributions locales",
    "date": "2026-10-14",
    "zeros": {"fichier": os.path.relpath(ZEROS_FILE, ROOT), "source": "Odlyzko, hauteurs publiées (~9 décimales)",
              "statut_1_3": "ON démontrés dans Lean (coupures 15/22/28)",
              "statut_1_300": "ON et exhaustifs, certifiés HORS Lean (Arb, E174) — jamais « certifié dans Lean »",
              "statut_301_5000": "numériques publiés, référence de troncature seulement", "multiplicite": 1, "beta": 0.5},
    "ecarts": {"nombre": NGAP, "p_1": 2, "p_dernier": int(PB[-1]), "csv_cellules": NCSV},
    "canal_J": {"contribution": "C_{j,n} = -2 Re[Ei(rho log p_{n+1}) - Ei(rho log p_n)], Ei principal = -E1(-z) + i pi sgn(Im z)",
                "cible": "Delta J0_n = 1 + sum 1/k sur q^k strictement intérieurs (milieu des sauts)",
                "fond": "Delta li (mpmath.li, valeur principale)",
                "correctif_trivial": "R_n = -int_{p_n}^{p_{n+1}} dt/(t(t^2-1) log t)",
                "ordre_sommation": "hauteurs croissantes (convergence conditionnelle)"},
    "canal_psi": {"contribution": "Cpsi_{j,n} = 2 Re[-(1/(rho+1)) (q^rho - p^rho)/rho]",
                  "cible": "Rpsi(q) - Rpsi(p), Rpsi = sum_{n<x} Lambda(n)(1-n/x) - fond Lean smoothedZeroBackground",
                  "fond": "x/2 - log 2pi + (zeta'/zeta)(-1)/x - sum_{k>=1} x^{-2k}/(2k(2k-1)) ; (zeta'/zeta)(-1) = %.12f" % ZP_M1,
                  "note": "E244 omettait le terme (zeta'/zeta)(-1)/x ; repris ici conformément à la définition Lean"},
    "precision": {"J_scipy_vs_mpmath30_max": float(errJ.max()), "J_mediane": float(np.median(errJ)),
                  "psi_scipy_vs_mpmath30_max": float(errPSI.max()), "psi_mediane": float(np.median(errPSI)),
                  "equivalence_Ei_integrale_max": float(eq_err.max()), "quadrature_4_vs_16_max": float(max(conv)),
                  "R_trivial_scipy_vs_mpmath_max": float(errR), "cellules_testees": len(cells)},
    "contacts": {"formule": "C_k = exp((arctan(2T) + k pi)/T) (authentic_contacts, ON)", "total_300x5000": int(CNT.sum()),
                 "fraction_cellules_avec_contact": float(np.mean(CNT > 0))},
    "duree_s": time.time() - T0,
}
dump_json(meta, os.path.join(OUT, "e264_metadata.json"))
with open(os.path.join(OUT, "e264_log.md"), "w") as f:
    f.write("\n".join(LOGL) + "\n")
log(f"[E264] terminé en {time.time()-T0:.1f} s")
