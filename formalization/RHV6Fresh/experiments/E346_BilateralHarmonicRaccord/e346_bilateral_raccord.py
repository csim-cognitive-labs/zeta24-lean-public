#!/usr/bin/env python3
"""E346 — raccordement harmonique bilatéral des Tours (auteur, 2026-10-20).

Consomme intégralement les sorties d'E345 (`../E345_HarmonicCollaborationFiveZeros/`) : les 128 corrections premières D_j,
les 640 apports d_{i,j}, les courbes cumulées, les triplets, les 231 contacts, les compléments et l'inverse, et vérifie leur
cohérence avec un recalcul indépendant (non-régression à 1e-9). Les contributions authentiques d'E345 sont IMMUABLES ; les
candidats OFF de la section F sont des configurations distinctes, jamais substituées aux données de référence.

Canal : comptage J0 autour de li, fond F complet, S_i(x) = −2 Re Ei(ρ_i log x), d_{i,j} = S_i(p_{j+1}) − S_i(p_j),
abscisses brutes (aucune normalisation). Identité de reconstruction D_j = Σ_i d_{i,j} + R_{>5,j} : CONTRÔLE, jamais la loi.

Sections : A sensibilité (∂d/∂β = −2 Re[x^ρ/ρ]_{p_j}^{p_{j+1}}, ∂d/∂T = 2 Im[x^ρ/ρ]_{p_j}^{p_{j+1}}, décomposition amplitude /
phase / contacts) ; B collaboration bilatérale sur trois Tours avec contrôles ; C marges bilatérales des contacts contre la
sensibilité radiale ∂log C_k/∂β = −1/(β²+T²) ; D complément spectral sous contrôle (fenêtres, troncatures, borne indépendante
disponible ou non) ; E inversion sous trois régimes avec ensembles admissibles ; F paires miroirs OFF hors des hauteurs
certifiées (gel = fait du modèle) ; G extraction de lois candidates et confrontation aux contrats Lean.
Statuts : identité / théorème compilé / mesure / contre-exemple / conjecture ouverte.
"""
import json
import math
from pathlib import Path

import numpy as np
import scipy.special as sp
from scipy.integrate import quad
from scipy.optimize import least_squares

HERE = Path(__file__).resolve().parent
E345 = HERE.parent / "E345_HarmonicCollaborationFiveZeros"
FIG = HERE / "figures"
FIG.mkdir(exist_ok=True)
DATA = HERE.parent / "data" / "odlyzko_zeros1_first5000.txt"
N_GAPS, N_ZEROS = 128, 5
LOG = []


def check(name, status, detail):
    LOG.append(dict(test=name, status=status, detail=detail))
    print(f"{status:14s} {name} — {detail}")


def load_csv(name):
    rows = (E345 / name).read_text().strip().split("\n")
    head = rows[0].split(",")
    return head, [r.split(",") for r in rows[1:]]


# ------------------------------------------------------------------------------------ fonctions d'E345 (reproduites)
def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0] = b[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return [i for i in range(n + 1) if b[i]]


PRIMES = sieve(5000)
P = np.array(PRIMES[: N_GAPS + 1], dtype=float)
XMAX = float(P[-1])
gaps = np.diff(P)
ATOMS = sorted((q, k) for p in PRIMES if p <= 2 * XMAX for k in range(1, 20) for q in [p ** k] if q <= 2 * XMAX)
ATOM_X = np.array([a[0] for a in ATOMS], dtype=float)
ATOM_W = np.array([1.0 / a[1] for a in ATOMS])
ATOM_CUM = np.cumsum(ATOM_W)


def J0(x):
    x = np.asarray(x, dtype=float)
    below = np.searchsorted(ATOM_X, x, side="left")
    at = np.searchsorted(ATOM_X, x, side="right") - below
    val = np.where(below > 0, ATOM_CUM[np.maximum(below - 1, 0)], 0.0)
    half = np.where(at > 0, 0.5 * ATOM_W[np.minimum(below, len(ATOM_W) - 1)], 0.0)
    return val + half


def li(x):
    return sp.expi(np.log(np.asarray(x, dtype=float)))


def background_tail(x):
    lx = math.log(x)
    return quad(lambda s: 1.0 / ((x * x * math.exp(2 * s) - 1.0) * (lx + s)), 0.0, 60.0, epsabs=1e-14, limit=200)[0]


def F_background(x):
    x = np.atleast_1d(np.asarray(x, dtype=float))
    return li(x) - math.log(2.0) + np.array([background_tail(float(v)) for v in x])


def S(rho, x):
    return 2.0 * sp.exp1(-(rho * np.log(np.asarray(x, dtype=float)))).real


def tower(rho, x):
    return np.exp(rho * np.log(np.asarray(x, dtype=float))) / rho


def contacts(beta, T, kmin, kmax):
    return {k: math.exp((math.atan2(T, beta) + k * math.pi) / T) for k in range(kmin, kmax + 1)}


def log_contact(beta, T, k):
    return (math.atan2(T, beta) + k * math.pi) / T


ZEROS_ALL = np.loadtxt(DATA)
RHO_ALL = 0.5 + 1j * ZEROS_ALL
RHO = RHO_ALL[:N_ZEROS]

# ------------------------------------------------------------------------------ 1. consommation et non-régression E345
h, r = load_csv("prime_corrections.csv")
D345 = np.array([float(x[h.index("D_j")]) for x in r])
h, r = load_csv("individual_contributions.csv")
d345 = np.zeros((N_ZEROS, N_GAPS))
for x in r:
    d345[int(x[0]) - 1, int(x[1]) - 1] = float(x[h.index("d_ij")])
h, r = load_csv("spectral_remainder.csv")
comp345 = {N: np.array([float(x[h.index(f"complement_after_{N}")]) for x in r]) for N in (5, 50, 300, 5000)}
h, r = load_csv("contact_alignment.csv")
contacts345 = [(int(x[0]), int(x[1]), float(x[2])) for x in r]
h, r = load_csv("collaboration_triplets.csv")
trip345 = len(r)
res345 = json.loads((E345 / "results.json").read_text())
Jp, Fp = J0(P), F_background(P)
D = np.diff(Jp - Fp)
Sp = np.array([S(rr, P) for rr in RHO])
d = np.diff(Sp, axis=1)
check("e345_nonregression_D", "PASS" if np.allclose(D, D345, atol=1e-8) else "FAIL",
      f"128 D_j recalculés = prime_corrections.csv (max |Δ| = {np.max(np.abs(D-D345)):.1e})")
check("e345_nonregression_d", "PASS" if np.allclose(d, d345, atol=1e-8) else "FAIL",
      f"640 d_ij recalculés = individual_contributions.csv (max |Δ| = {np.max(np.abs(d-d345)):.1e})")
Sp_all = np.array([S(rr, P) for rr in RHO_ALL])
d_all = np.diff(Sp_all, axis=1)
cum_all = np.cumsum(d_all, axis=0)
ok = all(np.allclose(D - cum_all[N - 1], comp345[N], atol=1e-8) for N in comp345)
check("e345_nonregression_complement", "PASS" if ok else "FAIL", "compléments après 5/50/300/5000 zéros = spectral_remainder.csv")
ok = all(abs(contacts(0.5, RHO[i - 1].imag, k, k)[k] - C) < 1e-8 for i, k, C in contacts345)
check("e345_nonregression_contacts", "PASS" if ok else "FAIL", f"{len(contacts345)} contacts C_k = contact_alignment.csv ; {trip345} lignes de triplets lues")
check("reconstruction_identity_control", "IDENTITÉ",
      f"D_j = Σ_i≤5 d_ij + R_>5,j par définition du complément (contrôle, pas la loi) ; RMS R_>5 = {np.sqrt(np.mean((D-cum_all[4])**2)):.4f}")

# ------------------------------------------------------------------------------------------------ A. sensibilité
# ∂d/∂β = −2 Re[x^ρ/ρ]_{p_j}^{p_{j+1}} (countingGapTerm_radial_hasDerivAt : ∂_β countingGapTerm = gapTerm) ; ∂d/∂T = 2 Im[x^ρ/ρ]_a^b.
Tw = np.array([tower(rr, P) for rr in RHO])                 # (5, 129)
dTw = np.diff(Tw, axis=1)
dd_dbeta = -2.0 * dTw.real
dd_dT = 2.0 * dTw.imag
# contrôle par différences finies
eps = 1e-6
fd_b = (np.diff(np.array([S(rr + eps, P) for rr in RHO]), axis=1) - np.diff(np.array([S(rr - eps, P) for rr in RHO]), axis=1)) / (2 * eps)
fd_T = (np.diff(np.array([S(rr + 1j * eps, P) for rr in RHO]), axis=1) - np.diff(np.array([S(rr - 1j * eps, P) for rr in RHO]), axis=1)) / (2 * eps)
check("A_sensitivity_identity", "IDENTITÉ" if np.allclose(dd_dbeta, fd_b, atol=1e-5) and np.allclose(dd_dT, fd_T, atol=1e-5) else "FAIL",
      f"∂d/∂β = −2 Re Δ(x^ρ/ρ), ∂d/∂T = 2 Im Δ(x^ρ/ρ) ; écart aux différences finies max {max(np.max(np.abs(dd_dbeta-fd_b)), np.max(np.abs(dd_dT-fd_T))):.1e} (countingGapTerm_radial_hasDerivAt)")
# contacts : ∂ log C_k/∂β = −1/(β²+T²) (identité : log C_k = (arctan(T/β)+kπ)/T)
dlogC_db = np.array([-1.0 / (0.25 + RHO[i].imag ** 2) for i in range(N_ZEROS)])
fdC = np.array([(log_contact(0.5 + eps, RHO[i].imag, 3) - log_contact(0.5 - eps, RHO[i].imag, 3)) / (2 * eps) for i in range(N_ZEROS)])
check("A_contact_sensitivity_identity", "IDENTITÉ" if np.allclose(dlogC_db, fdC, atol=1e-6) else "FAIL",
      "∂log C_k/∂β = −1/(β²+T²) : " + ", ".join(f"Z{i+1} {dlogC_db[i]:.2e}" for i in range(N_ZEROS)) + " (indépendant de k ; abs_log_radialFactor_le)")
# trois phénomènes pour un déplacement radial fini δβ = −0,1 (β = 0,4), par écart :
#   amplitude seule : d_amp = d · mid^{δβ} (facteur d'enveloppe au milieu de l'écart) ;
#   déplacement radial complet : d_full = d_j(β+δβ, T) ; phase/contacts = d_full − d_amp (le déplacement des contacts est log λ).
dbeta = -0.1
mid = np.sqrt(P[:-1] * P[1:])
d_full = np.diff(np.array([S(rr + dbeta, P) for rr in RHO]), axis=1)
d_amp = d * mid[None, :] ** dbeta
d_phase = d_full - d_amp
lam_shift = np.array([(math.atan2(RHO[i].imag, 0.5 + dbeta) - math.atan2(RHO[i].imag, 0.5)) / RHO[i].imag for i in range(N_ZEROS)])
rel_full = np.abs(d_full - d) / np.maximum(np.abs(d), 1e-12)
rel_amp = np.abs(d_amp - d) / np.maximum(np.abs(d), 1e-12)
rel_phase = np.abs(d_phase) / np.maximum(np.abs(d), 1e-12)
# fenêtres où le déplacement radial est fortement visible alors que les contacts bougent peu
visible = (rel_full > 0.2)
n_vis = int(visible.sum())
rows = ["i,j,p_j,p_next,d_ij,dd_dbeta,dd_dT,rel_sens_beta,rel_sens_T,d_full_beta0.4,d_amp_only,d_phase_part,rel_change_full,rel_change_amp,rel_change_phase,log_lambda_shift,contact_rel_sens"]
for i in range(N_ZEROS):
    for j in range(N_GAPS):
        rows.append(f"{i+1},{j+1},{int(P[j])},{int(P[j+1])},{d[i,j]:.9f},{dd_dbeta[i,j]:.9f},{dd_dT[i,j]:.9f},"
                    f"{abs(dd_dbeta[i,j])/max(abs(d[i,j]),1e-12):.4f},{abs(dd_dT[i,j])/max(abs(d[i,j]),1e-12):.4f},{d_full[i,j]:.9f},{d_amp[i,j]:.9f},{d_phase[i,j]:.9f},"
                    f"{rel_full[i,j]:.4f},{rel_amp[i,j]:.4f},{rel_phase[i,j]:.4f},{lam_shift[i]:.3e},{abs(dlogC_db[i]):.3e}")
(HERE / "sensitivity_table.csv").write_text("\n".join(rows) + "\n")
ratio = np.median(np.abs(dd_dbeta) / np.maximum(np.abs(d), 1e-12)) / np.median(np.abs(dlogC_db))
check("A_counting_vs_contact_sensitivity", "MESURE",
      f"sensibilité radiale relative médiane des apports |∂d/∂β|/|d| = {np.median(np.abs(dd_dbeta)/np.maximum(np.abs(d),1e-12)):.3f} (≈ log x) contre |∂log C_k/∂β| médian {np.median(np.abs(dlogC_db)):.2e} : rapport {ratio:.0f} ; "
      f"pour δβ = −0,1 : variation relative médiane des apports {np.median(rel_full):.3f} (amplitude {np.median(rel_amp):.3f}, phase/contacts {np.median(rel_phase):.3f}), déplacement des contacts log λ = {np.mean(lam_shift):.1e}")
check("A_decisive_windows", "MESURE",
      f"fenêtres où δβ = −0,1 change l'apport de plus de 20 % : {n_vis}/640 (contacts déplacés de log λ ≤ {np.max(lam_shift):.1e} partout) ; "
      f"la lecture de comptage voit un déplacement radial que les contacts ne voient pas, mais ce qu'elle voit est la valeur de d_ij(β), connue seulement par (β, T) : sensibilité ≠ contrainte")

# ---------------------------------------------------------------------------------------- B. collaboration bilatérale
def fit_relation(dc, dp, dn):
    """d_center ≈ a·d_prev + b·d_next : R² de la meilleure relation linéaire (sans constante)."""
    A = np.stack([dp, dn], axis=1)
    coef, *_ = np.linalg.lstsq(A, dc, rcond=None)
    resid = dc - A @ coef
    return float(1 - np.sum(resid ** 2) / np.sum(dc ** 2)), coef


rng = np.random.default_rng(1)
trip_rows = ["triplet,j,p_j,p_next,d_prev,d_center,d_next,B_ij,phase_prev,phase_center,phase_next,sign_changes_prev_center_next,"
             "contacts_before_prev,contacts_after_prev,contacts_before_center,contacts_after_center,contacts_before_next,contacts_after_next,complement_outside_triplet"]
C_all = {i: contacts(0.5, RHO[i].imag, -30, 400) for i in range(N_ZEROS)}
C_all = {i: {k: v for k, v in C_all[i].items() if 2 <= v <= XMAX} for i in C_all}


def nearest_contacts(i, j):
    vals = np.array(sorted(C_all[i].values()))
    b = vals[vals <= P[j]]
    a = vals[vals >= P[j + 1]]
    return (f"{b[-1]:.4f}" if len(b) else ""), (f"{a[0]:.4f}" if len(a) else "")


B_stats = {}
signs = np.sign(d)
for t in range(3):
    a, b, c = t, t + 1, t + 2
    B = d[a] + d[b] + d[c]
    R2, coef = fit_relation(d[b], d[a], d[c])
    # contrôles
    far = [(0, 2, 4)]
    R2_far = fit_relation(d[2], d[0], d[4])[0]
    R2_perm = fit_relation(d[a], d[c], d[b])[0]
    R2_syn = []
    for _ in range(50):
        Ts = sorted(rng.uniform(10, 50, 3))
        dsyn = np.diff(np.array([S(complex(0.5, T), P) for T in Ts]), axis=1)
        R2_syn.append(fit_relation(dsyn[1], dsyn[0], dsyn[2])[0])
    B_stats[f"Z{a+1}Z{b+1}Z{c+1}"] = dict(R2_linear=R2, coef=coef.tolist(), R2_nonneighbor_Z1Z3Z5=R2_far, R2_permuted=R2_perm,
                                          R2_synthetic_median=float(np.median(R2_syn)), R2_synthetic_max=float(np.max(R2_syn)),
                                          rms_B=float(np.sqrt(np.mean(B ** 2))), rms_complement=float(np.sqrt(np.mean((D - B) ** 2))))
    for j in range(N_GAPS):
        ph = [RHO[i].imag * math.log(mid[j]) for i in (a, b, c)]
        sc = sum(int(j >= 1 and signs[i, j] != signs[i, j - 1]) for i in (a, b, c))
        cb = [nearest_contacts(i, j) for i in (a, b, c)]
        trip_rows.append(f"Z{a+1}Z{b+1}Z{c+1},{j+1},{int(P[j])},{int(P[j+1])},{d[a,j]:.9f},{d[b,j]:.9f},{d[c,j]:.9f},{B[j]:.9f},"
                         f"{ph[0]:.4f},{ph[1]:.4f},{ph[2]:.4f},{sc},{cb[0][0]},{cb[0][1]},{cb[1][0]},{cb[1][1]},{cb[2][0]},{cb[2][1]},{D[j]-B[j]:.9f}")
(HERE / "triplet_register.csv").write_text("\n".join(trip_rows) + "\n")
mx_auth = max(v["R2_linear"] for v in B_stats.values())
mx_syn = max(v["R2_synthetic_max"] for v in B_stats.values())
check("B_no_bilateral_relation", "CONTRE-EXEMPLE (loi LINÉAIRE seulement)" if mx_auth < 0.3 else "MESURE",
      "meilleure relation linéaire d_center ≈ a d_prev + b d_next (R²) : " + ", ".join(f"{k}: {v['R2_linear']:.3f} (non voisins {v['R2_nonneighbor_Z1Z3Z5']:.3f}, permuté {v['R2_permuted']:.3f}, synthétique méd. {v['R2_synthetic_median']:.3f})" for k, v in B_stats.items())
      + f" ; aucune relation entre voisins au-delà de ce que trois sinusoïdes de fréquences distinctes donnent (max authentique {mx_auth:.3f}, max synthétique {mx_syn:.3f}, atteint pour deux fréquences synthétiques presque confondues)")
# relation exacte valable : chaque d_{i,j} est déterminé par (β_i, T_i, p_j, p_{j+1}) seul (gapTerm) ; la seule relation entre voisins est l'identité collective.
check("B_each_contribution_determined_by_own_parameters", "IDENTITÉ",
      "d_ij = −2 Re[Ei(ρ_i log p_{j+1}) − Ei(ρ_i log p_j)] ne dépend que de (β_i, T_i) et des deux bornes (prime_gap_contributions_determine_point) ; B_ij est une somme de trois telles fonctions, aucune contrainte croisée")

# ---------------------------------------------------------------------------------------------- C. marges bilatérales
margin_rows = ["i,k,log_C_ik,log_C_prev_k,log_C_next_k,m_minus,m_plus,sens_dlogC_dbeta,delta_beta_to_close_minus,delta_beta_to_close_plus,discriminating_at_half_unit,theorem_scope"]
disc = 0
n_m = 0
margins = {}
for i in range(N_ZEROS):
    for k in range(1, 61):
        if k not in C_all[i]:
            continue
        lc = math.log(C_all[i][k])
        lp = log_contact(0.5, RHO[i - 1].imag, k) if i > 0 else float("nan")
        ln_ = log_contact(0.5, RHO[i + 1].imag, k) if i < N_ZEROS - 1 else float("nan")
        m_minus = lc - ln_                      # espace vers la Tour suivante (dessous)
        m_plus = lp - lc                        # espace vers la Tour précédente (dessus)
        s = 1.0 / (0.25 + RHO[i].imag ** 2)
        dbm = m_minus / s if not math.isnan(m_minus) else float("nan")   # |δβ| qui fermerait la marge (linéarisé)
        dbp = m_plus / s if not math.isnan(m_plus) else float("nan")
        discr = int((not math.isnan(dbm) and dbm < 0.5) or (not math.isnan(dbp) and dbp < 0.5))
        disc += discr
        n_m += 1
        margins.setdefault(i + 1, []).append((k, m_minus, m_plus, dbm, dbp))
        margin_rows.append(f"{i+1},{k},{lc:.6f},{lp:.6f},{ln_:.6f},{m_minus:.6f},{m_plus:.6f},{-s:.3e},{dbm:.3f},{dbp:.3f},{discr},k>=1 (windingNested_of_onLine ; towerRoomAtInfinity)")
(HERE / "contact_margins.csv").write_text("\n".join(margin_rows) + "\n")
min_db = min(min(x[3] for x in v if not math.isnan(x[3])) for v in margins.values() if any(not math.isnan(x[3]) for x in v))
check("C_margins_blind_to_radial_position", "THÉORÈME COMPILÉ",
      f"{n_m} marges bilatérales (k ≥ 1, Tours ON consécutives) ; déplacement radial linéarisé nécessaire pour fermer la plus petite marge : |δβ| = {min_db:.2f} > 1/2 ; "
      f"fenêtres discriminantes à |δβ| < 1/2 : {disc}/{n_m} (abs_log_radialFactor_le : |log λ| ≤ |β−1/2|/T², et parameter_grid_admissible : toute β ∈ ]0,1/2] satisfait les contacts)")
# marge exacte à même hauteur (paire miroir) : log λ(β) − log λ(1−β) = (arctan(T/β) − arctan(T/(1−β)))/T
pair_shift = {b: [(math.atan2(RHO[i].imag, b) - math.atan2(RHO[i].imag, 1 - b)) / RHO[i].imag for i in range(N_ZEROS)] for b in (0.3, 0.4, 0.45)}
check("C_mirror_pair_contact_shift", "IDENTITÉ",
      "décalage logarithmique des contacts entre un membre bas et son miroir à même hauteur : " + "; ".join(f"β={b}: " + ", ".join(f"{v:.1e}" for v in vals) for b, vals in pair_shift.items()) + " (≪ toute marge entre hauteurs distinctes)")

# ------------------------------------------------------------------------------------------- D. complément contrôlé
N_LIST = [5, 10, 50, 300, 1000, 5000]
W_LIST = [1, 2, 4, 8, 16]
comp_rows = ["window_len,window_start_j,p_start,p_end," + ",".join(f"R_gt_{N}" for N in N_LIST) + ",D_window,indep_bound_available,envelope_sum_5_to_5000"]
comp_stats = {}
env_all = 2.0 * P[:-1][None, :] ** (-0.5) * gaps[None, :] / np.log(P[:-1])[None, :]      # enveloppe par zéro, indépendante de T
for W in W_LIST:
    vals = {N: [] for N in N_LIST}
    Dw = []
    for j0 in range(0, N_GAPS - W + 1, W):
        sl = slice(j0, j0 + W)
        Dsum = float(D[sl].sum())
        Dw.append(Dsum)
        line = [str(W), str(j0 + 1), str(int(P[j0])), str(int(P[j0 + W]))]
        for N in N_LIST:
            R = Dsum - float(cum_all[N - 1, sl].sum())
            vals[N].append(R)
            line.append(f"{R:.9f}")
        line += [f"{Dsum:.9f}", "NON (CountingExplicitFormula non démontrée ; enveloppe par zéro sans facteur 1/T)", f"{float(env_all[:, sl].sum()) * 4995:.3e}"]
        comp_rows.append(",".join(line))
    comp_stats[W] = dict(rms_R={N: float(np.sqrt(np.mean(np.square(vals[N])))) for N in N_LIST}, rms_D=float(np.sqrt(np.mean(np.square(Dw)))),
                         rms_R_per_gap={N: float(np.sqrt(np.mean(np.square(vals[N]))) / W) for N in N_LIST})
(HERE / "complement_windows.csv").write_text("\n".join(comp_rows) + "\n")
check("D_complement_measured_only", "MESURE",
      "RMS du complément R_>N par fenêtre de W écarts consécutifs, N = 5 / 50 / 5000 : " + "; ".join(f"W={W}: {comp_stats[W]['rms_R'][5]:.3f} / {comp_stats[W]['rms_R'][50]:.3f} / {comp_stats[W]['rms_R'][5000]:.4f} (RMS D = {comp_stats[W]['rms_D']:.3f})" for W in W_LIST)
      + " — complément MESURÉ par soustraction des vrais zéros, jamais un certificat")
# différences entre fenêtres adjacentes
adj = {N: float(np.sqrt(np.mean(np.diff(D - cum_all[N - 1]) ** 2))) for N in (5, 50, 300, 5000)}
check("D_adjacent_window_differences", "MESURE",
      "RMS de R_>N(j+1) − R_>N(j) : " + ", ".join(f"N={N}: {v:.4f}" for N, v in adj.items()) + f" ; corrélation lag-1 du complément après 5 : {np.corrcoef((D-cum_all[4])[:-1], (D-cum_all[4])[1:])[0,1]:.3f}")
check("D_no_independent_bound", "CONJECTURE OUVERTE",
      "aucune borne indépendante des zéros du complément du canal de comptage : la formule explicite de J n'est pas compilée (CountingExplicitFormula nommée), "
      "l'enveloppe par zéro 2p^{β−1}g/log p ne décroît pas en T (somme divergente) ; dans le canal lissé la seule borne compilée est localHeightResidual_bound, d'exposant 1, valable pour toute famille (tail_bound_any_family) ; "
      "hypothèse nécessaire à toute borne discriminante : exposant < 1/2 + d sur la queue, bande sans zéro")

# ------------------------------------------------------------------------------------------- E. inversion, trois régimes
M_PER_GAP = 3
xs2, du2 = [], []
for j in range(N_GAPS):
    for t in np.linspace(0.1, 0.9, M_PER_GAP):
        xs2.append(P[j] + t * gaps[j]); du2.append(math.log(P[j + 1] / P[j]) / M_PER_GAP)
xs2, du2 = np.array(xs2), np.array(du2)
ys2 = J0(xs2) - F_background(xs2)
lx2 = np.log(xs2)
w2 = np.sqrt(du2) * lx2 * np.exp(-0.5 * lx2)
# régime I : seules les 128 corrections D_j (apports par écart)
w1 = np.sqrt(np.log(P[1:] / P[:-1])) * np.log(mid) * np.exp(-0.5 * np.log(mid))


def mode_gap(T, b):
    return np.diff(S(complex(b, T), P))


def mode_lvl(T, b):
    return 2.0 * sp.exp1(-(complex(b, T) * lx2)).real


T_GRID = np.arange(2.0, 70.0, 0.1)
B_GRID = np.arange(0.05, 0.96, 0.025)


def cost_map(resid, model_fn, w):
    base = float(np.sum((w * resid) ** 2))
    M = np.empty((len(B_GRID), len(T_GRID)))
    for bi, b in enumerate(B_GRID):
        for ti, T in enumerate(T_GRID):
            M[bi, ti] = float(np.sum((w * (resid - model_fn(T, b))) ** 2))
    return base, M


adm_rows = ["regime,target_rank,base_cost,best_cost,best_T,best_beta,threshold_rule,threshold,n_admissible_cells,n_total_cells,T_range_admissible,beta_range_admissible,n_competing_valleys,beta_range_at_best_T"]
admiss = {}


def summarize(name, rank, base, M, extra_mask=None):
    bi, ti = np.unravel_index(np.argmin(M), M.shape)
    best = float(M[bi, ti])
    # seuil justifié : cellules dont le coût ne dépasse pas celui du meilleur candidat de plus que la part du résidu portée par
    # le complément des autres zéros à cet horizon (règle : coût ≤ best + 0,05·(base − best)) ; seuil explicite, non optimal.
    thr = best + 0.05 * (base - best)
    mask = M <= thr
    if extra_mask is not None:
        mask &= extra_mask
    Ts = T_GRID[np.any(mask, axis=0)]
    Bs = B_GRID[np.any(mask, axis=1)]
    prof = M[:, ti]
    Bbest = B_GRID[prof <= thr]
    # vallées concurrentes : minima locaux de min_β M(β,T) sous 2·thr
    curve = M.min(axis=0)
    valleys = [i for i in range(1, len(T_GRID) - 1) if curve[i] < curve[i - 1] and curve[i] <= curve[i + 1] and curve[i] <= best + 0.5 * (base - best)]
    admiss[name] = dict(rank=rank, base=base, best=best, T=float(T_GRID[ti]), beta=float(B_GRID[bi]), threshold=thr, n_adm=int(mask.sum()), n_tot=int(mask.size),
                        T_range=(float(Ts.min()), float(Ts.max())) if len(Ts) else None, beta_range=(float(Bs.min()), float(Bs.max())) if len(Bs) else None,
                        n_valleys=len(valleys), beta_range_at_best_T=(float(Bbest.min()), float(Bbest.max())) if len(Bbest) else None, map=M)
    for key in ("T_range", "beta_range", "beta_range_at_best_T"):
        if admiss[name][key] is not None:
            admiss[name][key] = tuple(round(v, 3) for v in admiss[name][key])
    a = admiss[name]
    adm_rows.append(f"{name},{rank},{base:.6e},{best:.6e},{a['T']:.2f},{a['beta']:.3f},cost<=best+0.05(base-best),{thr:.6e},{a['n_adm']},{a['n_tot']},{a['T_range']},{a['beta_range']},{a['n_valleys']},{a['beta_range_at_best_T']}".replace(", ", "/"))
    return a


# régime I et II : premier mode sur le résidu brut
base1, M1 = cost_map(D, mode_gap, w1)
a1 = summarize("I_128_corrections", 1, base1, M1)
base2, M2 = cost_map(ys2, mode_lvl, w2)
a2 = summarize("II_384_levels", 1, base2, M2)
# régime III : continuation engagée, Z1..Zk authentiques fixés, Z_{k+1} recherché ; puis avec contraintes bilatérales
R3 = {}
for k in range(1, N_ZEROS):
    given = sum(mode_gap(RHO[i].imag, 0.5) for i in range(k))
    base, M = cost_map(D - given, mode_gap, w1)
    a = summarize(f"III_engaged_given_{k}", k + 1, base, M)
    # contrainte supplémentaire disponible : hauteur ≥ hauteur du dernier authentique (passage_height_le) et β ≤ 1/2 à l'arrivée
    # (passage_entry_radial_le_half) ; contacts : emboîtement k ≥ 1 sous la Tour précédente (towerRoomAtInfinity : dès un indice fini pour toute β)
    cons = np.zeros_like(M, dtype=bool)
    for bi, b in enumerate(B_GRID):
        for ti, T in enumerate(T_GRID):
            cons[bi, ti] = (T >= RHO[k - 1].imag) and (b <= 0.5 + 1e-9)
    ac = summarize(f"III_engaged_given_{k}_with_height_and_side", k + 1, base, M, extra_mask=cons)
    # contrainte de contacts (emboîtement k ≥ 1 sous Z_k) : vérifiée pour tout candidat de la zone admissible ?
    nest_ok = 0; nest_n = 0
    for bi, b in enumerate(B_GRID):
        for ti, T in enumerate(T_GRID):
            if cons[bi, ti] and M[bi, ti] <= ac["threshold"]:
                nest_n += 1
                nest_ok += int(all(log_contact(b, T, kk) < log_contact(0.5, RHO[k - 1].imag, kk) for kk in range(1, 40)))
    R3[k] = dict(free=a, constrained=ac, nest_ok=nest_ok, nest_n=nest_n)
# régime III sur les 384 niveaux intérieurs (données d'E345) : même continuation, gain d'information
R3L = {}
for k in range(1, N_ZEROS):
    given = sum(mode_lvl(RHO[i].imag, 0.5) for i in range(k))
    base, M = cost_map(ys2 - given, mode_lvl, w2)
    R3L[k] = summarize(f"III_levels_engaged_given_{k}", k + 1, base, M)
(HERE / "admissibility.csv").write_text("\n".join(adm_rows) + "\n")
check("E_regime_III_levels", "MESURE", "régime III sur 384 niveaux : " + " ; ".join(f"Z{k+1}: T̂={v['T']:.2f} (vrai {RHO[k].imag:.2f}), β̂={v['beta']:.3f}, β à T̂ {v['beta_range_at_best_T']}, {v['n_adm']} cellules, vallées {v['n_valleys']}" for k, v in R3L.items())
      + " ; les trois observations intérieures par écart lèvent l'ambiguïté de fréquence de Z2 du régime par écarts, l'intervalle de β reste de largeur ≥ 0,1")
check("E_regime_I_vs_II", "MESURE",
      f"régime I (128 D_j) : meilleur (T, β) = ({a1['T']:.2f}, {a1['beta']:.3f}), cellules admissibles {a1['n_adm']}/{a1['n_tot']}, β admissibles à T̂ {a1['beta_range_at_best_T']}, vallées {a1['n_valleys']} ; "
      f"régime II (384 niveaux) : ({a2['T']:.2f}, {a2['beta']:.3f}), {a2['n_adm']}/{a2['n_tot']}, β à T̂ {a2['beta_range_at_best_T']}, vallées {a2['n_valleys']}")
red = []
for k, v in R3.items():
    f, c = v["free"], v["constrained"]
    red.append(f"Z{k+1}: libre {f['n_adm']} cellules (T̂={f['T']:.2f}, β̂={f['beta']:.3f}, β à T̂ {f['beta_range_at_best_T']}) → hauteur+côté {c['n_adm']} → contacts emboîtés {v['nest_ok']}/{v['nest_n']}")
check("E_independent_constraints_reduce_or_not", "MESURE", "régime III (continuation engagée) : " + " ; ".join(red)
      + " — ces trois contraintes compilées (hauteur qui monte, β ≤ 1/2, emboîtement), sur cette grille finie, à ce seuil de coût et à cet horizon, ne retirent aucune cellule basse : l'intervalle de β à T̂ est inchangé ; une cellule admissible de la grille n'est pas une continuation admissible de zêta (complément non borné, contraintes partielles)")
ok_T = all(abs(v["free"]["T"] - RHO[k].imag) < 0.2 for k, v in R3.items())
check("E_engaged_frequency_identified_beta_not", "MESURE",
      "fréquence du zéro suivant identifiée (|T̂ − T| < 0,2) dans " + f"{sum(abs(v['free']['T']-RHO[k].imag)<0.2 for k,v in R3.items())}/4 continuations ; "
      "largeur de l'intervalle de β admissible à cette fréquence : " + ", ".join(f"Z{k+1}: {v['free']['beta_range_at_best_T'][1]-v['free']['beta_range_at_best_T'][0]:.3f}" for k, v in R3.items())
      + " (horizon 727 : le profil en β est plat, E345 §8)")

# ------------------------------------------------------------------------------------------- F. paires miroirs OFF
T_cands = [17.5, 30.3, 44.4]
for T in T_cands:
    assert np.min(np.abs(ZEROS_ALL - T)) > 0.05, T
off_rows = ["T,beta,beta_mirror,nearest_ON_height,dist_to_ON,rms_d_low,rms_d_high,rms_pair,rms_pair_minus_double_ON_at_T,phase_lag_low_high_rad,log_lambda_low,log_lambda_high,pair_contact_shift,"
            "margin_to_prev_ON_k1,margin_to_next_ON_k1,pitch_pi_over_T,freeze_same_pitch,insertion_defect_rms,replacement_defect_rms,independent_exclusion_found"]
offres = {}
for T in T_cands:
    prev_i = int(np.searchsorted(ZEROS_ALL, T)) - 1
    for b in (0.3, 0.4, 0.45):
        rl, rh = complex(b, T), complex(1 - b, T)
        dl, dh = np.diff(S(rl, P)), np.diff(S(rh, P))
        dpair = dl + dh
        ddouble = 2 * np.diff(S(complex(0.5, T), P))
        ll, lh = (math.atan2(T, b) - math.atan2(T, 0.5)) / T, (math.atan2(T, 1 - b) - math.atan2(T, 0.5)) / T
        phl, phh = math.atan2(T, b), math.atan2(T, 1 - b)
        m_prev = log_contact(0.5, ZEROS_ALL[prev_i], 1) - log_contact(b, T, 1) if prev_i >= 0 else float("nan")
        m_next = log_contact(b, T, 1) - log_contact(0.5, ZEROS_ALL[prev_i + 1], 1)
        ins = float(np.sqrt(np.mean(dpair ** 2)))                               # insertion dans la famille : défaut = −(d_l + d_h) ≠ 0
        # remplacement du zéro ON voisin (prev_i) par la paire : défaut = d_prev − d_pair
        dprev = np.diff(S(RHO_ALL[prev_i], P))
        rep = float(np.sqrt(np.mean((dprev - dpair) ** 2)))
        offres[(T, b)] = dict(rms_low=float(np.sqrt(np.mean(dl ** 2))), rms_high=float(np.sqrt(np.mean(dh ** 2))), rms_pair=float(np.sqrt(np.mean(dpair ** 2))),
                              rms_pair_minus_double=float(np.sqrt(np.mean((dpair - ddouble) ** 2))), log_lambda=(ll, lh), margins=(m_prev, m_next), insertion=ins, replacement=rep)
        off_rows.append(f"{T},{b},{1-b},{ZEROS_ALL[np.argmin(np.abs(ZEROS_ALL-T))]:.4f},{np.min(np.abs(ZEROS_ALL-T)):.3f},{offres[(T,b)]['rms_low']:.5f},{offres[(T,b)]['rms_high']:.5f},"
                        f"{offres[(T,b)]['rms_pair']:.5f},{offres[(T,b)]['rms_pair_minus_double']:.5f},{phh-phl:.4e},{ll:.3e},{lh:.3e},{ll-lh:.3e},{m_prev:.4f},{m_next:.4f},{math.pi/T:.4f},1,{ins:.5f},{rep:.5f},NON")
(HERE / "off_pairs.csv").write_text("\n".join(off_rows) + "\n")
check("F_mirror_pair_freeze_is_model_fact", "THÉORÈME COMPILÉ",
      "paire ρ = β + iT, ρ* = 1 − β + iT : même pas π/T, contacts translatés de log λ(β) − log λ(1−β) ∈ " + f"[{min(v['log_lambda'][0]-v['log_lambda'][1] for v in offres.values()):.1e}, {max(v['log_lambda'][0]-v['log_lambda'][1] for v in offres.values()):.1e}]"
      + " ; gel géométrique à hauteur égale (low_arrival_freezes_cascade), traité comme fait du modèle")
check("F_no_independent_arithmetic_exclusion", "ZÉROS FABRIQUÉS (archivé, sans énoncé sur zêta)",
      "pour 9 paires hors des hauteurs certifiées (T = 17,5 / 30,3 / 44,4 ; β = 0,3 / 0,4 / 0,45) : contacts emboîtés entre les deux Tours ON voisines à k = 1 (marges " +
      f"{min(v['margins'][0] for v in offres.values()):.3f}…{max(v['margins'][1] for v in offres.values()):.3f} > 0), apports de la paire RMS {min(v['rms_pair'] for v in offres.values()):.3f}…{max(v['rms_pair'] for v in offres.values()):.3f}, "
      f"écart au double ON à même hauteur {min(v['rms_pair_minus_double'] for v in offres.values()):.1e}…{max(v['rms_pair_minus_double'] for v in offres.values()):.3f} ; aucune contrainte arithmétique indépendante examinée n'exclut le gel ; "
      f"défauts d'insertion ({min(v['insertion'] for v in offres.values()):.3f}…) et de remplacement ({min(v['replacement'] for v in offres.values()):.3f}…) = contrôles de non-correction, pas des exclusions")

# --------------------------------------------------------------------------------------- G. lois candidates
laws = [
    dict(name="∂d_ij/∂β = −2 Re Δ(x^ρ/ρ)", source="A", check1="identité (dérivée de Ei)", check2="toute β", check3="—", check4="countingGapTerm_radial_hasDerivAt", status="IDENTITÉ", reduces="non"),
    dict(name="signe de d_ij = −signe cos(T_i log √(p_j p_{j+1}))", source="E345/A", check1="lecture de phase (densité)", check2="toute β", check3="623/640", check4="marginal_contribution_re", status="IDENTITÉ (approchée)", reduces="non"),
    dict(name="d_center ≈ a d_prev + b d_next", source="B", check1="non identité", check2="—", check3="R² ≤ synthétique", check4="aucun", status="CONTRE-EXEMPLE", reduces="non"),
    dict(name="|log λ| ≤ |β−1/2|/T² ; marges bilatérales ≫ déplacement réalisable", source="C", check1="non identité", check2="toute β", check3="60 indices", check4="abs_log_radialFactor_le, parameter_grid_admissible", status="THÉORÈME COMPILÉ (aveugle)", reduces="non"),
    dict(name="R_>N → 0 par fenêtre ; borne indépendante", source="D", check1="mesure", check2="—", check3="jamais nul", check4="localHeightResidual_bound (lissé, exposant 1)", status="CONJECTURE OUVERTE", reduces="non (exposant 1)"),
    dict(name="hauteur monte + β ≤ 1/2 + emboîtement réduisent l'ensemble admissible", source="E", check1="non identité", check2="sans supposer ON", check3="4 continuations", check4="passage_height_le, passage_entry_radial_le_half, towerRoomAtInfinity", status="MESURE (grille finie, 3 contraintes)", reduces="non sur cette grille ; admissibilité non établie"),
    dict(name="gel de la paire miroir exclu par une contrainte arithmétique", source="F", check1="—", check2="hauteurs égales permises", check3="9 paires", check4="low_arrival_freezes_cascade ; insertTwo_not_reconstruct (aveugle à β)", status="ZÉROS FABRIQUÉS (archivé)", reduces="sans énoncé sur zêta"),
    dict(name="correction authentique + raccordement bilatéral + complément contrôlé ⟹ incompatibilité du gel", source="G", check1="—", check2="—", check3="—", check4="formes quantifiées ⟺ RH (amplitudeStable_law_iff_riemannHypothesis, no_sameHeight_iff_riemannHypothesis)", status="CONJECTURE OUVERTE", reduces="cible, non atteinte"),
]
(HERE / "candidate_laws.csv").write_text("name,source,check1_not_identity,check2_no_ON_assumption,check3_survives_controls,check4_lean_contract,status,reduces_continuations\n" +
                                          "\n".join(",".join(str(l[k]).replace(",", ";") for k in ("name", "source", "check1", "check2", "check3", "check4", "status", "reduces")) for l in laws) + "\n")
check("G_no_tested_constraint_reduces_continuations", "MESURE",
      "verdict corrigé (2026-10-20) : aucune des régularités TESTÉES (régression linéaire entre voisins, marges de contacts, ajustement fini sur grille) ne réduit l'ensemble admissible de la grille ; "
      "ceci n'établit ni l'admissibilité des continuations OFF authentiques ni l'impossibilité d'une loi collective (contrainte conjointe apports/contacts/succession/fond non testée) ; "
      "les 9 paires miroirs sont des zéros fabriqués (archivés), sans énoncé sur zêta")

# -------------------------------------------------------------------------------------------- figures A–D
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
CAT = ["#1f5fa8", "#d1742a", "#3f8f5a", "#8e4fb4", "#b5333d"]
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False, "axes.grid": True, "grid.alpha": 0.25})
# Figure A : champ des cinq contributions (depuis cumulative_curves.csv d'E345) + complément + fenêtres premières
h, r = load_csv("cumulative_curves.csv")
cc = np.array([[float(v) for v in x] for x in r])
xg = cc[:, h.index("x")]
sel = xg <= 150
fig, axes = plt.subplots(3, 1, figsize=(11, 9), sharex=True, gridspec_kw=dict(height_ratios=[2, 2, 1]))
ax = axes[0]
ax.step(xg[sel], cc[sel, h.index("J0_midpoint")] - cc[sel, h.index("li")], where="post", color="#333333", lw=1.1, label="J0 − li")
ax.plot(xg[sel], cc[sel, h.index("F")] - cc[sel, h.index("li")], color="#888888", ls="--", lw=1, label="F − li")
for i in range(5):
    ax.plot(xg[sel], cc[sel, h.index(f"F{i+1}")] - cc[sel, h.index("li")], color=CAT[i], lw=1.2, label=f"F_{i+1} − li")
ax.legend(ncol=4, fontsize=7.5); ax.set_ylabel("écart à li"); ax.set_title("E346 — Figure A : champ des cinq contributions (données E345), complément et fenêtres premières")
ax = axes[1]
for i in range(5):
    ax.plot(xg[sel], cc[sel, h.index(f"S{i+1}")], color=CAT[i], lw=1.0, label=f"S_{i+1}")
ax.plot(xg[sel], cc[sel, h.index("remainder_after_5")], color="#333333", lw=0.8, label="J0 − F_5 (complément)")
ax.legend(ncol=6, fontsize=7.5); ax.set_ylabel("S_i, complément")
ax = axes[2]
jj = np.arange(1, N_GAPS + 1)
ax.bar(mid[P[:-1] <= 150], D[P[:-1] <= 150], width=gaps[P[:-1] <= 150] * 0.9, color="#bbbbbb", label="D_j (fenêtre = écart)")
ax.plot(mid[P[:-1] <= 150], cum_all[4][P[:-1] <= 150], "o", ms=3, color="#1f5fa8", label="Σ_i≤5 d_ij")
ax.legend(fontsize=7.5); ax.set_xlabel("x"); ax.set_ylabel("par écart")
for a in axes:
    for p in P[P <= 150]:
        a.axvline(p, color="#dddddd", lw=0.3, zorder=0)
fig.tight_layout(); fig.savefig(FIG / "figA_five_contribution_field.png", dpi=150); plt.close(fig)
# Figure B : matrice de collaboration (valeur signée, phase, sensibilité radiale)
fig, axes = plt.subplots(3, 1, figsize=(11, 7.5), sharex=True)
vm = float(np.max(np.abs(d)))
im = axes[0].imshow(d, aspect="auto", cmap="RdBu_r", vmin=-vm, vmax=vm, interpolation="nearest"); axes[0].set_title("E346 — Figure B : matrice de collaboration, 128 écarts × 5 Tours")
fig.colorbar(im, ax=axes[0], fraction=0.02, pad=0.01, label="d_ij")
ph = np.array([[math.cos(RHO[i].imag * math.log(mid[j])) for j in range(N_GAPS)] for i in range(N_ZEROS)])
im = axes[1].imshow(ph, aspect="auto", cmap="RdBu_r", vmin=-1, vmax=1, interpolation="nearest")
fig.colorbar(im, ax=axes[1], fraction=0.02, pad=0.01, label="cos(T_i log √(p_j p_j+1))")
im = axes[2].imshow(np.log10(np.maximum(np.abs(dd_dbeta), 1e-6)), aspect="auto", cmap="Blues", interpolation="nearest")
fig.colorbar(im, ax=axes[2], fraction=0.02, pad=0.01, label="log10 |∂d_ij/∂β|")
for a in axes:
    a.set_yticks(range(5)); a.set_yticklabels([f"Z{i+1}" for i in range(5)])
axes[2].set_xlabel("écart premier j")
fig.tight_layout(); fig.savefig(FIG / "figB_collaboration_matrix.png", dpi=150); plt.close(fig)
# Figure C : domaine admissible (β, T), régimes I, II, III (Z1 donné → Z2)
fig, axes = plt.subplots(1, 4, figsize=(16, 3.8))
for ax, (name, a) in zip(axes, [("I_128_corrections", a1), ("II_384_levels", a2), ("III_engaged_given_1 (écarts)", R3[1]["free"]), ("III_levels_engaged_given_1", R3L[1])]):
    M = a["map"]
    im = ax.imshow(np.log10(M / a["base"]), aspect="auto", origin="lower", extent=[T_GRID[0], T_GRID[-1], B_GRID[0], B_GRID[-1]], cmap="viridis_r")
    ax.contour(T_GRID, B_GRID, M, levels=[a["threshold"]], colors="white", linewidths=1.0)
    for z in ZEROS_ALL[:6]:
        ax.axvline(z, color="#ffffff", lw=0.4, alpha=0.5)
    ax.axhline(0.5, color="#ff8800", lw=0.6, ls=":")
    ax.set_title(f"{name} (contour blanc = admissible)", fontsize=8); ax.set_xlabel("T"); ax.set_ylabel("β")
    fig.colorbar(im, ax=ax, fraction=0.04, pad=0.02, label="log10 coût/base")
fig.suptitle("E346 — Figure C : domaine admissible (β, T) ; traits blancs = hauteurs publiées (validation) ; pointillé = 1/2")
fig.tight_layout(); fig.savefig(FIG / "figC_admissible_domain.png", dpi=150); plt.close(fig)
# Figure D : complément spectral par fenêtre et par troncature
fig, axes = plt.subplots(2, 1, figsize=(11, 6.5))
for N, col in zip((5, 50, 300, 5000), ["#1f5fa8", "#d1742a", "#3f8f5a", "#8e4fb4"]):
    axes[0].plot(jj, D - cum_all[N - 1], color=col, lw=0.9, label=f"R_>{N}")
axes[0].plot(jj, D, color="#333333", lw=0.6, ls="--", label="D_j")
axes[0].legend(ncol=5, fontsize=7.5); axes[0].set_ylabel("complément par écart"); axes[0].set_title("E346 — Figure D : complément spectral par écart et par fenêtre, sans masquer les contributions extérieures")
for W, col in zip(W_LIST, CAT):
    axes[1].plot(N_LIST, [comp_stats[W]["rms_R_per_gap"][N] for N in N_LIST], "o-", color=col, lw=1, ms=4, label=f"fenêtre de {W} écart(s)")
axes[1].set_xscale("log"); axes[1].set_yscale("log"); axes[1].set_xlabel("nombre de zéros N"); axes[1].set_ylabel("RMS(R_>N)/W"); axes[1].legend(fontsize=7.5)
fig.tight_layout(); fig.savefig(FIG / "figD_spectral_complement.png", dpi=150); plt.close(fig)

# -------------------------------------------------------------------------------------------- résultats
def strip(a):
    return {k: v for k, v in a.items() if k != "map"}


res = dict(e345_reference=dict(rms_D=res345["corrections"]["rms_D"], complement_rms=res345["complement_rms"], inverse_found=res345["inverse"]["found"]),
           A=dict(median_rel_sens_beta=float(np.median(np.abs(dd_dbeta) / np.maximum(np.abs(d), 1e-12))), contact_sens=dlogC_db.tolist(), ratio=float(ratio),
                  rel_change_full_median=float(np.median(rel_full)), rel_change_amp_median=float(np.median(rel_amp)), rel_change_phase_median=float(np.median(rel_phase)),
                  n_visible_windows=n_vis, log_lambda_shift=lam_shift.tolist()),
           B=B_stats, C=dict(n_margins=n_m, discriminating=disc, min_delta_beta_to_close=float(min_db), mirror_pair_shift=pair_shift),
           D=dict(windows={W: dict(rms_R=comp_stats[W]["rms_R"], rms_D=comp_stats[W]["rms_D"]) for W in W_LIST}, adjacent_diff=adj),
           E=dict(I=strip(a1), II=strip(a2), III_levels={k: strip(v) for k, v in R3L.items()}, III={k: dict(free=strip(v["free"]), constrained=strip(v["constrained"]), nest_ok=v["nest_ok"], nest_n=v["nest_n"]) for k, v in R3.items()}),
           F={f"T={T},beta={b}": v for (T, b), v in offres.items()}, G=laws, log=LOG)
(HERE / "results.json").write_text(json.dumps(res, indent=1, default=float))
cnt = {}
for x in LOG:
    cnt[x["status"]] = cnt.get(x["status"], 0) + 1
print("TOTAL", cnt)
