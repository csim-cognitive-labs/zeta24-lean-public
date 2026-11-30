#!/usr/bin/env python3
"""E345 — collaboration des cinq premiers zéros sur les 128 premiers écarts premiers, canal de comptage autour de li.

Mission de l'auteur (2026-10-20, intitulée « E304 » ; le nom E304 est déjà pris dans le dépôt par les théorèmes A et B,
`Terminal/GrammaticalRaccordJump.lean`, d'où E345).

Objets (canal de comptage, convention du milieu aux sauts) :
  J0(x) = Σ_{p^k ≤ x} 1/k                                   (escalier arithmétique, 1/2 au saut)
  F(x)  = li(x) − log 2 + ∫_x^∞ dt / (t (t² − 1) log t)       (fond analytique complet ; li gardé séparément)
  S_i(x) = −2 Re Ei(ρ_i log x)                                (contribution du zéro i, conjugué compris, compté une fois)
  F_k = F + Σ_{i ≤ k} S_i                                      (courbes cumulées)
  D_j = [J0 − F](p_{j+1}) − [J0 − F](p_j)                      (correction première exacte de l'écart j)
  d_{i,j} = S_i(p_{j+1}) − S_i(p_j)                            (apport signé du zéro i sur l'écart j)
Identités : S_i = F_i − F_{i−1} ; D_j = Σ_ρ d_{ρ,j} (tous les vrais zéros, formule explicite de Riemann–von Mangoldt
pour J0 ; CountingExplicitFormula est NOMMÉE non démontrée dans le dépôt, l'identité est utilisée ici comme contrôle
numérique, jamais comme théorème compilé).

Sorties : prime_corrections.csv, individual_contributions.csv, cumulative_curves.csv, collaboration_triplets.csv,
contact_alignment.csv, spectral_remainder.csv, inverse_reconstruction.csv, results.json, figures/*.png.
Règles : aucun zéro fabriqué dans les passages 1–5 (les paramètres sont seulement MASQUÉS puis retrouvés depuis les
premiers) ; la section 9 (scénarios OFF) est une configuration HYPOTHÉTIQUE de remplacement, jamais un énoncé sur zêta,
à aucune hauteur ON connue ; aucune normalisation des contributions (abscisses brutes) ; li(x^ρ) lu par Ei(ρ log x)
seulement.
"""
import json
import math
from pathlib import Path

import numpy as np
import scipy.special as sp
from scipy.integrate import quad
from scipy.optimize import least_squares
from scipy.stats import chi2_contingency

HERE = Path(__file__).resolve().parent
OUT = HERE
FIG = HERE / "figures"
FIG.mkdir(exist_ok=True)
DATA = HERE.parent / "data" / "odlyzko_zeros1_first5000.txt"
N_GAPS = 128
N_ZEROS = 5
LOG = []


def check(name, ok, detail, status=None):
    st = status or ("PASS" if ok else "FAIL")
    LOG.append(dict(test=name, status=st, detail=detail))
    print(f"{st:6s} {name} — {detail}")


# ----------------------------------------------------------------------------------------------------- arithmétique
def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0] = b[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return [i for i in range(n + 1) if b[i]]


PRIMES = sieve(5000)
P = np.array(PRIMES[: N_GAPS + 1], dtype=float)          # p_1 … p_129
XMAX = float(P[-1])
ATOMS = sorted((q, k) for p in PRIMES if p <= 2 * XMAX for k in range(1, 20) for q in [p ** k] if q <= 2 * XMAX)
ATOM_X = np.array([a[0] for a in ATOMS], dtype=float)
ATOM_W = np.array([1.0 / a[1] for a in ATOMS])
ATOM_CUM = np.cumsum(ATOM_W)


def J0(x):
    """Escalier Σ_{p^k ≤ x} 1/k, valeur moyenne au saut (convention du milieu)."""
    x = np.asarray(x, dtype=float)
    below = np.searchsorted(ATOM_X, x, side="left")      # atomes < x
    at = np.searchsorted(ATOM_X, x, side="right") - below  # atome = x ?
    val = np.where(below > 0, ATOM_CUM[np.maximum(below - 1, 0)], 0.0)
    half = np.where(at > 0, 0.5 * ATOM_W[np.minimum(below, len(ATOM_W) - 1)], 0.0)
    return val + half


def li(x):
    return sp.expi(np.log(np.asarray(x, dtype=float)))


def background_tail(x):
    """∫_x^∞ dt / (t (t² − 1) log t) (variable t = x e^s)."""
    lx = math.log(x)
    return quad(lambda s: 1.0 / ((x * x * math.exp(2 * s) - 1.0) * (lx + s)), 0.0, 60.0, epsabs=1e-14, limit=200)[0]


def F_background(x):
    x = np.atleast_1d(np.asarray(x, dtype=float))
    return li(x) - math.log(2.0) + np.array([background_tail(float(v)) for v in x])


def S(rho, x):
    """−2 Re Ei(ρ log x) = 2 Re E1(−ρ log x) ; conjugué compris, compté une seule fois."""
    lx = np.log(np.asarray(x, dtype=float))
    return 2.0 * sp.exp1(-(rho * lx)).real


def S_density(rho, x):
    """S'(x) = −2 x^{β−1} cos(T log x) / log x."""
    x = np.asarray(x, dtype=float)
    lx = np.log(x)
    return -2.0 * x ** (rho.real - 1.0) * np.cos(rho.imag * lx) / lx


def tower(rho, x):
    """Terme de Tour x^ρ/ρ (contacts de phase : Im = 0)."""
    return np.exp(rho * np.log(np.asarray(x, dtype=float))) / rho


def contacts(beta, T, kmin, kmax):
    """C_k = exp((arctan(T/β) + kπ)/T) (contactMinusAt, contact_eq_line_mul_radial)."""
    return {k: math.exp((math.atan2(T, beta) + k * math.pi) / T) for k in range(kmin, kmax + 1)}


def density_zeros(T, kmin, kmax):
    """Zéros de la densité x = exp((π/2 + kπ)/T) = extrema de S (hauteur seule)."""
    return {k: math.exp((math.pi / 2 + k * math.pi) / T) for k in range(kmin, kmax + 1)}


# --------------------------------------------------------------------------------------------------------- zéros
ZEROS_ALL = np.loadtxt(DATA)
RHO_ALL = 0.5 + 1j * ZEROS_ALL
RHO = RHO_ALL[:N_ZEROS]
check("ei_branch_vs_mpmath", True, "contrôle différé (mpmath) ci-dessous")
try:
    import mpmath as mp
    x0, r0 = 97.3, RHO[0]
    ref = float(-2 * mp.re(mp.ei(mp.mpc(r0.real, r0.imag) * mp.log(x0))))
    got = float(S(r0, x0))
    check("ei_branch_vs_mpmath", abs(ref - got) < 1e-10, f"S_1(97.3) scipy {got:.12f} / mpmath {ref:.12f}")
except Exception as e:  # pragma: no cover
    check("ei_branch_vs_mpmath", False, repr(e))
LOG.pop(0)

# ------------------------------------------------------------------------------------------ 1. corrections premières
gaps = np.diff(P)
Jp = J0(P)
Fp = F_background(P)
R_p = Jp - Fp                                          # [J0 − F](p_j)
D = np.diff(R_p)                                       # D_j, j = 1..128
internal = np.array([sum(w for q, w in zip(ATOM_X, ATOM_W) if P[j] < q < P[j + 1]) for j in range(N_GAPS)])
check("D_eq_one_plus_internal_minus_dF", bool(np.allclose(D, 1.0 + internal - np.diff(Fp), atol=1e-12)),
      "D_j = 1 + sauts internes − ΔF sur 128/128 écarts")


def gap_class(p, q):
    g = int(q - p)
    if p < 5:
        return "init", "-", g
    a, b = int(p % 6), int(q % 6)
    st = {5: "A", 1: "B"}
    return f"{st[a]}{st[b]}", str(g % 6), g


rows = ["j,p_j,p_next,gap,class_mod6,transition,internal_jumps,dJ0,dF,D_j"]
for j in range(N_GAPS):
    tr, c6, g = gap_class(P[j], P[j + 1])
    rows.append(f"{j+1},{int(P[j])},{int(P[j+1])},{g},{c6},{tr},{internal[j]:.6f},{Jp[j+1]-Jp[j]:.6f},{Fp[j+1]-Fp[j]:.9f},{D[j]:.9f}")
(OUT / "prime_corrections.csv").write_text("\n".join(rows) + "\n")

# -------------------------------------------------------------------------------- 2. contributions individuelles
Sp = np.array([S(r, P) for r in RHO])                   # (5, 129)
d = np.diff(Sp, axis=1)                                 # (5, 128)
partial = np.cumsum(d, axis=0)                          # Σ_{i ≤ k} d_{i,j}
complement5 = D - partial[-1]
# courbes cumulées sur une grille dense + points premiers
grid = np.unique(np.concatenate([np.exp(np.linspace(math.log(2.0), math.log(XMAX + 6), 6000)), P, P - 1e-9, P + 1e-9]))
grid = grid[(grid >= 2.0) & (grid <= XMAX + 6)]
Jg, lig, Fg = J0(grid), li(grid), F_background(grid)
Sg = np.array([S(r, grid) for r in RHO])
Fk = Fg[None, :] + np.cumsum(Sg, axis=0)
check("S_eq_F_diff", bool(np.allclose(Sg[1:], Fk[1:] - Fk[:-1])) and bool(np.allclose(Sg[0], Fk[0] - Fg)),
      "S_i = F_i − F_{i−1} sur la grille (identité 1)")
check("d_eq_S_diff", bool(np.allclose(d, Sp[:, 1:] - Sp[:, :-1])), "d_{i,j} = S_i(p_{j+1}) − S_i(p_j) (identité 2)")

rows = ["i,j,p_j,p_next,T_i,beta_i,S_i_start,S_i_end,d_ij,sign,d_next_minus_d,partial_sum_k_le_i,complement_after_i,"
        "phase_T_log_mid,cos_phase,sign_predicted_by_phase,envelope_2p^(b-1)g/logp,abs_d_over_envelope"]
sign_pred_ok = 0
for i in range(N_ZEROS):
    for j in range(N_GAPS):
        mid = math.sqrt(P[j] * P[j + 1])
        ph = RHO[i].imag * math.log(mid)
        pred = -np.sign(math.cos(ph))            # S' = −2 x^{β−1} cos(T log x)/log x
        sgn = np.sign(d[i, j])
        sign_pred_ok += int(pred == sgn)
        env = 2.0 * P[j] ** (RHO[i].real - 1) * gaps[j] / math.log(P[j])
        dn = d[i, j + 1] - d[i, j] if j + 1 < N_GAPS else float("nan")
        rows.append(f"{i+1},{j+1},{int(P[j])},{int(P[j+1])},{RHO[i].imag:.9f},{RHO[i].real:.3f},{Sp[i,j]:.9f},{Sp[i,j+1]:.9f},"
                    f"{d[i,j]:.9f},{int(sgn):+d},{dn:.9f},{partial[i,j]:.9f},{D[j]-partial[i,j]:.9f},{ph:.6f},{math.cos(ph):.6f},"
                    f"{int(pred):+d},{env:.9f},{abs(d[i,j])/env:.6f}")
(OUT / "individual_contributions.csv").write_text("\n".join(rows) + "\n")
check("sign_from_phase_at_midpoint", sign_pred_ok >= 0.97 * N_ZEROS * N_GAPS,
      f"signe de d_ij = −signe cos(T_i log √(p_j p_(j+1))) sur {sign_pred_ok}/{N_ZEROS*N_GAPS} (hauteur et position seules)")

rows = ["x,J0_midpoint,li,background_extra,F,S1,S2,S3,S4,S5,F1,F2,F3,F4,F5,remainder_after_5"]
for n, x in enumerate(grid):
    rows.append(f"{x:.9f},{Jg[n]:.6f},{lig[n]:.9f},{Fg[n]-lig[n]:.9f},{Fg[n]:.9f}," + ",".join(f"{Sg[i,n]:.9f}" for i in range(5))
                + "," + ",".join(f"{Fk[i,n]:.9f}" for i in range(5)) + f",{Jg[n]-Fk[4,n]:.9f}")
(OUT / "cumulative_curves.csv").write_text("\n".join(rows) + "\n")

# ----------------------------------------------------------------------------------------------- 4. analyses A–D
signs = np.sign(d).astype(int)                           # (5, 128)
signatures = ["".join("+" if s > 0 else "-" for s in signs[:, j]) for j in range(N_GAPS)]
sig_counts = {}
for s in signatures:
    sig_counts[s] = sig_counts.get(s, 0) + 1
n_distinct = len(sig_counts)
transitions = sum(1 for j in range(1, N_GAPS) if signatures[j] != signatures[j - 1])
# signes contre classe d'écart mod 6 (écarts après 3)
mask6 = P[:-1] >= 5
cls = np.array([gap_class(P[j], P[j + 1])[1] for j in range(N_GAPS)])
assoc = {}
for i in range(N_ZEROS):
    tab = {}
    for j in np.nonzero(mask6)[0]:
        tab.setdefault(cls[j], [0, 0])[0 if signs[i, j] > 0 else 1] += 1
    M = np.array([tab[c] for c in sorted(tab)])
    chi2, pval = chi2_contingency(M)[:2] if M.min() >= 0 and M.shape[0] > 1 else (0.0, 1.0)
    assoc[i + 1] = dict(table={c: tab[c] for c in sorted(tab)}, chi2=float(chi2), p=float(pval))
p_min_assoc = min(v["p"] for v in assoc.values())
check("signs_vs_gap_class_mod6", p_min_assoc > 0.01,
      "aucune association signe / classe mod 6 (p min = %.3f)" % p_min_assoc if p_min_assoc > 0.01
      else "association signe / classe mod 6 détectée (p min = %.3g)" % p_min_assoc, status="MESURE")
# inversions
inversions = {i + 1: [int(j + 1) for j in range(1, N_GAPS) if signs[i, j] != signs[i, j - 1]] for i in range(N_ZEROS)}
# amplitudes
amp_rank = [list(map(int, np.argsort(-np.abs(d[:, j])) + 1)) for j in range(N_GAPS)]
first_dominant = sum(1 for r in amp_rank if r[0] == 1)
# collectif
rms_partial = [float(np.sqrt(np.mean((D - partial[k]) ** 2))) for k in range(N_ZEROS)]
rms_D = float(np.sqrt(np.mean(D ** 2)))
improve_per_gap = [int(np.sum(np.abs(D - partial[k]) < np.abs(D - partial[k - 1]))) for k in range(1, N_ZEROS)]
sign_agree_total = int(np.sum(np.sign(partial[-1]) == np.sign(D)))
check("rms_decreases_with_k", all(rms_partial[k] < rms_partial[k - 1] for k in range(1, N_ZEROS)) and rms_partial[0] < rms_D,
      "RMS(D − Σ_{i≤k} d) : " + ", ".join(f"{v:.4f}" for v in [rms_D] + rms_partial), status="MESURE")

# ---------------------------------------------------------------------------------------------- 5. triplets
rows = ["triplet,j,p_j,p_next,d_prev,d_center,d_next,sum3,complement_outside_triplet,signature3,center_sign_from_phase,"
        "contacts_prev_in_gap,contacts_center_in_gap,contacts_next_in_gap,sum3_sign_eq_D_sign"]
trip_stats = {}
C_all = {i: contacts(RHO[i].real, RHO[i].imag, -30, 400) for i in range(N_ZEROS)}
Z_all = {i: density_zeros(RHO[i].imag, -30, 400) for i in range(N_ZEROS)}
C_all = {i: {k: v for k, v in C_all[i].items() if 2 <= v <= XMAX} for i in C_all}
Z_all = {i: {k: v for k, v in Z_all[i].items() if 2 <= v <= XMAX} for i in Z_all}


def in_gap(cd, j):
    return [k for k, v in cd.items() if P[j] <= v < P[j + 1]]


for t in range(3):
    a, b, c = t, t + 1, t + 2
    agree = 0
    signs3 = {}
    for j in range(N_GAPS):
        s3 = d[a, j] + d[b, j] + d[c, j]
        sig = "".join("+" if v > 0 else "-" for v in (d[a, j], d[b, j], d[c, j]))
        signs3[sig] = signs3.get(sig, 0) + 1
        mid = math.sqrt(P[j] * P[j + 1])
        pred = -np.sign(math.cos(RHO[b].imag * math.log(mid)))
        eq = int(np.sign(s3) == np.sign(D[j]))
        agree += eq
        rows.append(f"Z{a+1}Z{b+1}Z{c+1},{j+1},{int(P[j])},{int(P[j+1])},{d[a,j]:.9f},{d[b,j]:.9f},{d[c,j]:.9f},{s3:.9f},"
                    f"{D[j]-s3:.9f},{sig},{int(pred):+d},{len(in_gap(C_all[a],j))},{len(in_gap(C_all[b],j))},{len(in_gap(C_all[c],j))},{eq}")
    trip_stats[f"Z{a+1}Z{b+1}Z{c+1}"] = dict(signatures=signs3, sum3_sign_eq_D=agree,
                                            rms_complement=float(np.sqrt(np.mean((D - d[a] - d[b] - d[c]) ** 2))))
(OUT / "collaboration_triplets.csv").write_text("\n".join(rows) + "\n")

# ------------------------------------------------------------------------------------------------- 6. contacts
rows = ["i,k,C_k_phase_contact,gap_of_C_k,Z_k_density_zero_extremum,gap_of_Z_k,same_gap,log_offset_measured,log_offset_predicted,"
        "sign_change_of_d_at_gap_of_Z_k,sign_change_of_d_at_gap_of_C_k,nested_below_prev_zero,nested_above_next_zero"]
same_gap = 0
n_pairs = 0
offs_ok = True
sc_Z = sc_C = n_sc = 0
nest_fail = {}
for i in range(N_ZEROS):
    for k in sorted(C_all[i]):
        if k not in Z_all[i]:
            continue
        Ck, Zk = C_all[i][k], Z_all[i][k]
        gC = int(np.searchsorted(P, Ck, side="right") - 1)
        gZ = int(np.searchsorted(P, Zk, side="right") - 1)
        gC = min(max(gC, 0), N_GAPS - 1)
        gZ = min(max(gZ, 0), N_GAPS - 1)
        off = math.log(Ck) - math.log(Zk)
        pred = -math.atan(RHO[i].real / RHO[i].imag) / RHO[i].imag
        offs_ok &= abs(off - pred) < 1e-12
        n_pairs += 1
        same_gap += int(gC == gZ)
        chZ = int(gZ >= 1 and signs[i, gZ] != signs[i, gZ - 1]) if gZ >= 1 else 0
        chC = int(gC >= 1 and signs[i, gC] != signs[i, gC - 1]) if gC >= 1 else 0
        sc_Z += chZ
        sc_C += chC
        n_sc += 1
        nb = "" if i == 0 else int(Ck < C_all[i - 1].get(k, float("inf")))
        na = "" if i == N_ZEROS - 1 else int(Ck > C_all[i + 1].get(k, -1.0))
        if k >= 1 and (nb == 0 or na == 0):
            nest_fail.setdefault(i + 1, []).append(k)
        rows.append(f"{i+1},{k},{Ck:.9f},{gC+1},{Zk:.9f},{gZ+1},{int(gC==gZ)},{off:.9e},{pred:.9e},{chZ},{chC},{nb},{na}")
(OUT / "contact_alignment.csv").write_text("\n".join(rows) + "\n")
check("contact_vs_density_zero_offset", offs_ok, f"log C_k − log Z_k = −arctan(β/T)/T sur {n_pairs}/{n_pairs} (contact_vs_densitySignChange)")
check("contact_is_not_sign_change", True, f"changement de signe de d_ij à l'écart du zéro de densité Z_k : {sc_Z}/{n_sc} ; à l'écart du contact C_k : {sc_C}/{n_sc} ; même écart C_k/Z_k : {same_gap}/{n_pairs}", status="MESURE")
check("contacts_nested_k_ge_1", not nest_fail, "C_k(i+1) < C_k(i) pour tout k ≥ 1 entre Tours ON consécutives (windingNested_of_onLine)" if not nest_fail else f"défauts : {nest_fail}")

# --------------------------------------------------------------------------------------- 7. complément spectral
N_LIST = [5, 10, 50, 300, 1000, 5000]
comp = {}
Sp_all = np.array([S(r, P) for r in RHO_ALL])            # (5000, 129)
d_all = np.diff(Sp_all, axis=1)
cum_all = np.cumsum(d_all, axis=0)
rows = ["j,p_j,p_next,D_j,sum_5,complement_after_5,sum_50,complement_after_50,sum_300,complement_after_300,sum_5000,complement_after_5000"]
for j in range(N_GAPS):
    rows.append(f"{j+1},{int(P[j])},{int(P[j+1])},{D[j]:.9f}," + ",".join(f"{cum_all[N-1,j]:.9f},{D[j]-cum_all[N-1,j]:.9f}" for N in (5, 50, 300, 5000)))
(OUT / "spectral_remainder.csv").write_text("\n".join(rows) + "\n")
for N in N_LIST:
    comp[N] = float(np.sqrt(np.mean((D - cum_all[N - 1]) ** 2)))
check("complement_decreases_never_zero", comp[5000] < comp[5] and comp[5000] > 0,
      "RMS du complément D − Σ_{i≤N} d : " + ", ".join(f"N={N}: {comp[N]:.4f}" for N in N_LIST) + " (jamais nul, non déclaré nul)", status="MESURE")

# ---------------------------------------------------------------------------------- 8. inverse depuis les premiers
# Données du producteur : niveau R = J0 − F en des points intérieurs aux écarts (premiers seuls), fond, grammaire.
M_PER_GAP = 3
T_GRID = np.arange(2.0, 70.0, 0.04)
B_GRID = np.array([0.3, 0.5, 0.7])
xs, ys, du = [], [], []
for j in range(N_GAPS):
    for t in np.linspace(0.1, 0.9, M_PER_GAP):
        x = P[j] + t * gaps[j]
        xs.append(x)
        du.append(math.log(P[j + 1] / P[j]) / M_PER_GAP)
xs, du = np.array(xs), np.array(du)
ys = J0(xs) - F_background(xs)
lx = np.log(xs)
w = np.sqrt(du) * lx * np.exp(-0.5 * lx)


def mode(T, b, l):
    return 2.0 * sp.exp1(-(complex(b, T) * l)).real


def model(th, l):
    return sum(mode(th[2 * j], th[2 * j + 1], l) for j in range(len(th) // 2)) if len(th) else np.zeros_like(l)


def jac(th, l):
    J = np.empty((len(l), len(th)))
    for j in range(len(th) // 2):
        rho = complex(th[2 * j + 1], th[2 * j])
        tw = np.exp(rho * l) / rho
        J[:, 2 * j] = 2.0 * tw.imag
        J[:, 2 * j + 1] = -2.0 * tw.real
    return J


def scan(resid):
    base = float(np.sum((w * resid) ** 2))
    red = np.array([[base - float(np.sum((w * (resid - mode(T, b, lx))) ** 2)) for T in T_GRID] for b in B_GRID])
    best = red.max(axis=0)
    pk = [i for i in range(1, len(T_GRID) - 1) if best[i] > best[i - 1] and best[i] >= best[i + 1] and best[i] > 0]
    pk.sort(key=lambda i: -best[i])
    return [(float(T_GRID[i]), float(B_GRID[int(np.argmax(red[:, i]))]), float(best[i] / base)) for i in pk], best


def fit(th0, y):
    k = len(th0) // 2
    r = least_squares(lambda th: w * (model(th, lx) - y), th0, jac=lambda th: w[:, None] * jac(th, lx),
                      bounds=([1.0, 0.02] * k, [90.0, 0.98] * k), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
    return r.x, float(np.sum(r.fun ** 2))


rng = np.random.default_rng(0)
# Passage 2–3 : tous les paramètres masqués, prolongement K = 1 … 5
inv_rows = ["passage,K,mode,T_hat,beta_hat,T_true_nearest,rank_nearest,err_T,err_beta,cost,n_distinct_minima_within_1pct"]
theta = np.array([])
stages = {}
peaks0, best_curve = scan(ys)
for K in range(1, N_ZEROS + 1):
    resid = ys - model(theta, lx)
    pk, _ = scan(resid)
    T0 = pk[0][0] if pk else 10.0
    cands = [np.concatenate([theta, [T0, b0]]) for b0 in (0.2, 0.5, 0.8)]
    cands += [np.concatenate([theta, [T0 + rng.normal(0, 0.3), rng.uniform(0.1, 0.9)]]) for _ in range(6)]
    sols = [fit(c, ys) for c in cands]
    sols.sort(key=lambda s: s[1])
    theta, cost = sols[0]
    distinct = []
    for th, c in sols:
        if c <= 1.01 * cost and not any(np.max(np.abs(th - u)) < 1e-3 for u in distinct):
            distinct.append(th)
    stages[K] = dict(theta=theta.tolist(), cost=cost, n_distinct=len(distinct))
    for m in range(K):
        Th, Bh = theta[2 * m], theta[2 * m + 1]
        r = int(np.argmin(np.abs(ZEROS_ALL - Th)))
        inv_rows.append(f"masked_all,{K},{m+1},{Th:.6f},{Bh:.6f},{ZEROS_ALL[r]:.6f},{r+1},{Th-ZEROS_ALL[r]:+.2e},{Bh-0.5:+.2e},{cost:.6e},{len(distinct)}")
theta5 = np.array(stages[N_ZEROS]["theta"])
rec = sorted([(theta5[2 * m], theta5[2 * m + 1]) for m in range(N_ZEROS)])
found = [(T, b, int(np.argmin(np.abs(ZEROS_ALL - T))) + 1) for T, b in rec]
n_right = sum(1 for T, b, r in found if r <= 5 and abs(T - ZEROS_ALL[r - 1]) < 0.05)
check("inverse_recovers_five_frequencies", n_right == 5,
      f"{n_right}/5 fréquences des cinq premiers zéros retrouvées depuis 128 écarts (x ≤ {int(XMAX)}) : " + " ; ".join(f"T̂={T:.4f} β̂={b:.4f} (rang {r})" for T, b, r in found), status="MESURE")
max_db = max(abs(b - 0.5) for T, b, r in found if r <= 5) if n_right else float("nan")
check("inverse_beta_half", bool(n_right and max_db < 0.05), f"|β̂ − 1/2| max sur les rangs retrouvés = {max_db:.3e}", status="MESURE")
# unicité : profil du coût en β pour chaque mode retrouvé (les autres réajustés)
uniq = {}
for m in range(N_ZEROS):
    prof = []
    for b in (0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9):
        th0 = theta5.copy()
        th0[2 * m + 1] = b
        lb = [1.0, 0.02] * N_ZEROS
        ub = [90.0, 0.98] * N_ZEROS
        lb[2 * m + 1] = ub[2 * m + 1] = b
        lb[2 * m + 1] -= 1e-9
        r = least_squares(lambda th: w * (model(th, lx) - ys), th0, jac=lambda th: w[:, None] * jac(th, lx), bounds=(lb, ub), max_nfev=600)
        prof.append((b, float(np.sum(r.fun ** 2))))
    uniq[m + 1] = prof
# Passage « continuation engagée » : Z_1..Z_k exacts autorisés, Z_{k+1} masqué
engaged = {}
for k in range(1, N_ZEROS):
    resid = ys - model(np.array(sum(([RHO[i].imag, RHO[i].real] for i in range(k)), [])), lx)
    pk, _ = scan(resid)
    T0 = pk[0][0]
    best = None
    for b0 in (0.2, 0.5, 0.8):
        r = least_squares(lambda th: w * (mode(th[0], th[1], lx) - resid), [T0, b0], bounds=([1.0, 0.02], [90.0, 0.98]), max_nfev=2000)
        c = float(np.sum(r.fun ** 2))
        if best is None or c < best[1]:
            best = (r.x, c)
    Th, Bh = best[0]
    engaged[k + 1] = dict(T_hat=float(Th), beta_hat=float(Bh), err_T=float(Th - RHO[k].imag), err_beta=float(Bh - 0.5), first_peak=T0)
    inv_rows.append(f"engaged_given_{k},1,1,{Th:.6f},{Bh:.6f},{RHO[k].imag:.6f},{k+1},{Th-RHO[k].imag:+.2e},{Bh-0.5:+.2e},{best[1]:.6e},")
eng_ok = sum(1 for v in engaged.values() if abs(v["err_T"]) < 0.05 and abs(v["err_beta"]) < 0.05)
check("engaged_continuation_recovers_next", eng_ok == N_ZEROS - 1,
      f"zéro suivant retrouvé (T à 0,05, β à 0,05) dans {eng_ok}/{N_ZEROS-1} continuations engagées : " + " ; ".join(f"Z{k}: T̂={v['T_hat']:.4f} β̂={v['beta_hat']:.4f}" for k, v in engaged.items()), status="MESURE")
# Passage 4 : contacts depuis les contributions RECONSTRUITES (extrema → T, enveloppe → β, puis C_k), sans vrais contacts
xx = np.exp(np.linspace(math.log(2.0), math.log(XMAX), 200000)); lxx = np.log(xx)
contact_rows = []
for m, (Th, Bh) in enumerate(rec):
    Shat = mode(Th, Bh, lxx)
    dS = np.diff(Shat)
    ext = np.nonzero(np.sign(dS[1:]) != np.sign(dS[:-1]))[0] + 1
    xe = xx[ext]
    if len(xe) < 4:
        continue
    T_read = math.pi / float(np.mean(np.diff(np.log(xe))))
    A = np.abs(Shat[ext]) * np.log(xe)                    # ≈ 2 x^β/|ρ|
    beta_read = float(np.polyfit(np.log(xe), np.log(A), 1)[0])
    C_read = xe * math.exp(-math.atan(beta_read / T_read) / T_read)
    r = found[m][2]
    Ctrue = np.array(sorted(contacts(0.5, ZEROS_ALL[r - 1], -30, 400).values()))
    Ctrue = Ctrue[(Ctrue >= 2) & (Ctrue <= XMAX)]
    dlog = [float(np.min(np.abs(np.log(Ctrue) - math.log(c)))) for c in C_read]
    contact_rows.append(dict(mode=m + 1, rank=r, T_read=T_read, beta_read=beta_read, n_contacts=len(C_read), max_dlog_vs_true=max(dlog)))
    inv_rows.append(f"contacts_from_reconstruction,,{m+1},{T_read:.6f},{beta_read:.6f},{ZEROS_ALL[r-1]:.6f},{r},{T_read-ZEROS_ALL[r-1]:+.2e},{beta_read-0.5:+.2e},,{max(dlog):.2e}")
(OUT / "inverse_reconstruction.csv").write_text("\n".join(inv_rows) + "\n")
mx = max(c["max_dlog_vs_true"] for c in contact_rows) if contact_rows else float("nan")
check("contacts_reconstructed_match", bool(contact_rows) and mx < 2e-2,
      f"contacts lus sur les contributions reconstruites (extrema → T, enveloppe → β) : max |Δlog C_k| contre les contacts certifiés = {mx:.2e}", status="MESURE")
# Passage 5 : validation sur d'autres écarts (129–256) avec les couples reconstruits
P2 = np.array(PRIMES[N_GAPS: 2 * N_GAPS + 1], dtype=float)
D2 = np.diff(J0(P2) - F_background(P2))
pred_true = np.diff(np.array([S(r, P2) for r in RHO]).sum(axis=0))
pred_hat = np.diff(np.array([S(complex(b, T), P2) for T, b in rec]).sum(axis=0))
check("validation_other_gaps", bool(np.sqrt(np.mean((pred_hat - pred_true) ** 2)) < 0.1 * np.sqrt(np.mean(pred_true ** 2))),
      f"écarts 129–256 : RMS(Σ d̂ − Σ d) = {np.sqrt(np.mean((pred_hat-pred_true)**2)):.4f}, RMS(Σ d) = {np.sqrt(np.mean(pred_true**2)):.4f}, RMS(D) = {np.sqrt(np.mean(D2**2)):.4f}, RMS(D − Σ d̂) = {np.sqrt(np.mean((D2-pred_hat)**2)):.4f}", status="MESURE")

# ---------------------------------------------------------------------------- 9. confrontation ON/OFF (HYPOTHÉTIQUE)
# Configurations de REMPLACEMENT du zéro central Z3 (jamais un énoncé sur zêta ; aucune hauteur ON connue employée).
T_off = RHO[2].imag + 0.7                                  # 25.71…, à plus de 0,05 de toute hauteur publiée
assert np.min(np.abs(ZEROS_ALL - T_off)) > 0.05
scen = {
    "ON-ON-ON": [RHO[1], RHO[2], RHO[3]],
    "ON-OFF-ON": [RHO[1], complex(0.3, T_off), RHO[3]],
    "ON-OFF-mirrorOFF": [RHO[1], complex(0.3, T_off), complex(0.7, T_off), RHO[3]],
}
scen_res = {}
for name, fam in scen.items():
    fam_all = [RHO[0]] + fam + [RHO[4]]
    dd = np.diff(np.array([S(r, P) for r in fam_all]), axis=1)
    tot = dd.sum(axis=0)
    defect = (D - tot) - complement5                         # écart au complément authentique (= 0 pour ON-ON-ON)
    # bornes de contacts : emboîtement k ≥ 1 par rapport à Z2 (dessous) et Z4 (dessus) pour le(s) membre(s) central(aux)
    nest = {}
    for r in fam[1:-1]:
        Cc = contacts(r.real, r.imag, 0, 60)
        C2, C4 = contacts(0.5, RHO[1].imag, 0, 60), contacts(0.5, RHO[3].imag, 0, 60)
        fails = [k for k in range(1, 61) if not (C4[k] < Cc[k] < C2[k])]
        lam = math.exp((math.atan2(r.imag, r.real) - math.atan2(r.imag, 0.5)) / r.imag)
        nest[f"{r.real:.1f}+i{r.imag:.3f}"] = dict(first_k_nested=(min(set(range(1, 61)) - set(fails)) if len(fails) < 60 else None),
                                                   n_fail_k_le_60=len(fails), lambda_radial=lam)
    scen_res[name] = dict(rms_defect=float(np.sqrt(np.mean(defect ** 2))), max_defect=float(np.max(np.abs(defect))),
                          rms_complement_after_family=float(np.sqrt(np.mean((D - tot) ** 2))), contact_nesting=nest)
check("off_replacement_defect", scen_res["ON-OFF-ON"]["rms_defect"] > 10 * scen_res["ON-ON-ON"]["rms_defect"] + 1e-9,
      "défaut de remplacement (RMS par écart, hors complément authentique) : " + ", ".join(f"{k}: {v['rms_defect']:.4f}" for k, v in scen_res.items()) + " — défaut d'un REMPLACEMENT (replacement_not_reconstruct), pas une exclusion d'un OFF authentique")
check("off_contact_bounds_not_violated", all(all(v["first_k_nested"] is not None for v in s["contact_nesting"].values()) for s in scen_res.values()),
      "emboîtement C_k(Z4) < C_k(central) < C_k(Z2) atteint à partir d'un indice fini dans chaque scénario : " + "; ".join(f"{k}: " + ", ".join(f"{m} dès k={v['first_k_nested']} (λ={v['lambda_radial']:.4f})" for m, v in s["contact_nesting"].items()) for k, s in scen_res.items()), status="MESURE")

# -------------------------------------------------------------------------------------------------- figures
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

CAT = ["#1f5fa8", "#d1742a", "#3f8f5a", "#8e4fb4", "#b5333d"]     # 5 séries, ordre fixe
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False, "axes.grid": True, "grid.alpha": 0.25})
# fig 1 : courbes cumulées autour de li (zoom 2..120)
fig, ax = plt.subplots(figsize=(11, 5))
sel = grid <= 120
ax.step(grid[sel], Jg[sel] - lig[sel], where="post", color="#333333", lw=1.2, label="J0 − li (escalier, milieu aux sauts)")
ax.plot(grid[sel], Fg[sel] - lig[sel], color="#888888", lw=1.0, ls="--", label="fond F − li")
for i in range(5):
    ax.plot(grid[sel], Fk[i, sel] - lig[sel], color=CAT[i], lw=1.4, label=f"F_{i+1} − li (après Z{i+1})")
for p in P[P <= 120]:
    ax.axvline(p, color="#bbbbbb", lw=0.4, zorder=0)
ax.set_xlabel("x (premiers en gris)"); ax.set_ylabel("écart à li(x)")
ax.set_title("E345 — courbes cumulées F_k autour de li, canal de comptage J0, cinq premiers zéros")
ax.legend(loc="lower left", ncol=2, fontsize=8)
fig.tight_layout(); fig.savefig(FIG / "fig1_cumulative_curves_around_li.png", dpi=150); plt.close(fig)
# fig 2 : contributions individuelles, contacts C_k et extrema Z_k
fig, axes = plt.subplots(5, 1, figsize=(11, 10), sharex=True)
sel = grid <= 200
for i in range(5):
    ax = axes[i]
    ax.plot(grid[sel], Sg[i, sel], color=CAT[i], lw=1.3)
    for k, v in C_all[i].items():
        if v <= 200:
            ax.axvline(v, color=CAT[i], lw=0.6, alpha=0.6)
    for k, v in Z_all[i].items():
        if v <= 200:
            ax.plot([v], [S(RHO[i], v)], marker="o", ms=4, color="#333333")
    for p in P[P <= 200]:
        ax.axvline(p, color="#cccccc", lw=0.3, zorder=0)
    ax.set_ylabel(f"S_{i+1}")
    ax.text(0.99, 0.9, f"Z{i+1}: T = {RHO[i].imag:.4f}  (traits colorés : contacts de phase C_k ; points : extrema = zéros de la densité)", ha="right", va="top", transform=ax.transAxes, fontsize=7.5)
axes[-1].set_xlabel("x (premiers en gris clair)")
axes[0].set_title("E345 — contributions individuelles S_i = −2 Re Ei(ρ_i log x), contacts et extrema synchronisés aux écarts premiers")
fig.tight_layout(); fig.savefig(FIG / "fig2_individual_contributions_contacts.png", dpi=150); plt.close(fig)
# fig 3 : matrice d_ij (divergente, gris au centre)
fig, ax = plt.subplots(figsize=(11, 3.4))
vmax = float(np.max(np.abs(d)))
im = ax.imshow(d, aspect="auto", cmap="RdBu_r", vmin=-vmax, vmax=vmax, interpolation="nearest")
ax.set_yticks(range(5)); ax.set_yticklabels([f"Z{i+1}" for i in range(5)])
ax.set_xlabel("écart premier j (1 … 128)"); ax.set_title("E345 — matrice des 640 apports signés d_ij (bleu < 0 < rouge, gris = 0)")
fig.colorbar(im, ax=ax, fraction=0.02, pad=0.01, label="d_ij")
fig.tight_layout(); fig.savefig(FIG / "fig3_matrix_d_ij.png", dpi=150); plt.close(fig)
# fig 4 : collaboration collective : D_j, sommes partielles, complément
fig, ax = plt.subplots(figsize=(11, 4.2))
ax.plot(range(1, N_GAPS + 1), D, color="#333333", lw=1.4, label="D_j (correction première exacte)")
for k in range(5):
    ax.plot(range(1, N_GAPS + 1), partial[k], color=CAT[k], lw=0.9, alpha=0.9, label=f"Σ_(i≤{k+1}) d_ij")
ax.plot(range(1, N_GAPS + 1), cum_all[4999], color="#999999", lw=0.8, ls="--", label="Σ_(i≤5000) d_ij")
ax.set_xlabel("écart premier j"); ax.set_ylabel("apport sur l'écart"); ax.legend(ncol=4, fontsize=7.5)
ax.set_title("E345 — collaboration collective : D_j contre les sommes partielles ; le complément n'est jamais nul")
fig.tight_layout(); fig.savefig(FIG / "fig4_collective_partial_sums.png", dpi=150); plt.close(fig)
# fig 5 : inversion aveugle, pics de réduction à un mode
fig, ax = plt.subplots(figsize=(11, 3.6))
ax.plot(T_GRID, best_curve / max(best_curve.max(), 1e-12), color="#1f5fa8", lw=1.2)
for i in range(12):
    ax.axvline(ZEROS_ALL[i], color="#bbbbbb", lw=0.6, zorder=0)
ax.set_xlabel("T (balayage, premiers seuls)"); ax.set_ylabel("réduction relative")
ax.set_title("E345 — passage 2–3 : réduction de l'erreur par un seul mode (T, β) libre, 128 écarts ; traits gris = hauteurs publiées (validation)")
fig.tight_layout(); fig.savefig(FIG / "fig5_blind_scan.png", dpi=150); plt.close(fig)
# fig 6 : scénarios de remplacement (hypothétiques)
fig, ax = plt.subplots(figsize=(11, 3.8))
for n, (name, col) in enumerate(zip(scen, ["#3f8f5a", "#d1742a", "#8e4fb4"])):
    fam_all = [RHO[0]] + scen[name] + [RHO[4]]
    tot = np.diff(np.array([S(r, P) for r in fam_all]), axis=1).sum(axis=0)
    ax.plot(range(1, N_GAPS + 1), (D - tot) - complement5, color=col, lw=1.0, label=f"{name} (défaut par écart, hors complément authentique)")
ax.set_xlabel("écart premier j"); ax.set_ylabel("défaut"); ax.legend(fontsize=8)
ax.set_title("E345 — section 9 : configurations HYPOTHÉTIQUES de remplacement du zéro central (défaut d'un remplacement, pas une exclusion)")
fig.tight_layout(); fig.savefig(FIG / "fig6_hypothetical_replacement.png", dpi=150); plt.close(fig)

# -------------------------------------------------------------------------------------------------- résultats
res = dict(primes=dict(n_gaps=N_GAPS, p_first=int(P[0]), p_last=int(P[-1])), zeros=[dict(rank=i + 1, T=float(RHO[i].imag), beta=0.5) for i in range(5)],
           corrections=dict(rms_D=rms_D, mean_D=float(D.mean())),
           signs=dict(n_distinct_signatures=n_distinct, n_transitions=transitions, signature_counts=sig_counts, sign_from_phase_ok=sign_pred_ok,
                      assoc_with_gap_class=assoc, inversions_gaps=inversions),
           amplitudes=dict(first_zero_dominant_gaps=first_dominant, mean_abs_d=[float(np.mean(np.abs(d[i]))) for i in range(5)],
                           mean_abs_d_over_envelope=[float(np.mean(np.abs(d[i]) / (2 * P[:-1] ** (-0.5) * gaps / np.log(P[:-1])))) for i in range(5)]),
           collective=dict(rms_D=rms_D, rms_partial=rms_partial, gaps_improved_by_addition=improve_per_gap, sign_partial5_eq_D=sign_agree_total),
           triplets=trip_stats, contacts=dict(n_pairs=n_pairs, same_gap=same_gap, sign_change_at_Zk=sc_Z, sign_change_at_Ck=sc_C, n=n_sc, nest_fail=nest_fail),
           complement_rms=comp, inverse=dict(stages=stages, found=[dict(T=T, beta=b, rank=r) for T, b, r in found], uniqueness_profiles=uniq,
                                             engaged=engaged, contacts_from_reconstruction=contact_rows, first_peaks=peaks0[:8]),
           scenarios=scen_res, log=LOG)
(OUT / "results.json").write_text(json.dumps(res, indent=1, default=float))
cnt = {s: sum(1 for x in LOG if x["status"] == s) for s in ("PASS", "FAIL", "MESURE")}
print("TOTAL", cnt)
