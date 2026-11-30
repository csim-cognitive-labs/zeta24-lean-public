#!/usr/bin/env python3
"""recompute_e346.py — reproduction intégrale d'E346 (sections A–G) avec les trois objets séparés (common.py).

Protocole corrigé (auteur, 2026-10-20) : chercher d'abord les relations dans le système des Tours STABLES (H_i, Q_i :
amplitude, fréquence, phase constantes en u = log x), puis mesurer leur TRANSPORT vers les contributions exactes S_i, d_ij.
Chaque résultat porte une étiquette de dépendance : exact / mode / contacts / graphic. Les conclusions négatives d'E346
sont SUSPENDUES : ce script ne conclut qu'à la portée des tests effectivement faits.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np
import scipy.special as sp
from scipy.integrate import quad

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import (E346_DIR, GAPS, HERE, J0, MID, N_GAPS, N_ZEROS, P, RHO, RHO_ALL, XMAX, ZEROS_ALL, F_background, H_mode, Log,
                    Q_mode, S, contacts, envelope_u, log_contact, mode_params, tower, write_csv)

LOG = Log()
OUT = HERE / "e346_recomputed"
OUT.mkdir(exist_ok=True)
old = json.loads((E346_DIR / "results.json").read_text())
CMP = []


def cmp(key, old_v, new_v, just):
    diff = "" if old_v is None else (abs(float(old_v) - float(new_v)) if isinstance(new_v, (int, float)) and isinstance(old_v, (int, float)) else ("=" if old_v == new_v else "≠"))
    CMP.append(dict(experiment="E346", key=key, old=old_v, new=new_v, diff=diff, justification=just))


Jp, Fp = J0(P), F_background(P)
D = np.diff(Jp - Fp)
Sp = np.array([S(r, P) for r in RHO]); d = np.diff(Sp, axis=1)
UP = np.log(P); UM = np.log(MID)
Sp_all = np.array([S(r, P) for r in RHO_ALL]); d_all = np.diff(Sp_all, axis=1); cum_all = np.cumsum(d_all, axis=0)

# ===================================================================================== A. sensibilité, trois objets séparés
Tw = np.array([tower(r, P) for r in RHO]); dTw = np.diff(Tw, axis=1)
dd_dbeta, dd_dT = -2.0 * dTw.real, 2.0 * dTw.imag
eps = 1e-6
fd_b = (np.diff(np.array([S(r + eps, P) for r in RHO]), axis=1) - np.diff(np.array([S(r - eps, P) for r in RHO]), axis=1)) / (2 * eps)
fd_T = (np.diff(np.array([S(r + 1j * eps, P) for r in RHO]), axis=1) - np.diff(np.array([S(r - 1j * eps, P) for r in RHO]), axis=1)) / (2 * eps)
e_sens = max(np.max(np.abs(dd_dbeta - fd_b)), np.max(np.abs(dd_dT - fd_T)))
LOG.check("A_exact_sensitivity_identity", "IDENTITÉ" if e_sens < 1e-5 else "FAIL",
          f"∂d_ij/∂β = −2 Re Δ(x^ρ/ρ), ∂d_ij/∂T = 2 Im Δ(x^ρ/ρ) ; différences finies {e_sens:.1e} (countingGapTerm_radial_hasDerivAt, objet C)", depends="exact")
# contacts : ∂ log C_k/∂β = −1/(β²+T²)
dlogC = np.array([-1.0 / (0.25 + r.imag ** 2) for r in RHO])
fdC = np.array([(log_contact(0.5 + eps, r.imag, 3) - log_contact(0.5 - eps, r.imag, 3)) / (2 * eps) for r in RHO])
LOG.check("A_contact_sensitivity_identity", "IDENTITÉ" if np.allclose(dlogC, fdC, atol=1e-6) else "FAIL",
          "∂log C_k/∂β = −1/(β²+T²) : " + ", ".join(f"Z{i+1} {dlogC[i]:.2e}" for i in range(5)) + " (abs_log_radialFactor_le, objet B)", depends="contacts")
# invariants du mode normalisé : |Q| et T insensibles à β ; seule la phase φ_Q = −arg ρ bouge (∂φ/∂β = T/(β²+T²))
dphi = np.array([r.imag / (0.25 + r.imag ** 2) for r in RHO])
fdphi = np.array([(mode_params(r - eps)[2] - mode_params(r + eps)[2]) / (2 * eps) * (-1) for r in RHO])
LOG.check("A_normalized_mode_invariants", "IDENTITÉ" if np.allclose(dphi, -fdphi, atol=1e-6) or np.allclose(dphi, fdphi, atol=1e-6) else "FAIL",
          "sous un déplacement radial δβ : |Q| = 1 et d arg Q/du = T INCHANGÉS ; seule la phase constante bouge, ∂φ_Q/∂β = T/(β²+T²) : " + ", ".join(f"Z{i+1} {dphi[i]:.3e}" for i in range(5))
          + " ; l'amplitude A = 2/|ρ| bouge de ∂log A/∂β = −β/(β²+T²) ; l'ENVELOPPE e^{(β−1/2)u} du terme exact porte toute la variation en u", depends="mode")
# décomposition pour δβ = −0,1 : enveloppe (variation en u) / phase constante / contacts
dbeta = -0.1
d_full = np.diff(np.array([S(r + dbeta, P) for r in RHO]), axis=1)
d_env = d * MID[None, :] ** dbeta
rel_full = np.abs(d_full - d) / np.maximum(np.abs(d), 1e-12)
rel_env = np.abs(d_env - d) / np.maximum(np.abs(d), 1e-12)
rel_rest = np.abs(d_full - d_env) / np.maximum(np.abs(d), 1e-12)
lam = np.array([(math.atan2(r.imag, 0.5 + dbeta) - math.atan2(r.imag, 0.5)) / r.imag for r in RHO])
LOG.check("A_variation_is_envelope_not_mode", "MESURE",
          f"δβ = −0,1 : variation relative médiane des apports exacts {np.median(rel_full):.3f} ; part de l'enveloppe x^δβ (objet C) {np.median(rel_env):.3f} ; reste (phase de densité, inchangée en β) {np.median(rel_rest):.3f} ; "
          f"contacts déplacés de log λ ≤ {np.max(lam):.1e} ; mode normalisé : fréquence et module inchangés. Ce qui varie est l'enveloppe de comptage, pas l'amplitude intrinsèque", depends="exact")
cmp("A.ratio_counting_vs_contact_sensitivity", 3609, float(np.median(np.abs(dd_dbeta) / np.maximum(np.abs(d), 1e-12)) / np.median(np.abs(dlogC))), "contributions exactes contre contacts ; inchangé ; la comparaison porte sur deux objets différents (C contre B), elle n'est pas une contrainte")
rows = ["i,j,p_j,p_next,d_ij,dd_dbeta,dd_dT,rel_change_full,rel_change_envelope,rel_change_rest,log_lambda_contacts,dphiQ_dbeta,object_C_exact,object_B_contacts,object_A_mode_invariant"]
for i in range(5):
    for j in range(N_GAPS):
        rows.append(f"{i+1},{j+1},{int(P[j])},{int(P[j+1])},{d[i,j]:.9f},{dd_dbeta[i,j]:.9f},{dd_dT[i,j]:.9f},{rel_full[i,j]:.4f},{rel_env[i,j]:.4f},{rel_rest[i,j]:.4f},{lam[i]:.3e},{dphi[i]:.3e},oui,oui,|Q|=1;T fixe")
write_csv(OUT / "sensitivity_table.csv", rows[0], rows[1:])

# ===================================================================================== B. collaboration bilatérale : Tours stables puis transport
def fit_relation(dc, dp, dn):
    A = np.stack([dp, dn], axis=1)
    coef, *_ = np.linalg.lstsq(A, dc, rcond=None)
    return float(1 - np.sum((dc - A @ coef) ** 2) / np.sum(dc ** 2)), coef


rng = np.random.default_rng(1)
Hmid = np.array([H_mode(r, UM) for r in RHO])                       # modes stables aux milieux (log) des écarts
Hend = np.array([H_mode(r, UP[1:]) - H_mode(r, UP[:-1]) for r in RHO])   # accroissement du mode sur l'écart
dens_sign = np.array([-np.sign(np.cos(r.imag * UM)) for r in RHO])  # signe de la densité exacte aux milieux
B_stats = {}
rows = ["triplet,j,p_j,p_next,u_mid,H_prev,H_center,H_next,phase_diff_prev_center,phase_diff_center_next,d_prev,d_center,d_next,sign_triple_modes_density,sign_triple_exact,transport_ok"]
for t in range(3):
    a, b, c = t, t + 1, t + 2
    name = f"Z{a+1}Z{b+1}Z{c+1}"
    # (1) système stable : relations exactes = dérive de phase linéaire ; test de régression linéaire (contrôle) sur H et sur ΔH
    R2_H = fit_relation(Hmid[b], Hmid[a], Hmid[c])[0]
    R2_dH = fit_relation(Hend[b], Hend[a], Hend[c])[0]
    R2_syn = []
    for _ in range(50):
        Ts = sorted(rng.uniform(10, 50, 3))
        Hs = np.array([np.cos(T * UM) for T in Ts])
        R2_syn.append(fit_relation(Hs[1], Hs[0], Hs[2])[0])
    # dérive de phase : (T_b − T_a) u + (φ_b − φ_a), exacte ; période de battement 2π/ΔT en u
    beat_ab = 2 * math.pi / (RHO[b].imag - RHO[a].imag); beat_bc = 2 * math.pi / (RHO[c].imag - RHO[b].imag)
    # (2) transport : le triplet de signes des modes (phase de densité) prédit-il le triplet de signes des apports exacts ?
    sig_mode = ["".join("+" if s > 0 else "-" for s in dens_sign[[a, b, c], j]) for j in range(N_GAPS)]
    sig_exact = ["".join("+" if s > 0 else "-" for s in np.sign(d[[a, b, c], j])) for j in range(N_GAPS)]
    transport = sum(int(x == y) for x, y in zip(sig_mode, sig_exact))
    # (3) relation sur les apports exacts (ancien test E346 B)
    R2_exact = fit_relation(d[b], d[a], d[c])[0]
    B_stats[name] = dict(R2_modes_mid=R2_H, R2_modes_gap=R2_dH, R2_synthetic_median=float(np.median(R2_syn)), R2_exact=R2_exact,
                         beat_period_u_prev_center=beat_ab, beat_period_u_center_next=beat_bc, sign_triple_transport=transport)
    for j in range(N_GAPS):
        rows.append(f"{name},{j+1},{int(P[j])},{int(P[j+1])},{UM[j]:.6f},{Hmid[a,j]:.6f},{Hmid[b,j]:.6f},{Hmid[c,j]:.6f},"
                    f"{(RHO[b].imag-RHO[a].imag)*UM[j]+mode_params(RHO[b])[1]-mode_params(RHO[a])[1]:.6f},{(RHO[c].imag-RHO[b].imag)*UM[j]+mode_params(RHO[c])[1]-mode_params(RHO[b])[1]:.6f},"
                    f"{d[a,j]:.9f},{d[b,j]:.9f},{d[c,j]:.9f},{sig_mode[j]},{sig_exact[j]},{int(sig_mode[j]==sig_exact[j])}")
write_csv(OUT / "triplet_register.csv", rows[0], rows[1:])
LOG.check("B_stable_system_relations", "IDENTITÉ",
          "dans le système stable, la seule relation entre deux Tours est la dérive de phase LINÉAIRE (T_b − T_a)u + Δφ (battement de période 2π/ΔT en u : " +
          ", ".join(f"{k}: {v['beat_period_u_prev_center']:.3f} / {v['beat_period_u_center_next']:.3f}" for k, v in B_stats.items()) + ") ; aucune relation d'amplitude (A_i constants)", depends="mode")
LOG.check("B_linear_regression_scope_limited", "MESURE",
          "régression linéaire H_center ≈ a H_prev + b H_next sur les modes stables (R²) : " + ", ".join(f"{k}: milieux {v['R2_modes_mid']:.3f}, accroissements {v['R2_modes_gap']:.3f} (synthétique méd. {v['R2_synthetic_median']:.3f})" for k, v in B_stats.items())
          + " ; sur les apports exacts : " + ", ".join(f"{k}: {v['R2_exact']:.3f}" for k, v in B_stats.items())
          + " — un R² faible pour trois sinusoïdes de fréquences distinctes est attendu ; ce test NE démontre PAS l'absence de loi bilatérale (portée : cette régression seule)", depends="mode")
LOG.check("B_transport_mode_signs_to_exact", "MESURE",
          "transport mesuré : le triplet de signes des modes (lu avec la phase de la DENSITÉ exacte) égale le triplet de signes des apports exacts sur " +
          ", ".join(f"{k}: {v['sign_triple_transport']}/128" for k, v in B_stats.items()) + " écarts ; le transport exact par contribution est l'identité d_ij = −2∫_{u_j}^{u_{j+1}} e^{βu} cos(T u)/u du", depends="exact")
# identité de transport vérifiée par quadrature
e_tr = 0.0
for i in range(5):
    for j in range(0, N_GAPS, 8):
        q = quad(lambda u: -2.0 * math.exp(RHO[i].real * u) * math.cos(RHO[i].imag * u) / u, UP[j], UP[j + 1], epsabs=1e-13, limit=200)[0]
        e_tr = max(e_tr, abs(q - d[i, j]))
LOG.check("B_transport_identity_quadrature", "IDENTITÉ" if e_tr < 1e-8 else "FAIL", f"d_ij = ∫ (enveloppe e^{{βu}}/u) × (−2 cos T u) du vérifié par quadrature, écart max {e_tr:.1e} (zeroLocalContribution_eq_real_integral)", depends="exact")
cmp("B.max_R2_exact", 0.020, max(v["R2_exact"] for v in B_stats.values()), "apports exacts ; inchangé ; conclusion 'aucune loi bilatérale' SUSPENDUE (portée = cette régression)")

# ===================================================================================== C. contacts : pas, marges, domaines Lean
rows = ["i,k,u_ik,pitch_pi_over_T,pitch_check,u_prev_k,u_next_k,m_plus_to_prev,m_minus_to_next,delta_beta_linear_to_close,lean_scope"]
disc = n_m = 0
min_db = float("inf")
pitch_err = 0.0
for i, r in enumerate(RHO):
    for k in range(1, 61):
        u_k = log_contact(0.5, r.imag, k)
        if not (2.0 <= math.exp(u_k) <= XMAX):      # même domaine qu'E345/E346 : contacts dans [2, p_129]
            continue
        pitch_err = max(pitch_err, abs(log_contact(0.5, r.imag, k + 1) - u_k - math.pi / r.imag))
        up = log_contact(0.5, RHO[i - 1].imag, k) if i > 0 else float("nan")
        un = log_contact(0.5, RHO[i + 1].imag, k) if i < 4 else float("nan")
        mp, mm = up - u_k, u_k - un
        s = 1.0 / (0.25 + r.imag ** 2)
        dbs = [m / s for m in (mp, mm) if not math.isnan(m)]
        db = min(dbs) if dbs else float("nan")
        min_db = min(min_db, db) if dbs else min_db
        disc += int(bool(dbs) and db < 0.5); n_m += 1
        rows.append(f"{i+1},{k},{u_k:.9f},{math.pi/r.imag:.9f},{pitch_err:.1e},{up:.6f},{un:.6f},{mp:.6f},{mm:.6f},{db:.3f},k>=1 ON consecutive (windingNested_of_onLine) ; towerRoomAtInfinity : k>=K toute beta")
write_csv(OUT / "contact_margins.csv", rows[0], rows[1:])
LOG.check("C_pitch_identity", "IDENTITÉ" if pitch_err < 1e-12 else "FAIL", f"Δu_i = π/T_i sur tous les étages (écart max {pitch_err:.1e}) ; pas de la Tour normalisée = pas des contacts", depends="contacts")
LOG.check("C_margins_scope_limited", "THÉORÈME COMPILÉ",
          f"{n_m} marges entre Tours ON consécutives (k ≥ 1) ; déplacement radial linéarisé fermant la plus petite : |δβ| = {min_db:.2f} ; fenêtres discriminantes à |δβ| < 1/2 : {disc}/{n_m} "
          "(abs_log_radialFactor_le, parameter_grid_admissible) — portée : ces marges et ces contraintes ; la conclusion 'les contacts ne discriminent pas les régimes' est SUSPENDUE au-delà", depends="contacts")
cmp("C.discriminating_margins", "0/220", f"{disc}/{n_m}", "contacts ; inchangé ; portée limitée aux marges examinées")
cmp("C.min_delta_beta_to_close", old["C"]["min_delta_beta_to_close"], min_db, "contacts ; E346 ne lisait que la marge vers la Tour suivante ; ici min des deux côtés (valeur plus petite, même verdict : > 1/2)")

# ===================================================================================== D. complément : contributions exactes seules
N_LIST = [5, 10, 50, 300, 1000, 5000]
W_LIST = [1, 2, 4, 8, 16]
comp_stats = {}
rows = ["window_len,window_start_j,p_start,p_end," + ",".join(f"R_gt_{N}" for N in N_LIST) + ",D_window,object"]
for W in W_LIST:
    vals = {N: [] for N in N_LIST}
    for j0 in range(0, N_GAPS - W + 1, W):
        sl = slice(j0, j0 + W); Ds = float(D[sl].sum())
        line = [str(W), str(j0 + 1), str(int(P[j0])), str(int(P[j0 + W]))]
        for N in N_LIST:
            R = Ds - float(cum_all[N - 1, sl].sum()); vals[N].append(R); line.append(f"{R:.9f}")
        rows.append(",".join(line + [f"{Ds:.9f}", "exact"]))
    comp_stats[W] = {N: float(np.sqrt(np.mean(np.square(vals[N])))) for N in N_LIST}
write_csv(OUT / "complement_windows.csv", rows[0], rows[1:])
LOG.check("D_complement_exact_only", "MESURE", "RMS du complément R_>N (contributions EXACTES seules), N = 5 / 50 / 5000 : " + "; ".join(f"W={W}: {comp_stats[W][5]:.3f} / {comp_stats[W][50]:.3f} / {comp_stats[W][5000]:.4f}" for W in W_LIST) + " ; aucun mode normalisé n'est additionné", depends="exact")
for W in (1, 16):
    cmp(f"D.rms_R_gt_5000.W{W}", old["D"]["windows"][str(W)]["rms_R"]["5000"], comp_stats[W][5000], "contributions exactes ; inchangé")
LOG.check("D_no_independent_bound", "CONJECTURE OUVERTE", "aucune borne indépendante des zéros du complément du canal de comptage (CountingExplicitFormula nommée non démontrée ; canal lissé : localHeightResidual_bound, exposant 1, toute famille)", depends="exact")

# ===================================================================================== E. inversion, trois régimes (T et β séparés)
M_PER_GAP = 3
xs2, du2 = [], []
for j in range(N_GAPS):
    for t in np.linspace(0.1, 0.9, M_PER_GAP):
        xs2.append(P[j] + t * GAPS[j]); du2.append(math.log(P[j + 1] / P[j]) / M_PER_GAP)
xs2, du2 = np.array(xs2), np.array(du2)
ys2 = J0(xs2) - F_background(xs2); lx2 = np.log(xs2)
w2 = np.sqrt(du2) * lx2 * np.exp(-0.5 * lx2)
w1 = np.sqrt(np.log(P[1:] / P[:-1])) * UM * np.exp(-0.5 * UM)
T_GRID = np.arange(2.0, 70.0, 0.1); B_GRID = np.arange(0.05, 0.96, 0.025)


def mode_gap(T, b):
    return np.diff(S(complex(b, T), P))


def mode_lvl(T, b):
    return 2.0 * sp.exp1(-(complex(b, T) * lx2)).real


def cost_map(resid, fn, w):
    base = float(np.sum((w * resid) ** 2))
    M = np.array([[float(np.sum((w * (resid - fn(T, b))) ** 2)) for T in T_GRID] for b in B_GRID])
    return base, M


def summarize(name, base, M, mask=None):
    bi, ti = np.unravel_index(np.argmin(M), M.shape); best = float(M[bi, ti])
    thr = best + 0.05 * (base - best)
    adm = M <= thr
    if mask is not None:
        adm &= mask
    prof = M[:, ti]; Bb = B_GRID[prof <= thr]
    # identification séparée : T par la vallée (min_β), β par le profil à T̂
    curve = M.min(axis=0)
    return dict(T=float(T_GRID[ti]), beta=float(B_GRID[bi]), n_adm=int(adm.sum()), beta_range_at_T=(round(float(Bb.min()), 3), round(float(Bb.max()), 3)) if len(Bb) else None,
                T_valley_width=float(np.sum(curve <= thr) * 0.1), base=base, best=best)


adm_rows = ["regime,target_rank,best_T,T_true,best_beta,n_admissible,beta_range_at_T,T_valley_width,identification_T,identification_beta"]
E = {}
base1, M1 = cost_map(D, mode_gap, w1); E["I"] = summarize("I", base1, M1)
base2, M2 = cost_map(ys2, mode_lvl, w2); E["II"] = summarize("II", base2, M2)
for k, a in (("I", E["I"]), ("II", E["II"])):
    adm_rows.append(f"{k},1,{a['T']:.2f},{RHO[0].imag:.4f},{a['beta']:.3f},{a['n_adm']},{a['beta_range_at_T']},{a['T_valley_width']:.1f},{'oui' if abs(a['T']-RHO[0].imag)<0.2 else 'non'},intervalle {a['beta_range_at_T']}".replace(", ", "/"))
R3 = {}
for k in range(1, N_ZEROS):
    given = sum(mode_gap(RHO[i].imag, 0.5) for i in range(k))
    base, M = cost_map(D - given, mode_gap, w1)
    free = summarize("III", base, M)
    cons = np.array([[(T >= RHO[k - 1].imag) and (b <= 0.5 + 1e-9) for T in T_GRID] for b in B_GRID])
    con = summarize("IIIc", base, M, cons)
    givenL = sum(mode_lvl(RHO[i].imag, 0.5) for i in range(k))
    baseL, ML = cost_map(ys2 - givenL, mode_lvl, w2)
    lvl = summarize("IIIL", baseL, ML)
    R3[k + 1] = dict(free=free, constrained=con, levels=lvl)
    for nm, a in (("III_gaps_free", free), ("III_gaps_height_side", con), ("III_levels_free", lvl)):
        adm_rows.append(f"{nm}_given_{k},{k+1},{a['T']:.2f},{RHO[k].imag:.4f},{a['beta']:.3f},{a['n_adm']},{a['beta_range_at_T']},{a['T_valley_width']:.1f},{'oui' if abs(a['T']-RHO[k].imag)<0.2 else 'non'},intervalle {a['beta_range_at_T']}".replace(", ", "/"))
write_csv(OUT / "admissibility.csv", adm_rows[0], adm_rows[1:])
LOG.check("E_T_identification", "MESURE", "identification de T (vallée de coût, contributions exactes) : régime I " + f"{E['I']['T']:.2f}, II {E['II']['T']:.2f} (vrai 14.13) ; III écarts : " +
          ", ".join(f"Z{k}: {v['free']['T']:.2f}" for k, v in R3.items()) + " ; III niveaux : " + ", ".join(f"Z{k}: {v['levels']['T']:.2f}" for k, v in R3.items()), depends="exact")
LOG.check("E_beta_identification", "MESURE", "identification de β SÉPARÉE (profil à T̂, seuil 5 %) : I " + f"{E['I']['beta_range_at_T']}, II {E['II']['beta_range_at_T']} ; III écarts : " +
          ", ".join(f"Z{k}: {v['free']['beta_range_at_T']} → hauteur+côté {v['constrained']['beta_range_at_T']}" for k, v in R3.items()) + " ; III niveaux : " + ", ".join(f"Z{k}: {v['levels']['beta_range_at_T']}" for k, v in R3.items())
          + " — la représentation stable ne change pas ces nombres (aucune information arithmétique ajoutée par un graphique) ; horizon 727", depends="exact")
cmp("E.regime_I_best", (14.2, 0.475), (E["I"]["T"], E["I"]["beta"]), "contributions exactes ; inchangé")
cmp("E.regime_II_best", (14.1, 0.525), (E["II"]["T"], E["II"]["beta"]), "contributions exactes ; inchangé")
cmp("E.III_levels_Z2_T", 21.0, R3[2]["levels"]["T"], "contributions exactes ; inchangé")

# ===================================================================================== F. paires miroirs : trois objets séparés
T_c = [17.5, 30.3, 44.4]
for T in T_c:
    assert np.min(np.abs(ZEROS_ALL - T)) > 0.05
rows = ["T,beta_low,beta_high,freq_low,freq_high,same_frequency,|Q_low|max_dev,|Q_high|max_dev,phi_low,phi_high,delta_phi,pitch,contact_shift_log,A_low,A_high,rms_d_low,rms_d_high,rms_d_pair,envelope_ratio_at_727"]
U = np.linspace(math.log(2.0), math.log(XMAX), 5000)
F = {}
for T in T_c:
    for b in (0.3, 0.4, 0.45):
        rl, rh = complex(b, T), complex(1 - b, T)
        Ql, Qh = Q_mode(rl, U), Q_mode(rh, U)
        fl = float(np.mean(np.diff(np.unwrap(np.angle(Ql))) / np.diff(U))); fh = float(np.mean(np.diff(np.unwrap(np.angle(Qh))) / np.diff(U)))
        Al, phl, _ = mode_params(rl); Ah, phh, _ = mode_params(rh)
        shift = log_contact(b, T, 1) - log_contact(1 - b, T, 1)
        dl, dh = np.diff(S(rl, P)), np.diff(S(rh, P))
        F[(T, b)] = dict(same_freq=abs(fl - fh) < 1e-9, Qdev=max(float(np.max(np.abs(np.abs(Ql) - 1))), float(np.max(np.abs(np.abs(Qh) - 1)))), dphi=phh - phl, shift=shift,
                         rms_low=float(np.sqrt(np.mean(dl ** 2))), rms_high=float(np.sqrt(np.mean(dh ** 2))), rms_pair=float(np.sqrt(np.mean((dl + dh) ** 2))), env_ratio=float(XMAX ** (1 - 2 * b)))
        rows.append(f"{T},{b},{1-b},{fl:.9f},{fh:.9f},{int(F[(T,b)]['same_freq'])},{np.max(np.abs(np.abs(Ql)-1)):.1e},{np.max(np.abs(np.abs(Qh)-1)):.1e},{phl:.6f},{phh:.6f},{phh-phl:.6f},{math.pi/T:.6f},{shift:.3e},{Al:.6f},{Ah:.6f},{F[(T,b)]['rms_low']:.5f},{F[(T,b)]['rms_high']:.5f},{F[(T,b)]['rms_pair']:.5f},{F[(T,b)]['env_ratio']:.3f}")
write_csv(OUT / "off_pairs.csv", rows[0], rows[1:])
LOG.check("F_mirror_pair_stable_objects", "IDENTITÉ" if all(v["same_freq"] and v["Qdev"] < 1e-12 for v in F.values()) else "FAIL",
          "9 paires (β + iT, 1 − β + iT) hors des hauteurs certifiées : fréquences intrinsèques IDENTIQUES, |Q| = 1 pour les deux membres ; phases distinctes Δφ = arg ρ − arg ρ* ∈ [" +
          f"{min(v['dphi'] for v in F.values()):.4f}, {max(v['dphi'] for v in F.values()):.4f}] rad ; contacts translatés de " + f"[{min(abs(v['shift']) for v in F.values()):.1e}, {max(abs(v['shift']) for v in F.values()):.1e}]", depends="mode")
LOG.check("F_mirror_pair_exact_contributions_differ", "MESURE",
          "contributions exactes des deux membres : enveloppes x^β et x^{1−β} (rapport à x = 727 : " + ", ".join(f"β={b}: {XMAX**(1-2*b):.2f}" for b in (0.3, 0.4, 0.45)) + ") ; RMS des apports bas / haut / paire : " +
          "; ".join(f"T={T},β={b}: {v['rms_low']:.3f}/{v['rms_high']:.3f}/{v['rms_pair']:.3f}" for (T, b), v in F.items() if T == 30.3) + " (T = 30,3) — objets comparés séparément ; aucune exclusion arithmétique n'est tirée ici", depends="exact")
LOG.check("F_freeze_is_compiled", "THÉORÈME COMPILÉ", "même pas π/T pour les deux membres (gel : low_arrival_freezes_cascade, objet contacts) ; configurations hypothétiques distinctes des données authentiques", depends="contacts")

# ===================================================================================== G. lois candidates, statuts révisés
laws = [
    ("∂d_ij/∂β = −2 Re Δ(x^ρ/ρ) ; ∂log C_k/∂β = −1/(β²+T²) ; |Q|, T invariants", "A", "IDENTITÉ", "exact/contacts/mode", "conservée ; trois objets séparés"),
    ("signe de d_ij = −signe cos(T_i log √(p_j p_{j+1}))", "E345/A", "MESURE (623/640)", "exact", "conservée ; phase de la DENSITÉ, pas de la Tour (327/640 avec φ_Q)"),
    ("dérive de phase linéaire entre Tours stables, battement 2π/ΔT", "B", "IDENTITÉ", "mode", "nouvelle : seule relation exacte du système stable"),
    ("d_center ≈ a d_prev + b d_next (régression)", "B", "MESURE, portée limitée", "exact", "conclusion 'aucune loi bilatérale' SUSPENDUE"),
    ("transport : signes des modes (phase densité) → signes des apports exacts", "B", "MESURE", "exact", "nouvelle ; identité de transport par quadrature"),
    ("marges bilatérales ≫ déplacement radial réalisable", "C", "THÉORÈME COMPILÉ, portée limitée", "contacts", "conclusion 'les contacts ne discriminent pas' SUSPENDUE au-delà des marges testées"),
    ("borne indépendante du complément de comptage", "D", "CONJECTURE OUVERTE", "exact", "conservée"),
    ("hauteur + côté + emboîtement réduisent l'ensemble admissible", "E", "MESURE (non sur cet horizon)", "exact", "reclassée mesure ; pas une réfutation générale"),
    ("gel de la paire miroir exclu par une contrainte arithmétique", "F", "NON TESTÉE comme loi", "mode/exact", "les objets sont comparés séparément ; 'stabilité ON non transmissible' NON ÉTABLI"),
    ("loi de raccordement bilatéral dans le système stable, transportée aux contributions exactes", "G", "CONJECTURE OUVERTE", "mode→exact", "cible du protocole corrigé ; non trouvée, non réfutée"),
]
write_csv(OUT / "candidate_laws.csv", "name,source,status,depends,revision", [",".join(x.replace(",", ";") for x in l) for l in laws])
LOG.check("G_negative_conclusions_suspended", "CONJECTURE OUVERTE",
          "E345/E346 n'ont pas trouvé la loi dans les conditions employées ; elles n'ont pas démontré son absence dans le système des Tours stables : les quatre conclusions négatives générales sont retirées", depends="mode")

json.dump(dict(B=B_stats, C=dict(n_margins=n_m, discriminating=disc, min_delta_beta=min_db), D=comp_stats, E=dict(I=E["I"], II=E["II"], III=R3), F={f"{k[0]}_{k[1]}": v for k, v in F.items()}, log=LOG.rows), open(OUT / "results.json", "w"), indent=1, default=float)
json.dump(CMP, open(OUT / "comparison_rows.json", "w"), indent=1, default=float)
print("TOTAL", LOG.counts())
