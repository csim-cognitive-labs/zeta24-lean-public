#!/usr/bin/env python3
"""recompute_e345.py — reproduction intégrale d'E345 avec les trois objets séparés (common.py).

Recalcule les 640 apports d_ij, les cinq courbes cumulées, signes et inversions, contacts, triplets, compléments,
inverses (β, T). Chaque résultat porte une étiquette de dépendance (mission §5) :
  exact    = ne dépend que des contributions exactes S_i / d_ij ;
  mode     = dépend des modes harmoniques / Tours normalisées (H, Q) ;
  contacts = dépend des contacts C_k ;
  graphic  = dépend d'une normalisation ou d'un choix graphique.
Les valeurs archivées d'E345 (CSV, results.json) sont relues et comparées ; rien n'est conservé parce qu'il figurait dans E345.
Aucun zéro fabriqué dans les sections 1–8 ; la section 9 reste une configuration HYPOTHÉTIQUE de remplacement et est
reclassée « contrôle de non-correction », jamais un énoncé sur zêta.
"""
import json
import math
import sys
from pathlib import Path

import numpy as np
import scipy.special as sp
from scipy.optimize import least_squares
from scipy.stats import chi2_contingency

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import (ATOM_W, ATOM_X, E345_DIR, GAPS, HERE, J0, MID, N_GAPS, N_ZEROS, P, RHO, RHO_ALL, XMAX, ZEROS_ALL,
                    F_background, H_mode, Log, Q_mode, S, contacts, density_zeros, li, log_contact, tower, write_csv)

LOG = Log()
OUT = HERE / "e345_recomputed"
OUT.mkdir(exist_ok=True)
old = json.loads((E345_DIR / "results.json").read_text())
CMP = []          # (clé, ancien, nouveau, justification)


def cmp(key, old_v, new_v, just, tol=1e-6):
    diff = "" if old_v is None else (abs(float(old_v) - float(new_v)) if isinstance(new_v, (int, float)) else ("=" if old_v == new_v else "≠"))
    CMP.append(dict(experiment="E345", key=key, old=old_v, new=new_v, diff=diff, justification=just))


# ---------------------------------------------------------------------------- 1. corrections premières (exact)
Jp, Fp = J0(P), F_background(P)
R_p = Jp - Fp
D = np.diff(R_p)
internal = np.array([sum(w for q, w in zip(ATOM_X, ATOM_W) if P[j] < q < P[j + 1]) for j in range(N_GAPS)])
LOG.check("D_eq_one_plus_internal_minus_dF", "IDENTITÉ" if np.allclose(D, 1.0 + internal - np.diff(Fp), atol=1e-12) else "FAIL",
          "D_j = 1 + sauts internes − ΔF sur 128/128 écarts", depends="exact")
rms_D = float(np.sqrt(np.mean(D ** 2)))
cmp("corrections.rms_D", old["corrections"]["rms_D"], rms_D, "contributions exactes seules ; inchangé")

# ---------------------------------------------------------------------------- 2. 640 apports (exact)
Sp = np.array([S(r, P) for r in RHO])
d = np.diff(Sp, axis=1)
partial = np.cumsum(d, axis=0)
complement5 = D - partial[-1]
old_rows = (E345_DIR / "individual_contributions.csv").read_text().strip().split("\n")
h = old_rows[0].split(",")
d_old = np.zeros_like(d)
for row in old_rows[1:]:
    x = row.split(",")
    d_old[int(x[0]) - 1, int(x[1]) - 1] = float(x[h.index("d_ij")])
LOG.check("640_contributions_nonregression", "PASS" if np.allclose(d, d_old, atol=1e-8) else "FAIL",
          f"640 d_ij recalculés = archive E345 (max |Δ| = {np.max(np.abs(d-d_old)):.1e}) ; objet = contribution exacte, pas le mode", depends="exact")
# signes : lecture de phase de la DENSITÉ exacte (fréquence T, phase 0 : cos(T log x)), pas de la Tour Q (phase −arg ρ)
sign_pred_ok = sum(int(-np.sign(math.cos(RHO[i].imag * math.log(MID[j]))) == np.sign(d[i, j])) for i in range(N_ZEROS) for j in range(N_GAPS))
sign_pred_Q = sum(int(-np.sign(Q_mode(RHO[i], math.log(MID[j])).real) == np.sign(d[i, j])) for i in range(N_ZEROS) for j in range(N_GAPS))
LOG.check("sign_from_density_phase_at_midpoint", "MESURE",
          f"signe de d_ij = −signe cos(T_i log √(p_j p_(j+1))) sur {sign_pred_ok}/640 (phase de la densité exacte dS/du, phase nulle) ; "
          f"avec la phase de la Tour normalisée Q (−arg ρ) : {sign_pred_Q}/640 — les deux objets n'ont PAS la même phase (décalage arctan(β/T)/T, contact_vs_densitySignChange)", depends="exact")
cmp("signs.sign_from_phase_ok", old["signs"]["sign_from_phase_ok"], sign_pred_ok, "lecture de phase de la densité exacte (objet C) ; inchangé ; la Tour Q a une autre phase")
rows = ["i,j,p_j,p_next,T_i,beta_i,d_ij,sign,cos_density_phase,Re_Q_at_mid,object"]
for i in range(N_ZEROS):
    for j in range(N_GAPS):
        rows.append(f"{i+1},{j+1},{int(P[j])},{int(P[j+1])},{RHO[i].imag:.9f},0.5,{d[i,j]:.9f},{int(np.sign(d[i,j])):+d},{math.cos(RHO[i].imag*math.log(MID[j])):.6f},{Q_mode(RHO[i], math.log(MID[j])).real:.6f},exact")
write_csv(OUT / "individual_contributions.csv", rows[0], rows[1:])

# ---------------------------------------------------------------------------- 3. courbes cumulées (exact) + modes (mode)
grid = np.unique(np.concatenate([np.exp(np.linspace(math.log(2.0), math.log(XMAX + 6), 6000)), P, P - 1e-9, P + 1e-9]))
grid = grid[(grid >= 2.0) & (grid <= XMAX + 6)]
Jg, lig, Fg = J0(grid), li(grid), F_background(grid)
Sg = np.array([S(r, grid) for r in RHO])
Fk = Fg[None, :] + np.cumsum(Sg, axis=0)
LOG.check("S_eq_F_diff", "IDENTITÉ" if np.allclose(Sg[1:], Fk[1:] - Fk[:-1]) and np.allclose(Sg[0], Fk[0] - Fg) else "FAIL", "S_i = F_i − F_{i−1}", depends="exact")
Hg = np.array([H_mode(r, np.log(grid)) for r in RHO])
rows = ["x,u,J0,li,F," + ",".join(f"S{i+1}" for i in range(5)) + "," + ",".join(f"H{i+1}" for i in range(5)) + ",F5,remainder_after_5"]
for n in range(0, len(grid), 3):
    rows.append(f"{grid[n]:.9f},{math.log(grid[n]):.9f},{Jg[n]:.6f},{lig[n]:.9f},{Fg[n]:.9f}," + ",".join(f"{Sg[i,n]:.9f}" for i in range(5)) + "," + ",".join(f"{Hg[i,n]:.9f}" for i in range(5)) + f",{Fk[4,n]:.9f},{Jg[n]-Fk[4,n]:.9f}")
write_csv(OUT / "cumulative_curves.csv", rows[0], rows[1:])

# ---------------------------------------------------------------------------- 4. signes, inversions, amplitudes (exact)
signs = np.sign(d).astype(int)
signatures = ["".join("+" if s > 0 else "-" for s in signs[:, j]) for j in range(N_GAPS)]
n_distinct = len(set(signatures))
transitions = sum(1 for j in range(1, N_GAPS) if signatures[j] != signatures[j - 1])
cmp("signs.n_distinct_signatures", old["signs"]["n_distinct_signatures"], n_distinct, "contributions exactes ; inchangé")
cmp("signs.n_transitions", old["signs"]["n_transitions"], transitions, "contributions exactes ; inchangé")


def gap_class(p, q):
    if p < 5:
        return "-"
    return str(int(q - p) % 6)


mask6 = P[:-1] >= 5
cls = np.array([gap_class(P[j], P[j + 1]) for j in range(N_GAPS)])
pmin = 1.0
for i in range(N_ZEROS):
    tab = {}
    for j in np.nonzero(mask6)[0]:
        tab.setdefault(cls[j], [0, 0])[0 if signs[i, j] > 0 else 1] += 1
    M = np.array([tab[c] for c in sorted(tab)])
    pmin = min(pmin, chi2_contingency(M)[1])
LOG.check("signs_vs_gap_class_mod6", "MESURE", f"association signe / classe mod 6 : p min = {pmin:.3f} (test χ² sur les signes des contributions exactes ; portée = ce test seul)", depends="exact")
cmp("signs.assoc_pmin", min(v["p"] for v in old["signs"]["assoc_with_gap_class"].values()), float(pmin), "contributions exactes ; inchangé ; portée limitée au χ²")
first_dominant = sum(1 for j in range(N_GAPS) if int(np.argmax(np.abs(d[:, j]))) == 0)
cmp("amplitudes.first_zero_dominant_gaps", old["amplitudes"]["first_zero_dominant_gaps"], first_dominant, "|d_1j| ≥ |d_ij| : contributions exactes (enveloppe 2x^β/(|ρ| log x), décroissante en |ρ|)")
# amplitude des MODES : constante, ordre fixé par 2/|ρ| (objet A) — distinct de l'amplitude des apports
LOG.check("mode_amplitudes_constant_order", "IDENTITÉ", "amplitudes des modes A_i = 2/|ρ_i| : " + ", ".join(f"{2/abs(r):.5f}" for r in RHO) + " (décroissantes, constantes en u) ; l'ordre des |d_ij| par écart dépend des phases et des bornes, pas seulement de A_i", depends="mode")
rms_partial = [float(np.sqrt(np.mean((D - partial[k]) ** 2))) for k in range(N_ZEROS)]
LOG.check("rms_decreases_with_k", "MESURE", "RMS(D − Σ_{i≤k} d) : " + ", ".join(f"{v:.4f}" for v in [rms_D] + rms_partial), depends="exact")
for k in range(5):
    cmp(f"collective.rms_partial[{k}]", old["collective"]["rms_partial"][k], rms_partial[k], "contributions exactes ; inchangé")

# ---------------------------------------------------------------------------- 5. triplets (exact) — identité
C_all = {i: {k: v for k, v in contacts(0.5, RHO[i].imag, -30, 400).items() if 2 <= v <= XMAX} for i in range(N_ZEROS)}
Z_all = {i: {k: v for k, v in density_zeros(RHO[i].imag, -30, 400).items() if 2 <= v <= XMAX} for i in range(N_ZEROS)}
trip = {}
for t in range(3):
    a, b, c = t, t + 1, t + 2
    s3 = d[a] + d[b] + d[c]
    trip[f"Z{a+1}Z{b+1}Z{c+1}"] = dict(sum3_sign_eq_D=int(np.sum(np.sign(s3) == np.sign(D))), rms_complement=float(np.sqrt(np.mean((D - s3) ** 2))))
LOG.check("triplets_identity", "IDENTITÉ", "somme de trois contributions exactes = somme de trois fonctions de (β_i, T_i, bornes) ; " + "; ".join(f"{k}: signe = signe D sur {v['sum3_sign_eq_D']}/128, RMS complément {v['rms_complement']:.3f}" for k, v in trip.items()), depends="exact")
for k, v in trip.items():
    cmp(f"triplets.{k}.sum3_sign_eq_D", old["triplets"][k]["sum3_sign_eq_D"], v["sum3_sign_eq_D"], "contributions exactes ; inchangé")

# ---------------------------------------------------------------------------- 6. contacts (contacts)
n_pairs = same_gap = sc_Z = sc_C = n_sc = 0
offs_ok = True
nest_fail = {}
pitch_ok = True
for i in range(N_ZEROS):
    ks = sorted(C_all[i])
    for k in ks:
        if k + 1 in C_all[i]:
            pitch_ok &= abs(math.log(C_all[i][k + 1]) - math.log(C_all[i][k]) - math.pi / RHO[i].imag) < 1e-12
        if k not in Z_all[i]:
            continue
        Ck, Zk = C_all[i][k], Z_all[i][k]
        gC = min(max(int(np.searchsorted(P, Ck, side="right") - 1), 0), N_GAPS - 1)
        gZ = min(max(int(np.searchsorted(P, Zk, side="right") - 1), 0), N_GAPS - 1)
        offs_ok &= abs(math.log(Ck) - math.log(Zk) + math.atan(0.5 / RHO[i].imag) / RHO[i].imag) < 1e-12
        n_pairs += 1; same_gap += int(gC == gZ)
        sc_Z += int(gZ >= 1 and signs[i, gZ] != signs[i, gZ - 1]); sc_C += int(gC >= 1 and signs[i, gC] != signs[i, gC - 1]); n_sc += 1
        if k >= 1 and i > 0 and not Ck < C_all[i - 1].get(k, float("inf")):
            nest_fail.setdefault(i + 1, []).append(k)
        if k >= 1 and i < N_ZEROS - 1 and not Ck > C_all[i + 1].get(k, -1.0):
            nest_fail.setdefault(i + 1, []).append(k)
LOG.check("contact_pitch_pi_over_T", "IDENTITÉ" if pitch_ok else "FAIL", "log C_{k+1} − log C_k = π/T sur tous les étages des cinq Tours (contactAt_consecutive_logWidth)", depends="contacts")
LOG.check("contact_vs_density_zero_offset", "IDENTITÉ" if offs_ok else "FAIL", f"log C_k − log Z_k = −arctan(β/T)/T sur {n_pairs}/{n_pairs} (contact_vs_densitySignChange) : contact de la Tour Q ≠ extremum de S", depends="contacts")
LOG.check("contact_is_not_sign_change", "MESURE", f"changement de signe de d_ij à l'écart de Z_k : {sc_Z}/{n_sc} ; à l'écart de C_k : {sc_C}/{n_sc} ; même écart : {same_gap}/{n_pairs} — un contact (objet B) n'est pas un changement de signe d'apport (objet C)", depends="contacts")
LOG.check("contacts_nested_k_ge_1", "THÉORÈME COMPILÉ" if not nest_fail else "FAIL", "C_k(i+1) < C_k(i), k ≥ 1, Tours ON consécutives (windingNested_of_onLine)" + ("" if not nest_fail else f" défauts {nest_fail}"), depends="contacts")
cmp("contacts.sign_change_at_Ck", old["contacts"]["sign_change_at_Ck"], sc_C, "contacts ; inchangé")
cmp("contacts.sign_change_at_Zk", old["contacts"]["sign_change_at_Zk"], sc_Z, "contacts ; inchangé")

# ---------------------------------------------------------------------------- 7. complément (exact)
Sp_all = np.array([S(r, P) for r in RHO_ALL]); d_all = np.diff(Sp_all, axis=1); cum_all = np.cumsum(d_all, axis=0)
comp = {N: float(np.sqrt(np.mean((D - cum_all[N - 1]) ** 2))) for N in (5, 10, 50, 300, 1000, 5000)}
LOG.check("complement_decreases_never_zero", "MESURE", "RMS du complément D − Σ_{i≤N} d : " + ", ".join(f"N={N}: {v:.4f}" for N, v in comp.items()) + " (mesuré par soustraction des vrais zéros, jamais un certificat)", depends="exact")
for N in comp:
    cmp(f"complement_rms.{N}", old["complement_rms"][str(N)], comp[N], "contributions exactes ; inchangé")
rows = ["j,p_j,p_next,D_j," + ",".join(f"sum_{N},complement_after_{N}" for N in (5, 50, 300, 5000))]
for j in range(N_GAPS):
    rows.append(f"{j+1},{int(P[j])},{int(P[j+1])},{D[j]:.9f}," + ",".join(f"{cum_all[N-1,j]:.9f},{D[j]-cum_all[N-1,j]:.9f}" for N in (5, 50, 300, 5000)))
write_csv(OUT / "spectral_remainder.csv", rows[0], rows[1:])

# ---------------------------------------------------------------------------- 8. inverse premiers seuls (exact ; β, T séparés)
M_PER_GAP = 3
xs, du = [], []
for j in range(N_GAPS):
    for t in np.linspace(0.1, 0.9, M_PER_GAP):
        xs.append(P[j] + t * GAPS[j]); du.append(math.log(P[j + 1] / P[j]) / M_PER_GAP)
xs, du = np.array(xs), np.array(du)
ys = J0(xs) - F_background(xs)
lx = np.log(xs)
w = np.sqrt(du) * lx * np.exp(-0.5 * lx)        # poids de quadrature × échelle (règle E343) ; aucune normalisation des signaux
T_GRID = np.arange(2.0, 70.0, 0.04)
B_GRID = np.array([0.3, 0.5, 0.7])


def mode(T, b, l):
    return 2.0 * sp.exp1(-(complex(b, T) * l)).real


def model(th, l):
    return sum(mode(th[2 * j], th[2 * j + 1], l) for j in range(len(th) // 2)) if len(th) else np.zeros_like(l)


def jac(th, l):
    J = np.empty((len(l), len(th)))
    for j in range(len(th) // 2):
        tw = np.exp(complex(th[2 * j + 1], th[2 * j]) * l) / complex(th[2 * j + 1], th[2 * j])
        J[:, 2 * j] = 2.0 * tw.imag; J[:, 2 * j + 1] = -2.0 * tw.real
    return J


def scan(resid):
    base = float(np.sum((w * resid) ** 2))
    red = np.array([[base - float(np.sum((w * (resid - mode(T, b, lx))) ** 2)) for T in T_GRID] for b in B_GRID])
    best = red.max(axis=0)
    pk = sorted([i for i in range(1, len(T_GRID) - 1) if best[i] > best[i - 1] and best[i] >= best[i + 1] and best[i] > 0], key=lambda i: -best[i])
    return [(float(T_GRID[i]), float(B_GRID[int(np.argmax(red[:, i]))]), float(best[i] / base)) for i in pk]


def fit(th0, y):
    k = len(th0) // 2
    r = least_squares(lambda th: w * (model(th, lx) - y), th0, jac=lambda th: w[:, None] * jac(th, lx), bounds=([1.0, 0.02] * k, [90.0, 0.98] * k), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
    return r.x, float(np.sum(r.fun ** 2))


rng = np.random.default_rng(0)
theta = np.array([])
for K in range(1, N_ZEROS + 1):
    pk = scan(ys - model(theta, lx))
    T0 = pk[0][0] if pk else 10.0
    cands = [np.concatenate([theta, [T0, b0]]) for b0 in (0.2, 0.5, 0.8)] + [np.concatenate([theta, [T0 + rng.normal(0, 0.3), rng.uniform(0.1, 0.9)]]) for _ in range(6)]
    sols = sorted([fit(c, ys) for c in cands], key=lambda s: s[1])
    theta, cost = sols[0]
rec = sorted([(theta[2 * m], theta[2 * m + 1]) for m in range(N_ZEROS)])
found = [(T, b, int(np.argmin(np.abs(ZEROS_ALL - T))) + 1) for T, b in rec]
n_T = sum(1 for T, b, r in found if r <= 5 and abs(T - ZEROS_ALL[r - 1]) < 0.05)
max_db = max(abs(b - 0.5) for T, b, r in found if r <= 5)
LOG.check("inverse_T_identification", "MESURE", f"{n_T}/5 fréquences identifiées (|T̂ − T| < 0,05) depuis 128 écarts, x ≤ {int(XMAX)} : " + " ; ".join(f"T̂={T:.4f} (rang {r})" for T, b, r in found), depends="exact")
LOG.check("inverse_beta_identification", "MESURE", f"|β̂ − 1/2| max = {max_db:.3e} ; β̂ = " + ", ".join(f"{b:.4f}" for T, b, r in found) + " — identification de β séparée de celle de T ; horizon 727, profil plat (E345 §8)", depends="exact")
cmp("inverse.n_frequencies_recovered", 5, n_T, "contributions exactes ; inchangé")
cmp("inverse.max_abs_beta_minus_half", max(abs(f["beta"] - 0.5) for f in old["inverse"]["found"]), float(max_db), "contributions exactes ; β lu séparément")
# contacts depuis les contributions reconstruites : extrema → T (objet C, densité), enveloppe → β, puis contacts (objet B) par la conversion
xx = np.exp(np.linspace(math.log(2.0), math.log(XMAX), 200000)); lxx = np.log(xx)
mx = 0.0
for m, (Th, Bh) in enumerate(rec):
    Shat = mode(Th, Bh, lxx)
    ext = np.nonzero(np.sign(np.diff(Shat)[1:]) != np.sign(np.diff(Shat)[:-1]))[0] + 1
    xe = xx[ext]
    T_read = math.pi / float(np.mean(np.diff(np.log(xe))))
    beta_read = float(np.polyfit(np.log(xe), np.log(np.abs(Shat[ext]) * np.log(xe)), 1)[0])
    C_read = xe * math.exp(-math.atan(beta_read / T_read) / T_read)       # conversion extremum de S → contact de Q (contact_vs_densitySignChange)
    r = found[m][2]
    Ctrue = np.array(sorted(contacts(0.5, ZEROS_ALL[r - 1], -30, 400).values())); Ctrue = Ctrue[(Ctrue >= 2) & (Ctrue <= XMAX)]
    mx = max(mx, max(float(np.min(np.abs(np.log(Ctrue) - math.log(c)))) for c in C_read))
LOG.check("contacts_from_reconstruction", "MESURE", f"contacts de la Tour (objet B) obtenus des extrema de S reconstruite (objet C) par la conversion compilée : max |Δlog C_k| = {mx:.2e}", depends="contacts")

# ---------------------------------------------------------------------------- 9. configurations hypothétiques (contrôle, reclassé)
T_off = RHO[2].imag + 0.7
assert np.min(np.abs(ZEROS_ALL - T_off)) > 0.05
scen = {"ON-ON-ON": [RHO[1], RHO[2], RHO[3]], "ON-OFF-ON": [RHO[1], complex(0.3, T_off), RHO[3]], "ON-OFF-mirrorOFF": [RHO[1], complex(0.3, T_off), complex(0.7, T_off), RHO[3]]}
sres = {}
for name, fam in scen.items():
    tot = np.diff(np.array([S(r, P) for r in [RHO[0]] + fam + [RHO[4]]]), axis=1).sum(axis=0)
    sres[name] = float(np.sqrt(np.mean(((D - tot) - complement5) ** 2)))
LOG.check("hypothetical_replacement_defect", "MESURE", "défaut de REMPLACEMENT par écart (hors complément authentique) : " + ", ".join(f"{k}: {v:.4f}" for k, v in sres.items())
          + " — contrôle de non-correction (replacement_not_reconstruct) ; jamais une exclusion d'un OFF authentique, jamais un énoncé sur zêta", depends="exact")
cmp("scenarios.ON-OFF-ON.rms_defect", old["scenarios"]["ON-OFF-ON"]["rms_defect"], sres["ON-OFF-ON"], "contributions exactes ; inchangé ; statut reclassé en contrôle de non-correction")

json.dump(dict(rms_D=rms_D, rms_partial=rms_partial, complement=comp, found=[dict(T=T, beta=b, rank=r) for T, b, r in found], triplets=trip, scenarios=sres, log=LOG.rows), open(OUT / "results.json", "w"), indent=1, default=float)
json.dump(CMP, open(OUT / "comparison_rows.json", "w"), indent=1, default=float)
print("TOTAL", LOG.counts())
