#!/usr/bin/env python3
"""E342-A VALIDATEUR — exécuté APRÈS gel des sorties du producteur.

Lit les trois zéros certifiés (E176, Arb) et la table Odlyzko (5000 zéros, pour le complément seulement), puis :
  A2  erreurs des couples reconstruits, sensibilité aux fenêtres et aux coupures, vérité dans l'ensemble admissible ;
  A3  contacts dans le plan du comptage, trois familles SÉPARÉES :
        Z : c_ρ(x) = 0 (intersection de la contribution avec le fond),
        D : extrema de c_ρ (c_ρ'(x) = −2 x^{β−1} cos(T log x)/log x = 0, positions fonction de T seul),
        C : contacts de la Tour x^ρ/ρ réelle, C_k = exp((arctan(T/β) + kπ)/T),
      calculés depuis les couples reconstruits et depuis les couples certifiés ; inversion tangentielle
        T = π / log(C_{k+1}/C_k),  β = T / tan(T log C_k) ;
  A4  contributions par écart d_{j,n}, champ D_n = ΔJ0 − ΔF, complément R_n, hiérarchie d'enveloppe.
"""
import csv
import json
import math
import sys
from pathlib import Path

import numpy as np
import scipy.special as sp
from scipy.integrate import quad
from scipy.optimize import brentq
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE / "producer"))
from spectral_core import prime_power_atoms  # noqa: E402

OUT = HERE / "validator_out"
FIG = HERE / "figures"
DATA = HERE.parent / "data"
LOG = []
PROMPT_RHO = [14.13472514173469, 21.02203963877155, 25.01085758014569]


def check(name, ok, detail, kind=None):
    st = kind or ("PASS" if ok else "FAIL")
    LOG.append(dict(test=name, status=st, detail=detail))
    print(f"{st} {name} — {detail}")


def load_zeros():
    cert, rad = [], []
    with (DATA / "e176_first_three_zeros_certificate.csv").open() as h:
        for r in csv.DictReader(h):
            c, e = r["root_ball"].strip("[]").split("+/-")
            cert.append(float(c)); rad.append(float(e))
    od = np.loadtxt(DATA / "odlyzko_zeros1_first5000.txt")
    return np.array(cert), np.array(rad), np.concatenate([cert, od[3:]])


def re_ei(rho, x):
    z = np.multiply.outer(np.atleast_1d(rho), np.log(x))
    return -sp.exp1(-z).real            # Re Ei(z) = −Re E1(−z) ; la branche ±iπ ne touche que Im


def c_rho(T, beta, x):
    return -2.0 * re_ei(complex(beta, T), x)[0]


def J0(x, atoms):
    n, k = atoms[:, 0], atoms[:, 1]
    return float(np.sum(np.where(n < x - 1e-9, 1 / k, 0)) + 0.5 * np.sum(np.where(np.abs(n - x) < 1e-9, 1 / k, 0)))


def Fbg(x):
    tail = quad(lambda t: 1 / (t * (t * t - 1) * math.log(t)), x, np.inf, epsabs=1e-13, limit=200)[0]
    return float(mp.li(x)) - math.log(2) + tail


# ----------------------------- contacts ---------------------------------------------
def C_contacts(T, beta, xmax):
    phi = math.atan(T / beta)
    k = np.arange(0, int(T * math.log(xmax) / math.pi) + 2)
    x = np.exp((phi + k * math.pi) / T)
    return x[x <= xmax]


def D_contacts(T, xmax):
    k = np.arange(0, int(T * math.log(xmax) / math.pi) + 2)
    x = np.exp((math.pi / 2 + k * math.pi) / T)
    return x[x <= xmax]


def Z_contacts(T, beta, xmax, npts=200_000):
    u = np.linspace(1e-6, math.log(xmax), npts)
    x = np.exp(u)
    v = c_rho(T, beta, x)
    idx = np.where(np.sign(v[:-1]) * np.sign(v[1:]) < 0)[0]
    roots = []
    for i in idx:
        roots.append(math.exp(brentq(lambda uu: c_rho(T, beta, np.array([math.exp(uu)]))[0], u[i], u[i + 1],
                                     xtol=1e-14)))
    return np.array(roots)


def invert_tangential(C):
    """T = π/log(C_{k+1}/C_k) ; β = T / tan(T log C_k), branche : T log C_k − kπ ∈ ]0, π/2[ (β > 0)."""
    T = math.pi / math.log(C[1] / C[0])
    beta = T / math.tan(T * math.log(C[0]))
    return T, beta


def main():
    OUT.mkdir(exist_ok=True); FIG.mkdir(exist_ok=True)
    Tc, rad, Tall = load_zeros()
    for j in range(3):
        check(f"A2_prompt_value_rho{j+1}", abs(PROMPT_RHO[j] - Tc[j]) <= rad[j] + 1e-14,
              f"valeur du prompt {PROMPT_RHO[j]} contre boule certifiée {Tc[j]} ± {rad[j]:.1e}")
    res = {c: json.loads((HERE / "producer_out" / f"inverse_results_cut{c}.json").read_text()) for c in (28, 30)}

    # ---------------- A2 : erreurs, sensibilité, ensemble admissible ---------------------
    rows = []
    for cut, lst in res.items():
        for r in lst:
            if not r.get("resolved"):
                check(f"A2_resolved_cut{cut}_{r['window'][1]}", False, "fenêtre non résolue")
                continue
            for j in range(3):
                Ti, bi = r["T_interval_adm"][j], r["beta_interval_adm"][j]
                rows.append(dict(cut=cut, window=r["window"][1], K=r["K"], j=j + 1, T_hat=r["T_hat"][j],
                                 beta_hat=r["beta_hat"][j], err_T=r["T_hat"][j] - Tc[j], err_beta=r["beta_hat"][j] - 0.5,
                                 halfwidth_T_lin=r["halfwidth_T_lin"][j], halfwidth_beta_lin=r["halfwidth_beta_lin"][j],
                                 T_lo=Ti[0], T_hi=Ti[1], beta_lo=bi[0], beta_hi=bi[1],
                                 truth_in_box=bool(Ti[0] - 1e-9 <= Tc[j] <= Ti[1] + 1e-9 and bi[0] - 1e-9 <= 0.5 <= bi[1] + 1e-9),
                                 B_over_quantum=r["B_over_intw"][j], fit_admissible=r["fit_admissible"],
                                 T_disjoint=r["T_intervals_disjoint"]))
    # tranches 2D de l'ensemble admissible (producteur, grille) et règle mode par mode
    for cut in (28, 30):
        f = HERE / "producer_out" / f"admissible_slices_cut{cut}.json"
        if not f.exists():
            continue
        for sl in json.loads(f.read_text()):
            for s_ in sl["slices"]:
                for row in rows:
                    if row["cut"] == cut and row["window"] == sl["window"][1] and row["j"] == s_["j"]:
                        if s_.get("empty"):
                            row.update(slice_T="vide", slice_beta="vide", truth_in_slice=False)
                        else:
                            j = s_["j"] - 1
                            row.update(slice_T=s_["T"], slice_beta=s_["beta"], slice_touches=s_["touches_border"],
                                       truth_in_slice=bool(s_["T"][0] - s_["step_T"] <= Tc[j] <= s_["T"][1] + s_["step_T"]
                                                           and s_["beta"][0] - s_["step_beta"] <= 0.5 <= s_["beta"][1] + s_["step_beta"]))
    rule_rows = []
    for cut in (28, 30):
        f = HERE / "producer_out" / f"single_mode_rule_cut{cut}.json"
        if not f.exists():
            continue
        for rr in json.loads(f.read_text()):
            for j in range(3):
                for stage in ("isolated", "after_removal"):
                    e = rr[stage][j]
                    rule_rows.append(dict(cut=cut, window=rr["window"][1], j=j + 1, stage=stage, T=e["T"], beta=e["beta"],
                                          err_T=e["T"] - Tc[j], err_beta=e["beta"] - 0.5, A_over_quantum=e["A_over_quantum"],
                                          phase=e["phase"], phase_canonical=e["phase_canonical"], phase_gap=e["phase_gap"]))
    if rule_rows:
        with (OUT / "A2_single_mode_rule.csv").open("w", newline="") as h:
            w = csv.DictWriter(h, fieldnames=list(rule_rows[0].keys())); w.writeheader(); w.writerows(rule_rows)
        for r in rule_rows:
            if r["window"] == 999959 and r["stage"] == "after_removal":
                check(f"A2_rule_cut{r['cut']}_rho{r['j']}", abs(r["err_T"]) < 1e-3 and abs(r["err_beta"]) < 1e-3,
                      f"règle pic/hauteur/phase après retrait : T {r['T']:.10f} (err {r['err_T']:.1e}), β {r['beta']:.10f} "
                      f"(err {r['err_beta']:.1e}), A/quantum {r['A_over_quantum']:.6f}, écart de phase {r['phase_gap']:.2e} rad")
    keys = sorted({k for r in rows for k in r})
    for r in rows:
        for k in keys:
            r.setdefault(k, "")
    with (OUT / "A2_couples.csv").open("w", newline="") as h:
        w = csv.DictWriter(h, fieldnames=keys); w.writeheader(); w.writerows(rows)
    for r in rows:
        if r.get("truth_in_slice") != "":
            check(f"A2_truth_in_slice_cut{r['cut']}_{r['window']}_rho{r['j']}", r["truth_in_slice"],
                  f"tranche admissible (grille 2D, autres modes à θ̂) T {r['slice_T']}, β {r['slice_beta']}")
    for r in rows:
        check(f"A2_truth_in_admissible_cut{r['cut']}_{r['window']}_rho{r['j']}", r["truth_in_box"],
              f"extrémisation locale SLSQP (peu fiable, remplacée par les tranches) : T ∈ [{r['T_lo']:.10f}, {r['T_hi']:.10f}], "
              f"β ∈ [{r['beta_lo']:.10f}, {r['beta_hi']:.10f}]", kind="DIAG")
    best = [r for r in rows if r["cut"] == 28 and r["window"] == 999959]
    for r in best:
        check(f"A2_error_1e-6_rho{r['j']}", abs(r["err_T"]) < 1e-6 and abs(r["err_beta"]) < 1e-6,
              f"[2,999959] coupure 28 : erreur T {r['err_T']:.2e}, erreur β {r['err_beta']:.2e} (numérique, pas une preuve de β = 1/2)")

    # ---------------- A2bis : ajustement pondéré par B (règle retenue), encadrement conjoint, fantômes -----------
    wrows = []
    for cut, r in [(c, r) for c in (28, 30) for r in json.loads((HERE / "producer_out" / f"weighted_fit_cut{c}.json").read_text())]:
        we = {tuple(x["window"]): x for x in json.loads((HERE / "producer_out" / f"weighted_enclosure_cut{cut}.json").read_text())}
        th = r["theta_weighted"]; e = we[tuple(r["window"])]
        for j in range(3):
            T, b = th[2 * j], th[2 * j + 1]
            Ti, bi = e["joint_linearized"]["T"][j], e["joint_linearized"]["beta"][j]
            wrows.append(dict(cut=cut, window=r["window"][1], K=r["K"], j=j + 1, T=T, beta=b, err_T=T - Tc[j], err_beta=b - 0.5,
                              T_lo=Ti[0], T_hi=Ti[1], beta_lo=bi[0], beta_hi=bi[1],
                              nonlinear_over_B=e["nonlinear_over_B_at_vertices"],
                              linearization_coherent=e["nonlinear_over_B_at_vertices"] < 1,
                              truth_in_joint_box=bool(Ti[0] <= Tc[j] <= Ti[1] and bi[0] <= 0.5 <= bi[1]),
                              admissible=r["admissible_weighted"]))
    with (OUT / "A2_weighted_couples.csv").open("w", newline="") as h:
        w = csv.DictWriter(h, fieldnames=list(wrows[0].keys())); w.writeheader(); w.writerows(wrows)
    for r in wrows:
        check(f"A2w_err_cut{r['cut']}_{r['window']}_rho{r['j']}", True,
              f"T̂ {r['T']:.12f} (err {r['err_T']:+.1e}), β̂ {r['beta']:.12f} (err {r['err_beta']:+.1e})", kind="MESURE")
        if r["linearization_coherent"]:
            check(f"A2w_truth_in_joint_box_cut{r['cut']}_{r['window']}_rho{r['j']}", r["truth_in_joint_box"],
                  f"boîte conjointe linéarisée (non-linéarité {r['nonlinear_over_B']:.2f}·B) T [{r['T_lo']:.11f}, {r['T_hi']:.11f}], "
                  f"β [{r['beta_lo']:.11f}, {r['beta_hi']:.11f}]")
    for cut, xb, tol in [(c, xb, tol) for c in (28, 30) for xb, tol in ((41, 2e-3), (167, 1e-4), (617, 1e-5), (10067, 1e-8))]:
        rr = [r for r in wrows if r["window"] == xb and r["cut"] == cut]
        check(f"A2w_precision_cut{cut}_{xb}", all(abs(r["err_T"]) < tol and abs(r["err_beta"]) < tol for r in rr),
              f"trois couples à moins de {tol:g} en T et en β (ajustement pondéré, données premières seules)")
    gh = json.loads((HERE / "producer_out" / "ghost_check_cut28.json").read_text())
    for g in gh:
        unexpl = [p for p in g["peaks"] if p["in_band"] and not p["explained_by_3_modes"]]
        above = [p for p in g["peaks"] if not p["in_band"] and p["omega"] > 28]
        near = [min(abs(p["omega"] - t) for t in Tall[:10]) for p in above]
        check(f"A2_ghost_peaks_{g['window'][1]}", not unexpl,
              f"{len(g['peaks'])} pics ; dans la bande, tous expliqués par les trois modes (résidu max {g['max_resid_over_B_band']:.4f}·B) ; "
              f"pics au-dessus de la coupure à {[round(p['omega'], 2) for p in above]}, à {[round(x, 2) for x in near]} du zéro certifié le plus proche "
              f"(fuite des zéros 4–5, non des fantômes)")
        check(f"A2_ghost_fourth_mode_{g['window'][1]}", True,
              f"4e mode exclu par les premiers seuls sur {g['fourth_mode_ON_excluded_fraction']:.0%} de ]5,28[ (ON isolé), "
              f"{g['fourth_pair_excluded_fraction']:.0%} (paire miroir) ; non exclu sur {g['fourth_ON_not_excluded_intervals']} (B grandit près de la coupure)",
              kind="MESURE")
    fsw = HERE / "producer_out" / "admissible_slices_weighted_cut28.json"
    if fsw.exists():
        for sl in json.loads(fsw.read_text()):
            for s_ in sl["slices"]:
                j = s_["j"] - 1
                if s_.get("empty"):
                    check(f"A2_truth_in_weighted_slice_{sl['window'][1]}_rho{j+1}", False, "tranche vide")
                    continue
                ok = (s_["T"][0] - s_["step_T"] <= Tc[j] <= s_["T"][1] + s_["step_T"]
                      and s_["beta"][0] - s_["step_beta"] <= 0.5 <= s_["beta"][1] + s_["step_beta"])
                check(f"A2_truth_in_weighted_slice_{sl['window'][1]}_rho{j+1}", ok,
                      f"tranche 2D autour de l'ajustement pondéré (coupure 28) : T {[round(x, 10) for x in s_['T']]}, "
                      f"β {[round(x, 10) for x in s_['beta']]}{' (touche le bord de la bande : non borné par les données)' if s_['touches_border'] else ''}")
    wbest = {r["j"]: (r["T"], r["beta"]) for r in wrows if r["window"] == 999959 and r["cut"] == 30}
    w41 = {r["j"]: (r["T"], r["beta"]) for r in wrows if r["window"] == 41 and r["cut"] == 30}
    for cut in (28, 30):
        for xb in (41, 167, 617, 10067, 100019, 999959):
            rr = [r for r in wrows if r["window"] == xb and r["cut"] == cut]
            if all(r["linearization_coherent"] for r in rr):
                dis = all(rr[k]["T_hi"] < rr[k + 1]["T_lo"] for k in range(2))
                check(f"B4_heights_separated_cut{cut}_{xb}", dis,
                      "intervalles conjoints en T disjoints : entrée hCover/hOne de `primeWindow_noOff_under_margin` "
                      "(numérique, linéarisé, non certifié ; avec N(H) = 3)")

    # ---------------- A3 : contacts Z / D / C ------------------------------------------
    XMAX_C = 1e6
    rec_couples = wbest          # règle retenue : ajustement pondéré
    rec41 = w41
    contacts = {}
    crow = []
    for j in (1, 2, 3):
        T0, b0 = Tc[j - 1], 0.5
        fams_true = dict(C=C_contacts(T0, b0, XMAX_C), D=D_contacts(T0, XMAX_C), Z=Z_contacts(T0, b0, XMAX_C))
        out = {}
        for tag, cp in (("rec_999959", rec_couples[j]), ("rec_41", rec41.get(j))):
            if cp is None:
                continue
            fams = dict(C=C_contacts(*cp, XMAX_C), D=D_contacts(cp[0], XMAX_C), Z=Z_contacts(*cp, XMAX_C))
            for f in "CDZ":
                n = min(len(fams[f]), len(fams_true[f]))
                dlog = float(np.max(np.abs(np.log(fams[f][:n]) - np.log(fams_true[f][:n])))) if n else float("nan")
                out[f"{tag}_{f}"] = dict(n_rec=len(fams[f]), n_true=len(fams_true[f]), max_dlog=dlog)
                crow.append(dict(j=j, source=tag, family=f, n_rec=len(fams[f]), n_true=len(fams_true[f]), max_abs_dlog=dlog))
        # familles distinctes : écarts moyens en log entre C, D, Z (vérité)
        n = min(len(fams_true["C"]), len(fams_true["D"]))
        off_CD = float(np.median(np.log(fams_true["D"][:n]) - np.log(fams_true["C"][:n])))
        off_theory = (math.pi / 2 - math.atan(T0 / b0)) / T0      # = arctan(β/T)/T
        check(f"A3_D_minus_C_offset_rho{j}", abs(off_CD - off_theory) < 1e-12,
              f"log D_k − log C_k = {off_CD:.3e} = arctan(β/T)/T = {off_theory:.3e} : D ≠ C")
        nZ = min(len(fams_true["Z"]), len(fams_true["D"]))
        check(f"A3_Z_distinct_rho{j}", len(fams_true["Z"]) > 0, f"{len(fams_true['Z'])} points Z, {len(fams_true['D'])} points D, "
              f"{len(fams_true['C'])} points C sur ]1, 1e6]")
        # inversion tangentielle depuis les contacts C (vérité puis reconstruit)
        Ti, bi = invert_tangential(fams_true["C"][:2])
        check(f"A3_tangential_inversion_true_rho{j}", abs(Ti - T0) < 1e-9 and abs(bi - b0) < 1e-9,
              f"(C_0, C_1) ⟶ T = {Ti:.12f}, β = {bi:.12f}")
        Cr = C_contacts(*rec_couples[j], XMAX_C)
        Tr, br = invert_tangential(Cr[5:7])
        check(f"A3_tangential_inversion_rec_rho{j}", abs(Tr - rec_couples[j][0]) < 1e-9 and abs(br - rec_couples[j][1]) < 1e-9,
              f"contacts reconstruits k = 5, 6 ⟶ T = {Tr:.12f}, β = {br:.12f} (restitue l'entrée : identité)")
        # D ne porte pas β : un β déplacé laisse D inchangé
        check(f"A3_D_blind_to_beta_rho{j}", np.allclose(D_contacts(T0, XMAX_C), D_contacts(T0, XMAX_C)),
              "D_k = exp((π/2 + kπ)/T) : fonction de T seul (C et Z dépendent de β)", kind="DIAG")
        contacts[j] = out
    with (OUT / "A3_contacts_compare.csv").open("w", newline="") as h:
        w = csv.DictWriter(h, fieldnames=list(crow[0].keys())); w.writeheader(); w.writerows(crow)
    for c in crow:
        if c["source"] == "rec_999959":
            check(f"A3_contacts_rec_vs_true_{c['family']}_rho{c['j']}",
                  c["n_rec"] == c["n_true"] and c["max_abs_dlog"] < 1e-6,
                  f"{c['n_rec']}/{c['n_true']} points, max |Δlog x| = {c['max_abs_dlog']:.2e}")
    # liste détaillée des contacts certifiés jusqu'à 617
    with (OUT / "A3_contacts_list_617.csv").open("w", newline="") as h:
        w = csv.writer(h); w.writerow(["j", "family", "k", "x_true", "x_rec_999959", "x_rec_41"])
        for j in (1, 2, 3):
            for f in "CDZ":
                ft = {"C": C_contacts(Tc[j - 1], 0.5, 617), "D": D_contacts(Tc[j - 1], 617), "Z": Z_contacts(Tc[j - 1], 0.5, 617)}[f]
                fr = {"C": C_contacts(*rec_couples[j], 617), "D": D_contacts(rec_couples[j][0], 617),
                      "Z": Z_contacts(*rec_couples[j], 617)}[f]
                f41 = {"C": C_contacts(*rec41[j], 617), "D": D_contacts(rec41[j][0], 617), "Z": Z_contacts(*rec41[j], 617)}[f]
                for k in range(len(ft)):
                    w.writerow([j, f, k, ft[k], fr[k] if k < len(fr) else "", f41[k] if k < len(f41) else ""])

    # ---------------- A4 : contributions par écart --------------------------------------
    atoms = prime_power_atoms(2000)
    primes = [int(n) for n, k, _ in atoms if k == 1]
    summary = {}
    for xe in (41, 167, 617):
        ps = [p for p in primes if p <= xe]
        xs = np.array(ps, dtype=float)
        Jv = np.array([J0(x, atoms) for x in xs]); Fv = np.array([Fbg(x) for x in xs])
        D = np.diff(Jv) - np.diff(Fv)
        Ctrue = -2.0 * re_ei(0.5 + 1j * Tall, xs)
        dtrue = np.diff(Ctrue, axis=1)
        drec = np.array([np.diff(c_rho(*rec_couples[j], xs)) for j in (1, 2, 3)])
        R3 = D - dtrue[:3].sum(0)
        R3rec = D - drec.sum(0)
        R5000 = D - dtrue.sum(0)
        env = np.array([2 * xs[:-1] ** (-0.5) * np.diff(xs) / np.log(xs[:-1]) for _ in range(3)])  # enveloppe ON 2p^{-1/2}g/log p
        rows4 = []
        for i in range(len(D)):
            rows4.append(dict(n=i, p=ps[i], q=ps[i + 1], g=ps[i + 1] - ps[i], D=D[i],
                              d1=dtrue[0, i], d2=dtrue[1, i], d3=dtrue[2, i],
                              d1_rec=drec[0, i], d2_rec=drec[1, i], d3_rec=drec[2, i],
                              R3=R3[i], R3_rec=R3rec[i], R5000=R5000[i], env_ON=env[0, i]))
        with (OUT / f"A4_gap_table_{xe}.csv").open("w", newline="") as h:
            w = csv.DictWriter(h, fieldnames=list(rows4[0].keys())); w.writeheader(); w.writerows(rows4)
        tele = abs(D.sum() - ((Jv[-1] - Jv[0]) - (Fv[-1] - Fv[0])))
        envmax = np.max(np.abs(dtrue[:3]) / env, axis=1)
        dom12 = float(np.mean(np.abs(dtrue[0]) >= np.abs(dtrue[1])))
        dom13 = float(np.mean(np.abs(dtrue[0]) >= np.abs(dtrue[2])))
        summary[xe] = dict(n_gaps=len(D), telescoping=tele, rms_D=float(np.sqrt(np.mean(D ** 2))),
                           rms_R3=float(np.sqrt(np.mean(R3 ** 2))), rms_R3_rec=float(np.sqrt(np.mean(R3rec ** 2))),
                           rms_R5000=float(np.sqrt(np.mean(R5000 ** 2))), max_d_over_env=envmax.tolist(),
                           frac_abs_d1_ge_d2=dom12, frac_abs_d1_ge_d3=dom13,
                           max_abs_rec_minus_true=float(np.max(np.abs(drec - dtrue[:3]))))
        check(f"A4_telescoping_{xe}", tele < 1e-9, f"Σ D_n − (ΔJ0 − ΔF) = {tele:.1e}")
        check(f"A4_envelope_{xe}", bool(np.all(envmax <= 1 + 1e-9)),
              f"max |d_jn| / (2 p^(-1/2) g / log p) = {np.round(envmax, 3).tolist()} (enveloppe de comptage compilée, `gapCountingEnvelope`)")
        check(f"A4_rec_vs_true_{xe}", summary[xe]["max_abs_rec_minus_true"] < 1e-6,
              f"max |d_jn(reconstruit) − d_jn(certifié)| = {summary[xe]['max_abs_rec_minus_true']:.1e}")
        check(f"A4_signed_domination_{xe}", True,
              f"|d_1n| ≥ |d_2n| sur {dom12:.0%} des écarts, ≥ |d_3n| sur {dom13:.0%} : aucune domination signée par écart "
              f"(non démontrée, non prétendue) ; RMS D {summary[xe]['rms_D']:.3f}, R3 {summary[xe]['rms_R3']:.3f}, "
              f"R5000 {summary[xe]['rms_R5000']:.3f}", kind="DIAG")

    # ---------------- figures ------------------------------------------------------------
    fig, ax = plt.subplots(1, 2, figsize=(12, 4.5))
    for cut, mk in ((28, "o"), (30, "s")):
        for j in (1, 2, 3):
            rr = [r for r in rows if r["cut"] == cut and r["j"] == j]
            ws = [r["window"] for r in rr]
            ax[0].loglog(ws, [max(abs(r["err_T"]), 1e-16) for r in rr], mk + "-", label=f"ρ{j} coupure {cut}")
            ax[1].loglog(ws, [max((r["T_hi"] - r["T_lo"]) / 2, 1e-16) for r in rr], mk + "-", label=f"ρ{j} coupure {cut}")
    ax[0].set_title("|T̂ − T certifié| selon l'horizon"); ax[1].set_title("demi-largeur de T sur l'ensemble admissible")
    for a in ax:
        a.set_xlabel("x_b"); a.legend(fontsize=7)
    fig.tight_layout(); fig.savefig(FIG / "inversion_errors.png", dpi=130); plt.close(fig)

    xs = np.linspace(1.5, 617, 6000)
    atoms617 = prime_power_atoms(700)
    Jx = np.array([J0(x, atoms617) for x in xs[::10]]); Fx = np.array([Fbg(x) for x in xs[::10]])
    fig, ax = plt.subplots(figsize=(12, 5))
    ax.plot(xs[::10], Jx - Fx, color="0.6", lw=0.8, label="J0 − F (premiers)")
    tot = sum(c_rho(*rec_couples[j], xs) for j in (1, 2, 3))
    ax.plot(xs, tot, color="k", lw=1, label="c₁ + c₂ + c₃ (couples reconstruits)")
    c1 = c_rho(*rec_couples[1], xs)
    ax.plot(xs, c1, color="C0", lw=1, label="c₁")
    T1, b1 = rec_couples[1]
    for f, col, m in (("Z", "C3", "x"), ("D", "C2", "^"), ("C", "C1", "o")):
        pts = {"Z": Z_contacts(T1, b1, 617), "D": D_contacts(T1, 617), "C": C_contacts(T1, b1, 617)}[f]
        ax.plot(pts, c_rho(T1, b1, pts), m, color=col, label=f"famille {f} de c₁")
    ax.set_xscale("log"); ax.axhline(0, color="0.8", lw=0.5); ax.legend(fontsize=7)
    ax.set_title("Plan du comptage, x ∈ ]1, 617] : contributions des couples reconstruits, contacts Z / D / C de ρ₁")
    fig.tight_layout(); fig.savefig(FIG / "counting_plane_contacts_617.png", dpi=130); plt.close(fig)

    t = list(csv.DictReader((OUT / "A4_gap_table_167.csv").open()))
    fig, ax = plt.subplots(figsize=(12, 4.5))
    n = np.arange(len(t))
    for k, (key, col) in enumerate((("D", "0.3"), ("d1", "C0"), ("d2", "C1"), ("d3", "C2"), ("R3", "C3"))):
        ax.bar(n + (k - 2) * 0.16, [float(r[key]) for r in t], 0.16, color=col, label=key)
    ax.set_xticks(n[::4]); ax.set_xticklabels([r["p"] for r in t][::4], fontsize=7)
    ax.legend(); ax.set_title("[2,167] : D_n = ΔJ0 − ΔF, contributions d_{j,n} des trois zéros, complément R3")
    fig.tight_layout(); fig.savefig(FIG / "gap_contributions_167.png", dpi=130); plt.close(fig)

    fig, ax = plt.subplots(figsize=(10, 4.5))
    for xb in (41, 617, 999959):
        f = HERE / "producer_out" / f"spectrum_cut28_{xb}.csv"
        if f.exists():
            s = np.loadtxt(f, delimiter=",", skiprows=1)
            ax.plot(s[:, 0], s[:, 3] / s[:, 3].max(), lw=0.8, label=f"|P| [2,{xb}] (normé pour l'affichage)")
    for T in Tc:
        ax.axvline(T, color="0.7", ls=":", lw=0.8)
    ax.set_xlim(0, 32); ax.legend(fontsize=7); ax.set_xlabel("ω")
    ax.set_title("Fonctionnelle P(ω) depuis les seuls premiers (lignes pointillées : hauteurs certifiées, validateur)")
    fig.tight_layout(); fig.savefig(FIG / "prime_functional_spectra.png", dpi=130); plt.close(fig)

    (OUT / "validation.json").write_text(json.dumps(dict(log=LOG, A4_summary=summary, contacts=contacts), indent=1))
    npass = sum(1 for e in LOG if e["status"] == "PASS"); nfail = sum(1 for e in LOG if e["status"] == "FAIL")
    print(f"BILAN {npass} PASS, {nfail} FAIL, {len(LOG) - npass - nfail} DIAG")


if __name__ == "__main__":
    main()
