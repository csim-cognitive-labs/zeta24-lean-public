#!/usr/bin/env python3
"""E342 — génère TABLES.md et JOURNAL_PASS_FAIL.md depuis les sorties gelées (aucune transcription à la main)."""
import csv
import json
from pathlib import Path

H = Path(__file__).resolve().parent
V, P = H / "validator_out", H / "producer_out"
TC = [14.134725141734694, 21.022039638771555, 25.010857580145689]


def f(x, n=12):
    return f"{float(x):.{n}f}"


def e(x):
    return f"{float(x):+.1e}"


L = ["# E342-A — tables générées (make_tables.py)", ""]
L += ["## 1. Couples reconstruits depuis les seuls premiers — ajustement pondéré par B(ω) (règle retenue)", "",
      "Valeurs certifiées (validateur seulement) : T = 14.13472514173469, 21.02203963877155, 25.01085758014569 ; β = 1/2.", "",
      "| coupure | fenêtre | K | zéro | T̂ | erreur T | β̂ | erreur β | boîte conjointe T | boîte conjointe β | non-lin./B | vérité dans la boîte |",
      "|---|---|---|---|---|---|---|---|---|---|---|---|"]
for r in csv.DictReader((V / "A2_weighted_couples.csv").open()):
    coh = float(r["nonlinear_over_B"]) < 1
    L.append(f"| {r['cut']} | [2,{r['window']}] | {r['K']} | ρ{r['j']} | {f(r['T'])} | {e(r['err_T'])} | {f(r['beta'])} | {e(r['err_beta'])} | "
             f"[{f(r['T_lo'], 9)}, {f(r['T_hi'], 9)}] | [{f(r['beta_lo'], 9)}, {f(r['beta_hi'], 9)}] | {float(r['nonlinear_over_B']):.3f}"
             f"{'' if coh else ' (linéarisation non valide)'} | {r['truth_in_joint_box']} |")
L += ["", "## 2. Ajustement non pondéré (E341 reproduit, référence du diagnostic)", "",
      "| coupure | fenêtre | zéro | T̂ | erreur T | β̂ | erreur β | B/quantum | ajustement admissible |", "|---|---|---|---|---|---|---|---|---|"]
for r in csv.DictReader((V / "A2_couples.csv").open()):
    L.append(f"| {r['cut']} | [2,{r['window']}] | ρ{r['j']} | {f(r['T_hat'])} | {e(r['err_T'])} | {f(r['beta_hat'])} | {e(r['err_beta'])} | "
             f"{float(r['B_over_quantum']):.4f} | {r['fit_admissible']} |")
L += ["", "## 3. Règle mode par mode (pic → T, hauteur à coefficient canonique → β, phase → contrôle), coupure 28", "",
      "| fenêtre | zéro | étape | T | erreur T | β | erreur β | A/quantum | phase mesurée | phase canonique | écart de phase |",
      "|---|---|---|---|---|---|---|---|---|---|---|"]
for r in csv.DictReader((V / "A2_single_mode_rule.csv").open()):
    L.append(f"| [2,{r['window']}] | ρ{r['j']} | {'isolé' if r['stage'] == 'isolated' else 'après retrait des 2 autres'} | {f(r['T'], 10)} | "
             f"{e(r['err_T'])} | {f(r['beta'], 10)} | {e(r['err_beta'])} | {float(r['A_over_quantum']):.6f} | {float(r['phase']):.6f} | "
             f"{float(r['phase_canonical']):.6f} | {e(r['phase_gap'])} |")
L += ["", "## 4. Contacts Z / D / C sur ]1, 10⁶] : reconstruits contre certifiés", "",
      "| zéro | source | famille | points reconstruits | points certifiés | max |Δ log x| |", "|---|---|---|---|---|---|"]
for r in csv.DictReader((V / "A3_contacts_compare.csv").open()):
    L.append(f"| ρ{r['j']} | {r['source']} | {r['family']} | {r['n_rec']} | {r['n_true']} | {float(r['max_abs_dlog']):.2e} |")
val = json.loads((V / "validation.json").read_text())
L += ["", "## 5. Contributions par écart (plan du comptage) — résumé", "",
      "| fenêtre | écarts | RMS D_n | RMS R3 (certifiés) | RMS R3 (reconstruits) | RMS R5000 | max |d_jn|/enveloppe | |d1|≥|d2| | |d1|≥|d3| | max |d_rec − d_cert| |",
      "|---|---|---|---|---|---|---|---|---|---|"]
for k, s in val["A4_summary"].items():
    L.append(f"| [2,{k}] | {s['n_gaps']} | {s['rms_D']:.4f} | {s['rms_R3']:.4f} | {s['rms_R3_rec']:.4f} | {s['rms_R5000']:.4f} | "
             f"{', '.join(f'{x:.3f}' for x in s['max_d_over_env'])} | {s['frac_abs_d1_ge_d2']:.0%} | {s['frac_abs_d1_ge_d3']:.0%} | {s['max_abs_rec_minus_true']:.1e} |")
L += ["", "Tables complètes par écart : `validator_out/A4_gap_table_{41,167,617}.csv` (D, d1..d3 certifiés et reconstruits, R3, R5000, enveloppe).", ""]
gh = json.loads((P / "ghost_check_cut28.json").read_text())
L += ["## 6. Fantômes (coupure 28, ajustement pondéré)", "",
      "| fenêtre | pics de |P| | pics hors bande (> 28) | résidu max / B dans ]5,28[ | 4e mode ON exclu | paire exclue | zone non exclue |", "|---|---|---|---|---|---|---|"]
for g in gh:
    above = [round(p["omega"], 2) for p in g["peaks"] if not p["in_band"] and p["omega"] > 28]
    L.append(f"| [2,{g['window'][1]}] | {g['n_peaks']} | {above} | {g['max_resid_over_B_band']:.4f} | {g['fourth_mode_ON_excluded_fraction']:.0%} | "
             f"{g['fourth_pair_excluded_fraction']:.0%} | {g['fourth_ON_not_excluded_intervals']} |")
d = json.loads((V / "diag_rho3_leakage.json").read_text())
L += ["", "## 7. Diagnostic ρ3 à [2,999959] (coupure 28)", "",
      f"- retrait des zéros publiés 4..N de P puis réajustement : erreur T3 {d['999959']['0']['err_T3']:.2e} (N = 0) → "
      f"{d['999959']['1000']['err_T3']:.2e} (N = 1000) : la fuite n'est PAS la cause ;",
      f"- Gauss–Newton explicite sur les résidus pondérés : erreur T3 → {d['gauss_newton']['999959'][-1]['err_T3']:.2e}, pas résiduel "
      f"{d['gauss_newton']['999959'][-1]['step']:.1e} : cause = arrêt prématuré de least_squares (coût pondéré ~1e-12) puis plancher "
      "numérique (double précision, ~78 000 atomes, quadrature du fond).", ""]
(H / "TABLES.md").write_text("\n".join(L))

log = val["log"]
nc = json.loads((P / "noncircularity_log.json").read_text())["log"] if (P / "noncircularity_log.json").exists() else []
J = ["# E342 — journal PASS / FAIL / DIAG / MESURE (généré)", ""]
for src, entries in (("non-circularité", nc), ("validateur", log)):
    J.append(f"## {src}")
    for x in entries:
        J.append(f"- **{x['status']}** `{x['test']}` — {x['detail']}")
    J.append("")
cnt = {s: sum(1 for x in nc + log if x["status"] == s) for s in ("PASS", "FAIL", "DIAG", "MESURE")}
J.insert(1, f"Total : {cnt['PASS']} PASS, {cnt['FAIL']} FAIL, {cnt['DIAG']} DIAG, {cnt['MESURE']} MESURE.")
(H / "JOURNAL_PASS_FAIL.md").write_text("\n".join(J))
print(cnt)
