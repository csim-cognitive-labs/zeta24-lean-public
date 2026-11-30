#!/usr/bin/env python3
"""E343 — génère TABLES.md et JOURNAL_PASS_FAIL.md depuis les sorties gelées (aucune transcription à la main)."""
import json
from pathlib import Path

H = Path(__file__).resolve().parent
V, P = H / "validator_out", H / "producer_out"
m = json.loads((V / "matched.json").read_text())
val = json.loads((V / "validation.json").read_text())
L = ["# E343 — tables générées (make_tables.py)", "",
     "Valeurs certifiées (validateur seulement) : T = 14.13472514173469, 21.02203963877155, 25.01085758014569 ; β = 1/2.",
     "Le producteur n'a reçu aucune hauteur, aucun β, aucun comptage, aucune coupure, aucune bande.", "",
     "## 1. Couples (T̂, β̂) reconstruits, par échantillon et par nombre K de modes ajustés (trois plus basses fréquences)", "",
     "| échantillon | écarts | x | K | rang | T̂ | erreur T | β̂ | β̂ − 1/2 | rms résidu |", "|---|---|---|---|---|---|---|---|---|---|"]
for lab, s in m.items():
    rms = dict((str(k), v) for k, v in s["rms"])
    for K in sorted(s["stages"], key=int):
        rows = sorted(s["stages"][K], key=lambda q: q["T_hat"])[:3]
        for i, q in enumerate(rows):
            L.append(f"| {lab if i == 0 else ''} | {s['n_gaps'] if i == 0 else ''} | {('[%d, %d]' % tuple(s['x_range'])) if i == 0 else ''} | {K if i == 0 else ''} | "
                     f"{q['rank']} | {q['T_hat']:.6f} | {q['err_T']:+.1e} | {q['beta_hat']:.6f} | {q['err_beta']:+.1e} | {rms[str(K)]:.4f} |")
L += ["", "## 2. Premiers pics aveugles de la réduction à un mode (fréquences engendrées par les premiers seuls)", "",
      "| échantillon | pics T (β de grille, réduction relative) |", "|---|---|"]
for lab, s in m.items():
    L.append(f"| {lab} | " + " ; ".join(f"{p['T']:.2f} (β {p['beta']}, {p['relative_reduction']:.3f})" for p in s["first_peaks"][:6]) + " |")
L += ["", "## 3. Prolongement : tous les modes du dernier stade, plus grand échantillon", ""]
big = "lt_1e5" if "lt_1e5" in m else "lt_1e4"
K = max(m[big]["stages"], key=int)
L += [f"Échantillon {big}, K = {K}.", "", "| rang publié | T publié | T̂ | erreur T | β̂ | β̂ − 1/2 |", "|---|---|---|---|---|---|"]
for q in sorted(m[big]["stages"][K], key=lambda q: q["T_hat"]):
    L.append(f"| {q['rank']} | {q['T_true']:.6f} | {q['T_hat']:.6f} | {q['err_T']:+.1e} | {q['beta_hat']:.6f} | {q['err_beta']:+.1e} |")
L += ["", "## 4. Convergence avec la taille de l'échantillon (trois plus basses fréquences, dernier K)", "",
      "| échantillon | écarts | K | rangs | max erreur T | max erreur β |", "|---|---|---|---|---|---|"]
for c in val["convergence"]:
    L.append(f"| {c['label']} | {c['n_gaps']} | {c['K']} | {c['ranks']} | {c['max_err_T']:.1e} | {c['max_err_beta']:.1e} |")
L += ["", "## 5. Règles lues sur les courbes reconstruites", "",
      "| rang | T̂ | β̂ | T lu (espacement des rencontres avec li) | β lu (croissance de l'enveloppe) | rencontres | max Δlog x rencontres vs certifiée |",
      "|---|---|---|---|---|---|---|"]
for r in val["rules"]:
    L.append(f"| {r['rank']} | {r['T_hat']:.6f} | {r['beta_hat']:.6f} | {r['T_read_from_meetings']:.6f} | {r['beta_read_from_envelope']:.6f} | {r['n_meetings']} | {r['max_abs_dlog_meetings_vs_certified']:.1e} |")
L += ["", "Contributions par écart sur les 36 premiers écarts : `validator_out/gap_contributions_36.csv`.", ""]
(H / "TABLES.md").write_text("\n".join(L))
nc = json.loads((P / "noncircularity_log.json").read_text())["log"]
J = ["# E343 — journal PASS / FAIL / DIAG / MESURE (généré)", ""]
for src, entries in (("non-circularité", nc), ("validateur", val["log"])):
    J.append(f"## {src}")
    J += [f"- **{x['status']}** `{x['test']}` — {x['detail']}" for x in entries]
    J.append("")
cnt = {s: sum(1 for x in nc + val["log"] if x["status"] == s) for s in ("PASS", "FAIL", "DIAG", "MESURE")}
J.insert(1, f"Total : {cnt['PASS']} PASS, {cnt['FAIL']} FAIL, {cnt['DIAG']} DIAG, {cnt['MESURE']} MESURE.")
(H / "JOURNAL_PASS_FAIL.md").write_text("\n".join(J))
print(cnt)
