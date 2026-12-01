#!/usr/bin/env python3
"""Assemble le journal PASS/FAIL d'E341 depuis les journaux du producteur, du contrôle et du validateur."""
import json
from pathlib import Path
H = Path(__file__).resolve().parent
nc = json.loads((H / "producer_out/noncircularity_log.json").read_text())["log"]
va = json.loads((H / "validator_out/validation_log.json").read_text())
g = json.loads((H / "producer_out/grammar_checks.json").read_text())
gr = [dict(test="grammar_class_transition", status="PASS" if g["grammar_class_transition_violations"] == 0 else "FAIL",
           detail=f"{g['grammar_class_transition_violations']} violation"),
      dict(test="grammar_tiling_closed_balanced", status="PASS" if g["all_windows_balanced"] and g["tiling_contiguous"] else "FAIL",
           detail=f"{g['n_windows_to_XMAX']} FFM contiguës, équilibrées, avance ≡ 0 mod 6"),
      dict(test="E340_36_window_closed", status="FAIL", detail="[2,157] : entrée 5, sortie 1, #τ15 − #τ51 = −1 (fenêtre non fermée ; constat)")]
lines = ["# E341 — journal PASS / FAIL\n", "Les FAIL sont déclarés : ce sont des limites établies, pas des erreurs masquées.\n",
         "| Groupe | Test | Statut | Détail |", "|---|---|---|---|"]
for grp, L in (("grammaire", gr), ("non-circularité", nc), ("validateur", va)):
    for t in L:
        lines.append(f"| {grp} | `{t['test']}` | {t['status']} | {t['detail'].replace('|', '/')} |")
allt = gr + nc + va
lines.append(f"\n**Total : {sum(t['status'] == 'PASS' for t in allt)} PASS, {sum(t['status'] == 'FAIL' for t in allt)} FAIL.**\n")
lines.append("Conditions non résolues : certificat N(30) = 3 (mode 3) ; intervalles non linéaires certifiés (Arb) ; "
             "formule explicite pour g lisse et borne du complément non compilées dans Lean ; constantes de Trudgian externes.")
(H / "JOURNAL_PASS_FAIL.md").write_text("\n".join(lines) + "\n")
print(lines[-2])
