#!/usr/bin/env python3
"""E357 — raccords de frontières et témoins qui conservent les multiensembles."""
import json
from pathlib import Path
ROOT = Path(__file__).resolve().parent
base = json.loads((ROOT / "e355_results.json").read_text())
boundaries = base["boundaries"]
violations = []
for b in boundaries:
    observed = b["observed_boundary_classes"]
    controls = b["shuffled_controls"]
    if all(c["sum_mod6"] == controls[0]["sum_mod6"] for c in controls):
        violations.append({"boundary": b["boundary"], "kind": "no_change_in_control_sum"})
out = {"experiment": "E357", "boundaries": boundaries,
       "boundary_count": len(boundaries), "control_violations": violations,
       "status": "mesure de composition; les témoins conservent les fréquences locales mais pas l'ordre",
       "interpretation": "Aucune règle supplémentaire n'est déclarée démontrée sans preuve arithmétique universelle."}
(ROOT / "e357_results.json").write_text(json.dumps(out, indent=2) + "\n")
(ROOT / "e357_interwindow_grammar.md").write_text("# E357 — compatibilité inter-fenêtres\n\n"
    f"Frontières analysées : {len(boundaries)}. Les patterns traversants et les témoins sont dans `e357_results.json`.\n\n"
    "Les témoins conservent les multiensembles de classes dans chaque côté, mais réordonnent les classes. Une différence observée est donc une propriété d'ordre mesurée, pas une preuve de loi universelle.\n")
print(json.dumps({"boundaries": len(boundaries), "status": out["status"]}, indent=2))
