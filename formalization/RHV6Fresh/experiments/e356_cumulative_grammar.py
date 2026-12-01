#!/usr/bin/env python3
"""E356 — horizons cumulatifs, sur les mêmes fenêtres fixes de 5000 écarts."""
import json
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
base = json.loads((ROOT / "e355_results.json").read_text())
rows = base["windows"]
horizons = []
for k in range(1, len(rows) + 1):
    block = rows[:k]
    fam = {str(x): sum(r["families"][str(x)] for r in block) for x in (0, 2, 4)}
    tr = {str(x): sum(r["transitions"][str(x)] for r in block) for x in range(4)}
    total = sum(fam.values())
    meta = {}
    for r in block:
        for w, n in r["top_meta_patterns"]:
            meta[w] = meta.get(w, 0) + n
    universal = sorted(set.intersection(*[set(r["top_patterns"]["2"][i][0] for i in range(min(1, len(r["top_patterns"]["2"])))) for r in block])) if block else []
    horizons.append({"windows": k, "gaps": k * 5000, "family_counts": fam,
                     "family_frequencies": {x: v / total for x, v in fam.items()},
                     "transition_counts": tr, "transition_frequencies": {x: v / total for x, v in tr.items()},
                     "top_cumulative_metapatterns": sorted(meta.items(), key=lambda x: -x[1])[:32],
                     "sample_universal_top_pattern_length2": universal})
out = {"experiment": "E356", "horizons": horizons,
       "status": "mesure cumulative; universalité signifie seulement présence dans l'échantillon étudié"}
(ROOT / "e356_results.json").write_text(json.dumps(out, indent=2) + "\n")
try:
    import matplotlib.pyplot as plt
    x = [h["gaps"] for h in horizons]
    fig, ax = plt.subplots(2, 1, figsize=(11, 7), sharex=True)
    for k in ("0", "2", "4"):
        ax[0].plot(x, [h["family_frequencies"][k] for h in horizons], label="classe " + k)
    for k in ("0", "1", "2", "3"):
        ax[1].plot(x, [h["transition_frequencies"][k] for h in horizons], label="τ" + k)
    ax[0].legend(ncol=3); ax[1].legend(ncol=4); ax[1].set_xlabel("horizon (écarts)")
    ax[0].set_ylabel("fréquence"); ax[1].set_ylabel("fréquence"); fig.suptitle("E356 — grammaire cumulative")
    fig.tight_layout(); fig.savefig(ROOT / "e356_cumulative_frequencies.png", dpi=150); plt.close(fig)
except ImportError:
    pass
md = ["# E356 — horizons cumulatifs", "", "| fenêtres | écarts | f0 | f2 | f4 | τ00 | τ01 | τ10 | τ11 |", "|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
for h in horizons:
    f, t = h["family_frequencies"], h["transition_frequencies"]
    md.append(f"| {h['windows']} | {h['gaps']} | {f['0']:.6f} | {f['2']:.6f} | {f['4']:.6f} | {t['0']:.6f} | {t['1']:.6f} | {t['2']:.6f} | {t['3']:.6f} |")
md += ["", "Les changements de fréquence sont descriptifs; ils ne séparent pas à eux seuls densité, ordre et contrainte grammaticale universelle.", ""]
(ROOT / "e356_cumulative_grammar.md").write_text("\n".join(md))
print(json.dumps({"horizons": len(horizons), "status": out["status"]}, indent=2))
