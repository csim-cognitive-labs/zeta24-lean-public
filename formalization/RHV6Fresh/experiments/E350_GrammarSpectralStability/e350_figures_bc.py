#!/usr/bin/env python3
"""E350 — figures des axes B/C (depuis data/e350_axisBC_results.json ; premiers seuls)."""
import os, json, math, numpy as np
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__))
BC = json.load(open(os.path.join(HERE, "data", "e350_axisBC_results.json")))
F = BC["families"]; CAT = ["#1f5fa8", "#d1742a", "#3f8f5a", "#8e4fb4", "#b5333d", "#5c6670"]
fig, ax = plt.subplots(2, 2, figsize=(13, 9))
# (a) marge contre longueur en u, par famille
fams = {"retour d'état": [k for k in F if k.startswith("retour d'état, L")], "non-retour": [k for k in F if k.startswith("non-retour, L")],
        "spectrale glissante": [k for k in F if k.startswith("spectrale glissante")], "cycle de pattern": [k for k in F if k.startswith("cycle de pattern")],
        "contact à contact": [k for k in F if k.startswith("de contact à contact")]}
for i, (name, keys) in enumerate(fams.items()):
    xs = [F[k]["Lu_median"] for k in keys]; ys = [max(F[k]["margin_median"], 1e-5) for k in keys]
    o = np.argsort(xs); ax[0, 0].plot(np.array(xs)[o], np.array(ys)[o], "o", ms=5, color=CAT[i], label=name, alpha=0.85)
ax[0, 0].set_xscale("log"); ax[0, 0].set_yscale("log"); ax[0, 0].set_xlabel("longueur de fenêtre en u (médiane)"); ax[0, 0].set_ylabel("marge médiane |β̂ − 1/2|")
ax[0, 0].set_title("B3 : toutes les familles suivent la longueur en u, pas la grammaire", fontsize=9); ax[0, 0].legend(fontsize=7)
# (b) fenêtres de m écarts : Lu et marge selon la position
keys = [k for k in F if k.startswith("arith m=")]
xs = [F[k]["Lu_median"] for k in keys]; ys = [max(F[k]["margin_median"], 1e-5) for k in keys]
ax[0, 1].scatter(xs, ys, c=[math.log10(F[k]["m_median"]) for k in keys], cmap="viridis", s=30)
for k, x, y in zip(keys, xs, ys): ax[0, 1].annotate(k.replace("arith ", ""), (x, y), fontsize=6)
ax[0, 1].set_xscale("log"); ax[0, 1].set_yscale("log"); ax[0, 1].set_xlabel("longueur en u"); ax[0, 1].set_ylabel("marge |β̂ − 1/2|")
ax[0, 1].set_title("B3 : un nombre d'écarts fixé n'est pas une longueur spectrale (couleur = log10 m)", fontsize=9)
# (c) C : marge contre interférence estimée (premiers seuls)
rows = [r for r in BC["C"]["rows"] if not (r["beta"] != r["beta"])]
ax[1, 0].scatter([r["interf_ratio"] for r in rows], [abs(r["beta"] - 0.5) for r in rows], s=14, color=CAT[0], alpha=0.7)
ax[1, 0].set_xlabel("|P(autres modes extraits)| / |P(cible)| sur la fenêtre"); ax[1, 0].set_ylabel("|β̂ − 1/2| (fenêtre d'un tour)")
ax[1, 0].set_title(f"C : marge contre interférence (corr {BC['C']['corr_margin_interf']:.2f}) ; R² marge~grammaire {BC['C']['r2_margin_on_grammar']:.2f}", fontsize=9)
# (d) B6 : candidats conservés, séries normalisées par leur écart-type
B6 = BC["B6"]
names = list(B6.keys()); vals = [B6[k]["rel_stability"] for k in names]
ax[1, 1].barh(names, [min(v, 1e3) for v in vals], color=CAT[2]); ax[1, 1].set_xscale("log"); ax[1, 1].set_xlabel("σ(ΔI) / |moyenne(I)| (fenêtres d'un tour consécutives)")
ax[1, 1].set_title("B6 : aucune grandeur candidate n'est conservée d'une fenêtre à la suivante", fontsize=9)
plt.tight_layout(); plt.savefig(os.path.join(HERE, "figures", "e350_BC_grammar_windows.png"), dpi=140); plt.close()
print("ok")
