"""E213 — fibres mixtes et premier défaut : modèle fini de cohérence logique (PAS des zéros de ζ).

Points (β, T, m) stables par le miroir β ↦ 1 − β ; ordre lexicographique (T, β) comme dans rhv3_lean ; passages = couples
consécutifs ; comptages N, N0, W, D = N − N0 = 2W avec multiplicité. On compare aux théorèmes Lean :
  arrival_onLine_iff_fiber_onLine, arrival_onLine_iff_lineDefect_zero, arrival_radial_le_fiber, mixed_fiber_arrival_low,
  regime_probes_equivalent, offLine_fiber_contribution_even, count_step_iff_on_unique_simple.
"""
import csv, json, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e213_mixed_fibers")
os.makedirs(OUT, exist_ok=True)
H = 0.5

def mirror_closed(pts):
    S = {(round(b, 9), t): m for b, t, m in pts}
    return all(S.get((round(1 - b, 9), t)) == m for b, t, m in pts)

# fibres de base : T=10 (ON simple), T=20 (fibre testée), T=30 (ON simple)
CONFIGS = {
    "A_ON_simple":        [(H, 20.0, 1)],
    "B_ON_double":        [(H, 20.0, 2)],
    "C_paire_OFF":        [(0.4, 20.0, 1), (0.6, 20.0, 1)],
    "D_mixte_ON_paire":   [(0.4, 20.0, 1), (H, 20.0, 1), (0.6, 20.0, 1)],
    "E_deux_paires":      [(0.3, 20.0, 1), (0.45, 20.0, 2), (0.55, 20.0, 2), (0.7, 20.0, 1)],
    "E2_mixte_deux_paires_ON_double": [(0.3, 20.0, 1), (0.45, 20.0, 1), (H, 20.0, 2), (0.55, 20.0, 1), (0.7, 20.0, 1)],
}

def analyse(name, fiber):
    pts = sorted([(H, 10.0, 1)] + fiber + [(H, 30.0, 1)], key=lambda p: (p[1], p[0]))
    assert mirror_closed(pts), name
    N = lambda T: sum(m for b, t, m in pts if t <= T)
    N0 = lambda T: sum(m for b, t, m in pts if t <= T and b == H)
    W = lambda T: sum(m for b, t, m in pts if t <= T and b < H)
    rows = []
    for i in range(len(pts) - 1):
        e, l = pts[i], pts[i + 1]
        vertical = l[1] > e[1]
        Te, Tl = e[1], l[1]
        fib = [p for p in pts if p[1] == Tl]
        A = l[0] == H
        B = all(p[0] == H for p in fib)
        C = all(p[0] == H for p in pts if Te < p[1] <= Tl)
        dD = (N(Tl) - N0(Tl)) - (N(Te) - N0(Te))
        lowfib = sum(m for b, t, m in fib if b < H)
        hist = all(p[0] == H for p in pts[: i + 1])
        rows.append(dict(config=name, passage=f"{i}->{i+1}", e_beta=e[0], e_T=Te, l_beta=l[0], l_T=Tl,
                         vertical=vertical, A_arrivee_ON=A, B_fibre_ON=B, C_intervalle_sans_OFF=C, dN=N(Tl) - N(Te),
                         dN0=N0(Tl) - N0(Te), dD=dD, fibre_basse=lowfib, historique_ON=hist,
                         arrivee_minimale=l[0] == min(p[0] for p in fib)))
    # le membre ON d'une fibre mixte est-il jamais l'arrivée d'un passage vertical ?
    on_arrivals = [r for r in rows if r["vertical"] and r["A_arrivee_ON"] and r["l_T"] == 20.0]
    on_members_20 = [p for p in fiber if p[0] == H]
    cprime = all(all(q[0] == H for q in fiber) for p in on_members_20)  # « membre ON ⇒ fibre ON » (sonde C′)
    return pts, rows, dict(config=name, points=len(pts), mixte=any(p[0] == H for p in fiber) and any(p[0] != H for p in fiber),
                           ON_arrivee_verticale_a_20=len(on_arrivals) > 0, membre_ON_a_20=len(on_members_20) > 0,
                           C_prime_tient=cprime if on_members_20 else None,
                           saut_N_20=N(20) - N(10), saut_N0_20=N0(20) - N0(10), saut_D_20=2 * W(20) - 2 * W(10))

checks, allrows, summaries, figdata = [], [], [], {}
for name, fib in CONFIGS.items():
    pts, rows, summ = analyse(name, fib)
    allrows += rows; summaries.append(summ); figdata[name] = pts
for r in allrows:
    if r["vertical"]:
        checks.append(("A⇔B⇔C⇔ΔD=0 (vertical, sans historique) " + r["config"] + " " + r["passage"],
                       r["A_arrivee_ON"] == r["B_fibre_ON"] == r["C_intervalle_sans_OFF"] == (r["dD"] == 0)))
        checks.append(("arrivée = partie réelle minimale de sa fibre " + r["config"] + " " + r["passage"], r["arrivee_minimale"]))
        checks.append(("ΔD = 2·fibre_BASSE " + r["config"] + " " + r["passage"], r["dD"] == 2 * r["fibre_basse"]))
for s in summaries:
    if s["mixte"]:
        checks.append(("fibre mixte : le membre ON n'est jamais l'arrivée d'un passage vertical " + s["config"],
                       not s["ON_arrivee_verticale_a_20"]))
        checks.append(("fibre mixte : « membre ON ⇒ fibre ON » (sonde C′) est FAUX " + s["config"], s["C_prime_tient"] is False))
# B (ON double) : ΔN = 2 et ΔD = 0 : le pas de comptage < 2 est plus fort que l'arrivée ON
sB = [s for s in summaries if s["config"] == "B_ON_double"][0]
checks.append(("B : ON double, ΔN = 2, ΔD = 0 (pas < 2 plus fort que ON)", sB["saut_N_20"] == 2 and sB["saut_D_20"] == 0))
sC = [s for s in summaries if s["config"] == "C_paire_OFF"][0]
checks.append(("C : paire OFF, ΔN = 2 = ΔN(B), ΔN0 = 0, ΔD = 2", sC["saut_N_20"] == 2 and sC["saut_N0_20"] == 0 and sC["saut_D_20"] == 2))

with open(os.path.join(OUT, "e213_passages.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(allrows[0].keys())); w.writeheader(); w.writerows(allrows)
with open(os.path.join(OUT, "e213_configurations.json"), "w") as f:
    json.dump(dict(configurations={k: v for k, v in CONFIGS.items()}, synthese=summaries,
                   checks=[dict(nom=n, ok=bool(o)) for n, o in checks]), f, indent=1, ensure_ascii=False)

# figure : chaque configuration, points et passages lexicographiques
fig, axes = plt.subplots(2, 3, figsize=(15, 9))
for ax, (name, pts) in zip(axes.flat, figdata.items()):
    for i in range(len(pts) - 1):
        e, l = pts[i], pts[i + 1]
        col = "#2a6f97" if l[1] > e[1] else "#c1121f"
        ax.annotate("", xy=(l[0], l[1]), xytext=(e[0], e[1]), arrowprops=dict(arrowstyle="->", color=col, lw=1.6))
    for b, t, m in pts:
        ax.scatter([b], [t], s=60 + 50 * (m - 1), color="#1b4332" if b == H else "#e76f51", zorder=3, edgecolor="white", lw=1.5)
        ax.text(b + 0.012, t + 0.6, f"m={m}", fontsize=8, color="#333")
    ax.axvline(H, color="#999", lw=0.8, ls="--")
    ax.set_xlim(0.2, 0.8); ax.set_ylim(5, 35); ax.set_title(name.replace("_", " "), fontsize=10)
    ax.set_xlabel("partie réelle β"); ax.set_ylabel("hauteur T")
fig.suptitle("E213 — modèle fini (pas des zéros de ζ) : passages lexicographiques ; bleu = la hauteur monte, rouge = même hauteur\n"
             "dans une fibre mixte l'arrivée verticale est le membre BAS ; le membre ON n'est atteint que par un passage de même hauteur",
             fontsize=10)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e213_fig_configurations.png"), dpi=130); fig.savefig(os.path.join(OUT, "e213_fig_configurations.svg"))
# gros plan sur la fibre mixte D
fig, ax = plt.subplots(figsize=(7, 4.5))
pts = figdata["D_mixte_ON_paire"]
for i in range(len(pts) - 1):
    e, l = pts[i], pts[i + 1]
    col = "#2a6f97" if l[1] > e[1] else "#c1121f"
    ax.annotate("", xy=(l[0], l[1]), xytext=(e[0], e[1]), arrowprops=dict(arrowstyle="->", color=col, lw=2))
for b, t, m in pts:
    ax.scatter([b], [t], s=90, color="#1b4332" if b == H else "#e76f51", zorder=3, edgecolor="white", lw=1.5)
ax.annotate("arrivée du passage vertical : β = 0,4 (bas)\nA faux, B faux, C faux, ΔD = 2", xy=(0.4, 20), xytext=(0.22, 25), fontsize=9,
            arrowprops=dict(arrowstyle="-", color="#555"))
ax.annotate("membre ON : atteint à même hauteur\n(« membre ON ⇒ fibre ON » faux ici)", xy=(0.5, 20), xytext=(0.52, 13), fontsize=9,
            arrowprops=dict(arrowstyle="-", color="#555"))
ax.set_xlim(0.2, 0.8); ax.set_ylim(17, 23); ax.axvline(H, color="#999", lw=0.8, ls="--")
ax.set_xlabel("partie réelle β"); ax.set_ylabel("hauteur T"); ax.set_title("E213 — gros plan : fibre mixte (ON + paire miroir)")
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e213_fig_zoom_fibre_mixte.png"), dpi=130); fig.savefig(os.path.join(OUT, "e213_fig_zoom_fibre_mixte.svg"))

npass = sum(o for _, o in checks)
with open(os.path.join(OUT, "e213_output.md"), "w") as f:
    f.write(f"# E213 — sortie\n\n{npass} PASS, {len(checks) - npass} FAIL\n\n")
    for n, o in checks: f.write(f"- {'PASS' if o else 'FAIL'} {n}\n")
print(npass, "PASS", len(checks) - npass, "FAIL")
