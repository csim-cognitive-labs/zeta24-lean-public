"""E214 — transport global des Tours : domaines x→0+, x = 1, raccords, premiers, grandes abscisses.

Données : 300 premiers zéros publiés (Odlyzko), certifiés simples et ON sous 543,09 hors Lean (E174, Arb). Aucun lissage.
A_n(x) = x^{β_n}/|ρ_n| (module du terme brut x^ρ/ρ). Arrivées basses HYPOTHÉTIQUES β = 1/2 − d à la hauteur T_{n+1} (jamais des
zéros de ζ) : elles testent quelles lectures distinguent ON et OFF, et dans quel domaine.
Théorèmes Lean confrontés : whole_tower_inside_iff, inside_large_iff, inside_small_iff, passage_inclusion_split,
inside_primes_iff_at_two, transport_ratio_eq_at_two_points_iff (Terminal/RegimeTransportAudit.lean).
"""
import csv, json, os, math
import numpy as np
from sympy import prime
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e214_tower_transport"); os.makedirs(OUT, exist_ok=True)
T = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))[:300]
NZ = len(T)
rho = lambda b, t: math.hypot(b, t)
A = lambda x, b, t: x ** b / rho(b, t)
xs = np.concatenate([np.logspace(-12, 0, 400), np.logspace(0, 12, 400)[1:]])
checks, rows = [], []

# 1. paires ON consécutives : rapport A_{n+1}/A_n constant en x, égal à |ρ_n|/|ρ_{n+1}| < 1
maxdev = 0.0
for n in range(NZ - 1):
    r = np.array([A(x, .5, T[n + 1]) / A(x, .5, T[n]) for x in xs])
    c = rho(.5, T[n]) / rho(.5, T[n + 1])
    maxdev = max(maxdev, float(np.max(np.abs(r / c - 1))))
checks.append(("ON consécutifs : A_{n+1}/A_n indépendant de x (299 passages, x ∈ [1e−12, 1e12])", maxdev < 1e-9))
checks.append(("ON consécutifs : |ρ_n|/|ρ_{n+1}| < 1 (la hauteur monte)", all(rho(.5, T[n]) < rho(.5, T[n + 1]) for n in range(NZ - 1))))

# 2. arrivées basses hypothétiques : domaines
DS = [0.01, 0.05, 0.1, 0.25, 0.4]
for n in range(NZ - 1):
    Te, Tl = T[n], T[n + 1]
    M = prime(n + 1)  # premier partagé du passage n+1 -> n+2 (Occ(n+2) = p_{n+1})
    for d in DS:
        b = .5 - d
        c = rho(.5, Te) / rho(b, Tl)            # rapport en x = 1
        support = c <= 1                         # ‖ρ_e‖ ≤ ‖ρ_l‖
        xstar = c ** (1 / d)                     # le rapport x^{-d}·c vaut 1 en x*
        large_ok = support                       # inclusion sur x ≥ 1 ⟺ support (β_l ≤ 1/2)
        small_ok = False                         # inclusion sur 0 < x ≤ 1 exige β_l ≥ 1/2
        primes_ok = (2 ** (-d)) * c <= 1          # ⟺ à x = 2
        raccord_ratio = M ** (-d) * c            # ‖u_l(M)‖/‖u_e(M)‖
        two_point_equal = abs(M ** (-d) - (prime(n + 2)) ** (-d)) < 1e-15
        rows.append(dict(n=n + 1, T_e=Te, T_l=Tl, d=d, beta_l=b, rapport_x1=c, support_ordonne=support, x_star=xstar,
                         inclusion_x_ge_1=large_ok, inclusion_0_x_1=small_ok, inclusion_premiers=primes_ok,
                         premier_partage=M, rapport_au_raccord=raccord_ratio, captivite_raccord=raccord_ratio <= 1,
                         egalite_rapports_deux_raccords=two_point_equal))
checks.append(("arrivées basses : inclusion sur x ≥ 1 (donc sur tous les premiers) vraie dès le support ordonné",
               all(r["inclusion_premiers"] for r in rows if r["support_ordonne"])))
frac_support = sum(r["support_ordonne"] for r in rows) / len(rows)
checks.append(("arrivées basses : support ordonné sur la quasi-totalité des cas (lecture de hauteur)", frac_support > 0.95))
checks.append(("arrivées basses : x* < 1 partout où le support est ordonné (l'évasion vit dans 0 < x < 1, sans premier)",
               all(r["x_star"] < 1 for r in rows if r["support_ordonne"])))
checks.append(("arrivées basses : captivité au raccord vraie pour toute d (aveugle)", all(r["captivite_raccord"] for r in rows if r["support_ordonne"])))
checks.append(("arrivées basses : égalité des rapports aux deux raccords fausse pour toute d > 0 (⟺ d = 0)",
               not any(r["egalite_rapports_deux_raccords"] for r in rows)))
# vérification directe de la limite x → 0+ : rapport → ∞
lim = [A(1e-30, .5 - .1, T[1]) / A(1e-30, .5, T[0])]
checks.append(("x → 0+ : le rapport d'une arrivée basse diverge (1e−30 : > 1e2)", lim[0] > 1e2))

# 3. candidats de transport : vrai pour toute d (aveugle) ou ⟺ d = 0 (réduit à la conclusion)
cands = {
    "enroulement des contacts k ≥ 1": "aveugle",
    "captivité au raccord (énergie au premier partagé)": "aveugle",
    "orientation du raccord": "aveugle",
    "charge de la grammaire (rang + 1, mod 6)": "aveugle",
    "progression du premier partagé": "aveugle",
    "inclusion sur x ≥ 1 / sur les premiers": "aveugle",
    "invariance d'amplitude (rapport constant en x)": "⟺ d = 0",
    "égalité des rapports en deux raccords": "⟺ d = 0",
    "inclusion sur 0 < x ≤ 1": "⟺ d = 0",
}
with open(os.path.join(OUT, "e214_arrivees_basses.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)

# figures
fig, axes = plt.subplots(1, 3, figsize=(16, 4.8))
ax = axes[0]
for n, col in [(0, "#1b4332"), (9, "#2a6f97"), (98, "#6c757d")]:
    ax.plot(xs, [A(x, .5, T[n + 1]) / A(x, .5, T[n]) for x in xs], color=col, lw=2, label=f"ON : n = {n+1} → {n+2}")
for d, col in [(0.1, "#e76f51"), (0.25, "#c1121f")]:
    ax.plot(xs, [A(x, .5 - d, T[1]) / A(x, .5, T[0]) for x in xs], color=col, lw=2, ls="--", label=f"arrivée basse hyp. d = {d} (1 → 2)")
ax.axhline(1, color="#999", lw=.8); ax.axvline(1, color="#999", lw=.8, ls=":")
ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlabel("x"); ax.set_ylabel("A_l(x)/A_e(x)")
ax.set_title("Rapport des Tours : plat sur la ligne ; une arrivée basse dépasse 1 seulement pour x < x* < 1", fontsize=9)
ax.legend(fontsize=7)
ax = axes[1]
xz = np.logspace(-3, 1.2, 400)
for d, col in [(0.01, "#f4a261"), (0.1, "#e76f51"), (0.25, "#c1121f"), (0.4, "#780000")]:
    ax.plot(xz, [A(x, .5 - d, T[1]) / A(x, .5, T[0]) for x in xz], color=col, lw=2, label=f"d = {d}")
ax.plot(xz, [A(x, .5, T[1]) / A(x, .5, T[0]) for x in xz], color="#1b4332", lw=2, label="ON")
for q in [2, 3, 5, 7, 11, 13]:
    ax.axvline(q, color="#bbb", lw=.6)
ax.axhline(1, color="#999", lw=.8); ax.axvline(1, color="#555", lw=.8, ls=":")
ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlabel("x (gros plan ; traits gris = premiers)")
ax.set_title("Gros plan 1 → 2 autour de x = 1 : aucun premier ne voit l'évasion", fontsize=9); ax.legend(fontsize=7)
ax = axes[2]
for d, col in [(0.01, "#f4a261"), (0.1, "#e76f51"), (0.25, "#c1121f"), (0.4, "#780000")]:
    xsd = [r["x_star"] for r in rows if r["d"] == d]
    ax.plot(range(1, len(xsd) + 1), xsd, color=col, lw=1.4, label=f"d = {d}")
ax.set_yscale("log"); ax.set_xlabel("passage n → n+1"); ax.set_ylabel("x* (seuil d'évasion)")
ax.set_title("x* = (|ρ_e|/|ρ_l|)^{1/d} < 1 sur les 299 passages", fontsize=9); ax.legend(fontsize=7)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e214_fig_rapports_domaines.png"), dpi=130); fig.savefig(os.path.join(OUT, "e214_fig_rapports_domaines.svg"))

fig, ax = plt.subplots(figsize=(8, 4.2))
names = list(cands.keys()); vals = [1 if v == "aveugle" else 0 for v in cands.values()]
ax.barh(range(len(names)), [1] * len(names), color=["#adb5bd" if v else "#2a6f97" for v in vals])
for i, (nm, v) in enumerate(cands.items()):
    ax.text(0.02, i, f"{nm} — {v}", va="center", fontsize=9, color="black" if v == "aveugle" else "white")
ax.set_yticks([]); ax.set_xticks([]); ax.invert_yaxis()
ax.set_title("E214 — candidats de transport : vrais pour toute d (gris) ou équivalents à d = 0 (bleu)", fontsize=10)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e214_fig_candidats.png"), dpi=130); fig.savefig(os.path.join(OUT, "e214_fig_candidats.svg"))

npass = sum(o for _, o in checks)
json.dump(dict(checks=[dict(nom=n, ok=bool(o)) for n, o in checks], candidats=cands, fraction_support_ordonne=frac_support,
               ecart_max_rapport_ON=maxdev), open(os.path.join(OUT, "e214_metrics.json"), "w"), indent=1, ensure_ascii=False)
with open(os.path.join(OUT, "e214_output.md"), "w") as f:
    f.write(f"# E214 — sortie\n\n{npass} PASS, {len(checks) - npass} FAIL\n\nfraction support ordonné : {frac_support:.4f}\n\n")
    for n, o in checks: f.write(f"- {'PASS' if o else 'FAIL'} {n}\n")
    f.write("\n## Candidats\n\n" + "\n".join(f"- {k} : {v}" for k, v in cands.items()) + "\n")
print(npass, "PASS", len(checks) - npass, "FAIL", frac_support)
