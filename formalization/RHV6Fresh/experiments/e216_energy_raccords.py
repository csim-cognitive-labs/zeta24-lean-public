"""E216 — énergie et raccords : les deux égalités de normes « manquantes » d'E116, sur les 299 passages réels et sur des arrivées
basses HYPOTHÉTIQUES. Égalités historiques (sondes P3c et P6, commits 03848069, 098662cc) : ‖u_e(q)‖ = ‖u_l(q)‖ en q = Occ(l) = p_min(e)
et en q = p_min(l). Théorèmes : raccord_norm_equalities_iff, raccord_norm_equalities_false_of_vertical,
transport_ratio_eq_at_two_points_iff (Terminal/RegimeTransportAudit.lean), energy_balance_two_primes_false (HorizontalExclusion).
"""
import csv, json, os, math
import numpy as np
from sympy import prime
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e216_energy_raccords"); os.makedirs(OUT, exist_ok=True)
T = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))[:300]
amp = lambda q, b, t: q ** b / math.hypot(b, t)
rows, checks = [], []
for n in range(1, 300):           # passage e = ρ_n → l = ρ_{n+1} ; Occ(l) = p_n = p_min(e), p_min(l) = p_{n+1}
    Te, Tl = float(T[n - 1]), float(T[n])
    q1, q2 = prime(n), prime(n + 1)
    for d in (0.0, 0.05, 0.1, 0.25):
        b = .5 - d
        r1 = amp(q1, b, Tl) / amp(q1, .5, Te); r2 = amp(q2, b, Tl) / amp(q2, .5, Te)
        rows.append(dict(n=n, T_e=Te, T_l=Tl, d=d, q1=q1, q2=q2, rapport_q1=r1, rapport_q2=r2,
                         egalite_q1=abs(r1 - 1) < 1e-12, egalite_q2=abs(r2 - 1) < 1e-12,
                         rapports_egaux=abs(r1 - r2) < 1e-12 * max(r1, r2)))
on = [r for r in rows if r["d"] == 0]
checks.append(("ON → ON (299 passages réels) : les deux égalités de normes sont FAUSSES (rapport = |ρ_e|/|ρ_l| < 1)",
               all(not (r["egalite_q1"] and r["egalite_q2"]) and r["rapport_q1"] < 1 for r in on)))
checks.append(("ON → ON : les deux RAPPORTS sont égaux (même partie réelle)", all(r["rapports_egaux"] for r in on)))
checks.append(("arrivées basses hypothétiques : rapports inégaux pour toute d > 0", all(not r["rapports_egaux"] for r in rows if r["d"] > 0)))
checks.append(("arrivées basses : r(q2)/r(q1) = (q2/q1)^(−d) exactement",
               max(abs(r["rapport_q2"] / r["rapport_q1"] - (r["q2"] / r["q1"]) ** (-r["d"])) for r in rows) < 1e-12))
with open(os.path.join(OUT, "e216_raccords.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
fig, axes = plt.subplots(1, 2, figsize=(13, 4.5))
ax = axes[0]
for d, col in [(0.0, "#1b4332"), (0.05, "#f4a261"), (0.1, "#e76f51"), (0.25, "#c1121f")]:
    sel = [r for r in rows if r["d"] == d]
    ax.plot([r["n"] for r in sel], [r["rapport_q1"] for r in sel], color=col, lw=1.4, label=f"d = {d} : ‖u_l‖/‖u_e‖ en q = Occ(l)")
ax.axhline(1, color="#999", lw=.8, ls="--"); ax.set_yscale("log"); ax.set_xlabel("passage n → n+1")
ax.set_title("Égalité historique ‖u_e(q)‖ = ‖u_l(q)‖ : jamais vraie, ON compris (rapport < 1)", fontsize=9); ax.legend(fontsize=7)
ax = axes[1]
sel = [r for r in rows if r["n"] <= 30]
for d, col in [(0.0, "#1b4332"), (0.1, "#e76f51"), (0.25, "#c1121f")]:
    ss = [r for r in sel if r["d"] == d]
    ax.plot([r["n"] for r in ss], [r["rapport_q2"] / r["rapport_q1"] for r in ss], "o-", color=col, ms=3, lw=1.2, label=f"d = {d}")
ax.axhline(1, color="#999", lw=.8, ls="--"); ax.set_xlabel("passage n → n+1 (gros plan n ≤ 30)")
ax.set_ylabel("r(p_min(l)) / r(Occ(l))"); ax.set_title("Ce qui reste comparable : l'ÉGALITÉ DES RAPPORTS, ⟺ même partie réelle", fontsize=9)
ax.legend(fontsize=7)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e216_fig_raccords.png"), dpi=130); fig.savefig(os.path.join(OUT, "e216_fig_raccords.svg"))
npass = sum(o for _, o in checks)
json.dump(dict(checks=[dict(nom=n, ok=bool(o)) for n, o in checks]), open(os.path.join(OUT, "e216_metrics.json"), "w"), indent=1, ensure_ascii=False)
with open(os.path.join(OUT, "e216_output.md"), "w") as f:
    f.write(f"# E216 — sortie\n\n{npass} PASS, {len(checks) - npass} FAIL\n\n" + "".join(f"- {'PASS' if o else 'FAIL'} {n}\n" for n, o in checks))
print(npass, "PASS", len(checks) - npass, "FAIL")
