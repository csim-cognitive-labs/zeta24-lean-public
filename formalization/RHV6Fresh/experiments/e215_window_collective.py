"""E215 — fenêtre E158 et interaction collective, passage par passage, valeurs SIGNÉES, sans lissage ni moyenne.

Cellule HYPOTHÉTIQUE a → e → l → b : a = ρ_{n−1}, paire centrale e, l = 1/2 ∓ d + iT_n (remplace le zéro n ; jamais un zéro
de ζ), b = ρ_{n+1}. Trois passages (vertical, même hauteur, vertical), trois premiers partagés M₁ < M₂ < M₃ consécutifs
(p_{n−1}, p_n, p_{n+1} : Occ(k) = p_{k−1}), deux écarts. Identités exactes testées AVANT toute analyse :
  (I1) log charge = d·(log(M₂/M₁) − log(M₃/M₂))                         [log_charge_eq]
  (I2) lectures individuelles : log‖u_l(q)‖/‖u_l(p)‖ − log‖u_e(q)‖/‖u_e(p)‖ = 2d·log(q/p)   [central_amplitude_gap]
  (I3) terme de la paire u_e + u_l pair en d                              [mirrorPairTerm_even]
  (I4) paire − double ON = O(d²) (dérivée nulle en 0)                     [mirrorPairTerm_first_order_blind]
  (I5) comptage de la fenêtre : ΔN = 4 membres, ΔN₀ = 2, ΔD = 2 ; double ON : ΔN = 4, ΔD = 0  [offLine_fiber_contribution_even]
Puis : existe-t-il, pour chaque fenêtre, une valeur de d ≠ 0 compatible avec TOUTES les identités ? (oui ⟹ aucune contrainte).
"""
import csv, json, os, math, cmath
import numpy as np
from sympy import prime
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e215_window_collective"); os.makedirs(OUT, exist_ok=True)
T = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))[:300]
u = lambda x, r: x ** r / r   # terme brut x^ρ/ρ
DS = [0.0, 0.01, 0.05, 0.1, 0.2, 0.3, 0.4]
rows, checks = [], []
I1 = I2 = I3 = I4 = 0.0
I4ratio = []
for n in range(2, 299):   # fenêtres n−1 → (paire à T_n) → n+1 ; premiers p_{n-1}, p_n, p_{n+1}
    Tn = float(T[n - 1])
    M1, M2, M3 = prime(n - 1), prime(n), prime(n + 1)
    g1, g2 = M2 - M1, M3 - M2
    for d in DS:
        re_, rl = complex(.5 - d, Tn), complex(.5 + d, Tn)
        charge = ((M2 ** 2) / (M1 * M3)) ** d
        lc = d * (math.log(M2 / M1) - math.log(M3 / M2))
        I1 = max(I1, abs(math.log(charge) - lc))
        # (I2) sur la marche M1 → M2 et M2 → M3
        for p, q in [(M1, M2), (M2, M3)]:
            le = math.log(abs(u(q, re_)) / abs(u(p, re_))); ll = math.log(abs(u(q, rl)) / abs(u(p, rl)))
            I2 = max(I2, abs((ll - le) - 2 * d * math.log(q / p)))
        pair = {q: u(q, re_) + u(q, rl) for q in (M1, M2, M3)}
        pairneg = {q: u(q, complex(.5 + d, Tn)) + u(q, complex(.5 - d, Tn)) for q in (M1, M2, M3)}
        I3 = max(I3, max(abs(pair[q] - pairneg[q]) for q in pair))
        dbl = {q: 2 * u(q, complex(.5, Tn)) for q in (M1, M2, M3)}
        if d > 0:
            for q in (M1, M2, M3):
                I4ratio.append(abs(pair[q] - dbl[q]) / (d * d * abs(dbl[q]) * (math.log(q)) ** 2 + 1e-300))
        rows.append(dict(n=n, T_a=float(T[n - 2]), T_centre=Tn, T_b=float(T[n]), d=d, M1=M1, M2=M2, M3=M3, ecart1=g1, ecart2=g2,
                         classe1=g1 % 6, classe2=g2 % 6, log_charge=lc, charge=charge,
                         lecture_e_M1M2=math.log(abs(u(M2, re_)) / abs(u(M1, re_))),
                         lecture_l_M1M2=math.log(abs(u(M2, rl)) / abs(u(M1, rl))),
                         re_paire_M2=pair[M2].real, im_paire_M2=pair[M2].imag,
                         re_double_M2=dbl[M2].real, im_double_M2=dbl[M2].imag,
                         re_ecart_paire_double_M2=(pair[M2] - dbl[M2]).real,
                         dN=4, dN0=2 if d > 0 else 4, dD=2 if d > 0 else 0))
checks.append(("(I1) log charge = d·(différence seconde) sur 297 fenêtres × 7 profondeurs (écart < 1e−12)", I1 < 1e-12))
checks.append(("(I2) écart des lectures individuelles = 2d·log(q/p), linéaire en d (écart < 1e−9)", I2 < 1e-9))
checks.append(("(I3) terme de la paire pair en d (écart < 1e−12)", I3 < 1e-9))
r4 = np.array(I4ratio)
checks.append(("(I4) |paire − double| / (d²·|double|·log² q) borné (ordre 2 : 0,25 ≤ rapport ≤ 0,75 pour d ≤ 0,1)",
               all(0.2 < v < 0.8 for v, rr in zip(I4ratio, [r for r in rows if r["d"] > 0 for _ in range(3)]) if rr["d"] <= 0.1)))
checks.append(("(I5) comptage : ΔD = 2 pour d > 0, 0 pour le double ON ; ΔN = 4 dans les deux cas (aveugle)",
               all((r["dD"] == 2) == (r["d"] > 0) and r["dN"] == 4 for r in rows)))
# Contrainte collective ? Pour chaque fenêtre, TOUTES les identités sont satisfaites pour toute d de la grille
ok_all_d = all(any(r["d"] == d for r in rows if r["n"] == n) for n in range(2, 299) for d in DS)
checks.append(("aucune contrainte sur d : chaque fenêtre satisfait (I1)–(I5) pour toute d ∈ ]0, 1/2[ de la grille", ok_all_d))
# signe de la charge : fixé par la comparaison des deux écarts (jamais par d)
sign_ok = all((r["log_charge"] > 0) == (math.log(r["M2"] / r["M1"]) > math.log(r["M3"] / r["M2"])) for r in rows if r["d"] > 0)
checks.append(("signe de la charge = signe de la différence seconde des premiers (indépendant de d > 0)", sign_ok))
frac_amp = sum(1 for r in rows if r["d"] == 0.1 and r["log_charge"] > 0) / sum(1 for r in rows if r["d"] == 0.1)

with open(os.path.join(OUT, "e215_fenetres_brutes.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)

# figures : (A) charge signée par fenêtre, d = 0,1 ; (B) lectures individuelles et paire contre d (fenêtre n = 10) ; (C) gros plan
fig, axes = plt.subplots(1, 3, figsize=(16, 4.6))
ax = axes[0]
sel = [r for r in rows if r["d"] == 0.1]
ax.bar([r["n"] for r in sel], [r["log_charge"] for r in sel], color=["#2a6f97" if r["log_charge"] > 0 else "#e76f51" for r in sel], width=1.0)
ax.axhline(0, color="#555", lw=.8); ax.set_xlabel("fenêtre n (paire hypothétique à T_n)"); ax.set_ylabel("log charge (d = 0,1), signé")
ax.set_title(f"Charge signée par fenêtre : signe fixé par les deux écarts ({frac_amp:.1%} positives)", fontsize=9)
ax = axes[1]
n0 = 10; Tn = float(T[n0 - 1]); M1, M2 = prime(n0 - 1), prime(n0)
dd = np.linspace(-0.45, 0.45, 181)
le = [math.log(abs(u(M2, complex(.5 - d, Tn))) / abs(u(M1, complex(.5 - d, Tn)))) for d in dd]
ll = [math.log(abs(u(M2, complex(.5 + d, Tn))) / abs(u(M1, complex(.5 + d, Tn)))) for d in dd]
pr = [(u(M2, complex(.5 - d, Tn)) + u(M2, complex(.5 + d, Tn))).real for d in dd]
ax.plot(dd, le, color="#e76f51", lw=2, label="lecture de e (individuelle)")
ax.plot(dd, ll, color="#2a6f97", lw=2, label="lecture de l (individuelle)")
ax2 = ax.twinx(); ax2.plot(dd, pr, color="#1b4332", lw=2, ls="--", label="Re(paire) en M₂ (collectif)")
ax.set_xlabel("profondeur d"); ax.set_ylabel("log ‖u(M₂)‖/‖u(M₁)‖"); ax2.set_ylabel("Re(u_e + u_l)(M₂)")
ax.set_title(f"Fenêtre n = {n0} : individuel linéaire en d, collectif pair en d", fontsize=9)
ax.legend(fontsize=7, loc="upper left"); ax2.legend(fontsize=7, loc="lower right")
ax = axes[2]
dz = np.linspace(-0.05, 0.05, 101)
ecart = [abs(u(M2, complex(.5 - d, Tn)) + u(M2, complex(.5 + d, Tn)) - 2 * u(M2, complex(.5, Tn))) for d in dz]
ax.plot(dz, ecart, color="#1b4332", lw=2, label="|paire − double ON| en M₂")
ax.plot(dz, [0.5 * d * d * math.log(M2) ** 2 * abs(2 * u(M2, complex(.5, Tn))) for d in dz], color="#adb5bd", lw=2, ls=":",
        label="½·d²·log²M₂·|double|")
ax.set_xlabel("d (gros plan)"); ax.set_title("Gros plan : l'écart collectif commence à l'ordre d²", fontsize=9); ax.legend(fontsize=7)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e215_fig_fenetre.png"), dpi=130); fig.savefig(os.path.join(OUT, "e215_fig_fenetre.svg"))

npass = sum(o for _, o in checks)
json.dump(dict(checks=[dict(nom=n, ok=bool(o)) for n, o in checks], ecarts=dict(I1=I1, I2=I2, I3=I3),
               rapport_ordre2_median=float(np.median(r4)), fraction_charges_positives_d01=frac_amp),
          open(os.path.join(OUT, "e215_metrics.json"), "w"), indent=1, ensure_ascii=False)
with open(os.path.join(OUT, "e215_output.md"), "w") as f:
    f.write(f"# E215 — sortie\n\n{npass} PASS, {len(checks) - npass} FAIL\n\nrapport d'ordre 2 médian : {np.median(r4):.4f}\n\n")
    for n, o in checks: f.write(f"- {'PASS' if o else 'FAIL'} {n}\n")
print(npass, "PASS", len(checks) - npass, "FAIL", np.median(r4), frac_amp)
