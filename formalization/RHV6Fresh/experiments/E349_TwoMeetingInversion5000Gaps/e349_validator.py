#!/usr/bin/env python3
"""E349 — VALIDATION a posteriori (après gel du producteur) : les zéros publiés sont lus ICI SEULEMENT.
Compare les fréquences et positions radiales retrouvées depuis les seuls premiers aux hauteurs publiées ; vérifie que
l'inversion à deux rencontres est une mesure finie (la marge n'est pas une preuve) ; figures."""
import os, json, math, re
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt")
TS = np.loadtxt(DATA)
OUT = json.load(open(os.path.join(HERE, "e349_results.json")))
LOG = []; RES = {"PASS": 0, "FAIL": 0, "MESURE": 0}


def check(label, cond, detail=""):
    RES["PASS" if cond else "FAIL"] += 1
    s = f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}"; LOG.append(s); print(s)


def note(label, detail):
    RES["MESURE"] += 1; s = f"- {label} : MESURE — {detail}"; LOG.append(s); print(s)


# ---- non-circularité : le producteur ne lit aucun zéro, aucune coupure, aucun comptage
src = open(os.path.join(HERE, "e349_producer.py")).read()
hits = [m for m in ("odlyzko", "zeros1", "loadtxt", "14.13", "21.02", "N(15", "N(22", "N(28") if m in src]
check("non_circularite_statique", not hits, "le producteur ne contient aucune référence aux zéros publiés" if not hits else "motifs : " + ", ".join(hits))

Z = OUT["zeta_5000"]; inv = Z["inversion"]
# ---- fréquences retrouvées = hauteurs publiées, en ordre de poids (aucune contrainte de rang imposée au producteur)
matched = []
for n, r in enumerate(inv):
    j = int(np.argmin(np.abs(TS - r["T"]))); matched.append((n + 1, r["T"], j + 1, TS[j], abs(TS[j] - r["T"])))
ok = sum(1 for m in matched if m[4] < 0.05)
check("frequences_zeta_5000_au_moins_cinq", ok >= 5, f"{ok}/{len(inv)} fréquences à moins de 0,05 d'une hauteur publiée : " + "; ".join(f"m{a}→z{c} |Δ|={e:.4f}" for a, _, c, _, e in matched))
# ---- β de l'ajustement et β des deux rencontres
fit_err = [abs(r["beta"] - 0.5) for r in inv]
med_err = [abs(r["beta_k_median"] - 0.5) for r in inv]
note("beta_ajustement", "écart |β̂ − 1/2| de l'ajustement par mode : " + ", ".join(f"{e:.4f}" for e in fit_err))
note("beta_deux_rencontres", "écart |médiane(β̂_k) − 1/2| par mode : " + ", ".join(f"{e:.4f}" for e in med_err))
good = [r for r, m in zip(inv, matched) if m[4] < 0.05]
m_med = [r["margin_median"] for r in good]; m_q90 = [r["margin_q90"] for r in good]
note("marge_par_mode", "marge médiane |β̂_k − 1/2| (modes identifiés) : " + ", ".join(f"{v:.4f}" for v in m_med) + " ; q90 : " + ", ".join(f"{v:.4f}" for v in m_q90))
note("avenir_sur_un_demi_tour", "rapport médian |Δavenir|/|propre| par demi-tour (modes identifiés) : " + ", ".join(f"{r['rel_future_halfturn_median']:.3f}" for r in good))
note("alternance_des_rencontres", "fraction de demi-tours à signes alternés : " + ", ".join(f"{r['alternating_fraction']:.2f}" for r in good))
# ---- la marge diminue avec le nombre d'écarts ?
conv = OUT["convergence"] + [Z]
rows = []
for r in conv:
    mm = [v["margin_median"] for v in r["inversion"][:3]]
    rows.append((r["ngaps"], mm))
note("convergence_marge", " | ".join(f"{ng} écarts : m1 {a:.4f}, m2 {b:.4f}, m3 {c:.4f}" for ng, (a, b, c) in rows))
dec = all(rows[i + 1][1][0] <= rows[i][1][0] * 1.5 for i in range(len(rows) - 1))
note("marge_mode1_contre_horizon", f"décroissance (facteur 1,5 toléré) : {dec} ; " + "marge médiane du mode 1 ne croît pas (facteur 1,5 toléré) de 128 à 5000 écarts")
# ---- témoin : deux signaux par fréquence, dérive du rapport par demi-tour
W = OUT["witness_5000"]["inversion"]
wT = [r["T"] for r in W]
dup = sum(1 for i in range(len(wT)) for j in range(i + 1, len(wT)) if abs(wT[i] - wT[j]) < 0.3)
note("temoin_deux_signaux_par_frequence", f"{dup} fréquence(s) extraite(s) deux fois dans le témoin (paire miroir attendue) ; zêta : " + str(sum(1 for i in range(len(inv)) for j in range(i + 1, len(inv)) if abs(inv[i]['T'] - inv[j]['T']) < 0.3)) + " (doublons parasites près de 25 : ce test n'est PAS discriminant tel qu'implémenté)")
sl_z = np.median([abs(r["slope_beta_k_vs_u"]) for r in good]); sl_w = np.median([abs(r["slope_beta_k_vs_u"]) for r in W])
note("derive_du_rapport_par_demi_tour", f"pente médiane |dβ̂_k/du| : zêta {sl_z:.4f}, témoin {sl_w:.4f} ; β̂ témoin (ajustement) : " + ", ".join(f"{r['beta']:.3f}" for r in W))
# ---- portée
note("portee", "l'inversion exacte à deux rencontres sur 5000 écarts est une MESURE finie : elle identifie β de chaque signal authentique à la marge près ; "
     "elle ne démontre pas que cette valeur est un demi ; la marge est bornée par la différence de l'avenir (signaux non extraits + queue) sur un demi-tour, "
     "dont aucune borne démontrée d'exposant < 1 n'existe (identification ≠ exclusion)")

# ---- ligne de base : inversion à deux rencontres SÉPARÉES de K demi-tours (moyenne télescopée des β̂_k)
def baseline(r, Kb):
    bk = np.array(r["beta_k"]); n = len(bk)
    if n <= Kb: return float("nan")
    vals = [bk[i:i + Kb].mean() for i in range(0, n - Kb + 1)]      # = T log(|ĉ(u_{i+K})|/|ĉ(u_i)|)/(Kπ)
    return float(np.median(np.abs(np.array(vals) - 0.5)))
BL = [1, 2, 5, 10, 20, 40]
bl_rows = []
for r in good[:5]:
    bl_rows.append((r["T"], [baseline(r, Kb) for Kb in BL]))
note("marge_contre_ligne_de_base", "marge médiane |β̂ − 1/2| pour une inversion à deux rencontres séparées de K demi-tours ; K = " + str(BL) + " : "
     + " | ".join(f"T̂={T:.2f}: " + ", ".join("nan" if math.isnan(v) else f"{v:.3f}" for v in vals) for T, vals in bl_rows))

# ---- figures
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
CAT = ["#1f5fa8", "#d1742a", "#3f8f5a", "#8e4fb4", "#b5333d", "#5c6670"]
fig, ax = plt.subplots(1, 3, figsize=(14, 4))
r1 = good[0]
ax[0].plot(r1["u_k"], r1["beta_k"], "o-", ms=3, lw=0.8, color=CAT[0], label=f"ζ, T̂ = {r1['T']:.2f}")
w1 = W[0]
ax[0].plot(w1["u_k"], w1["beta_k"], "s-", ms=3, lw=0.8, color=CAT[1], label=f"témoin, T̂ = {w1['T']:.2f}, β̂ = {w1['beta']:.2f}")
ax[0].axhline(0.5, color="#888", lw=0.8, ls="--"); ax[0].set_ylim(-3, 4); ax[0].set_xlabel("u = log x (contact propre)")
ax[0].set_ylabel("β̂_k sur UN demi-tour"); ax[0].set_title("premier mode : inversion sur un demi-tour", fontsize=10); ax[0].legend(fontsize=7)
for i, (T, vals) in enumerate(bl_rows):
    ax[1].plot(BL, vals, "o-", ms=3, lw=1.0, color=CAT[i], label=f"T̂ = {T:.2f}")
ax[1].set_xscale("log"); ax[1].set_yscale("log"); ax[1].set_xlabel("K demi-tours entre les deux rencontres"); ax[1].set_ylabel("marge médiane |β̂ − 1/2|")
ax[1].set_title("marge contre la ligne de base", fontsize=10); ax[1].legend(fontsize=7)
for i in range(3):
    ax[2].plot([ng for ng, _ in rows], [mm[i] for _, mm in rows], marker="o", lw=1.0, color=CAT[i], label=f"mode {i + 1}, un demi-tour")
ax[2].set_xscale("log"); ax[2].set_yscale("log"); ax[2].set_xlabel("nombre d'écarts premiers"); ax[2].set_ylabel("marge médiane (un demi-tour)")
ax[2].set_title("marge contre l'horizon", fontsize=10); ax[2].legend(fontsize=7)
plt.tight_layout(); plt.savefig(os.path.join(HERE, "figures", "e349_A_margins.png"), dpi=140); plt.close()
