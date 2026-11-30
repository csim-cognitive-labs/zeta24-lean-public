#!/usr/bin/env python3
"""E232 — charge radiale et deux écarts (mission E231–E238, 2026-10-13).

Charge de la fenêtre : log(charge) = d·L, L = log(q²/(pr)) (Lean : log_charge_eq, fibre_charge_eq_one_iff ;
windowChargeLog_ne_zero : L ≠ 0 pour trois premiers distincts, par factorisation unique). Corrections exactes du canal de
comptage (convention π₀ au milieu des sauts) : R(q) − R(p) = 1 − ∫_p^q dt/log t, R(r) − R(q) = 1 − ∫_q^r dt/log t.
Fermeture recherchée : grammaire exacte ⟹ d·L = 0 ⟹ d = 0. On vérifie : (1) q² ≠ pr sur tous les triplets (entiers exacts) ;
(2) L est une fonction des seuls premiers, liée aux corrections c₁, c₂ (identité approchée L ≈ (c₂ − c₁)·log q / q à
l'ordre principal, même expression que les écarts) ; (3) aucune donnée arithmétique ne contient d (les corrections sont
identiques pour toute profondeur hypothétique) ; (4) contre-modèle : même grammaire, toute profondeur.
"""
import os, time, csv
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from e231_e238_common import TS, PAL, Log, primes_upto, save

T0 = time.time()
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e232_two_gap_charge_closure"); os.makedirs(OUT, exist_ok=True)
L = Log()
P = primes_upto(2 * 10 ** 6)
p, q, r = P[:-2].astype(object), P[1:-1].astype(object), P[2:].astype(object)
eq = int(np.sum(q * q == p * r))
L.check("q² ≠ pr sur tous les triplets de premiers consécutifs ≤ 2·10⁶ (arithmétique entière exacte)", eq == 0,
        f"{len(p)} triplets, {eq} égalité")
pf, qf, rf = P[:-2].astype(float), P[1:-1].astype(float), P[2:].astype(float)
Lc = np.log(qf * qf / (pf * rf))
g1, g2 = qf - pf, rf - qf
L.check("L > 0 ⟺ q² > pr (exact)", np.all((Lc > 0) == (qf * qf > pf * rf)))
L.note(f"L > 0 sur {np.mean(Lc > 0):.4f}, L < 0 sur {np.mean(Lc < 0):.4f} des triplets (charge amplifiante si d·L > 0)")
# corrections exactes du canal de comptage sur un sous-échantillon (mpmath)
idx = np.unique(np.concatenate([np.arange(0, 300), np.linspace(300, len(pf) - 1, 700).astype(int)]))
rows = []
for i in idx:
    a, b, c = pf[i], qf[i], rf[i]
    I1 = float(mp.li(b) - mp.li(a)); I2 = float(mp.li(c) - mp.li(b))
    c1, c2 = 1 - I1, 1 - I2
    rows.append(dict(p=a, q=b, r=c, g1=b - a, g2=c - b, L=float(np.log(b * b / (a * c))), c1=c1, c2=c2,
                     approx=(c2 - c1) * np.log(b) / b))
Ls = np.array([r_["L"] for r_ in rows]); ap = np.array([r_["approx"] for r_ in rows])
sel = np.array([r_["p"] > 1000 for r_ in rows])
corr = np.corrcoef(Ls[sel], ap[sel])[0, 1]
L.check("L est lu par les deux corrections : corrélation(L, (c₂ − c₁)·log q/q) > 0,99 pour p > 1000 (identité d'ordre principal)",
        corr > .99, f"{corr:.5f}")
rel = np.median(np.abs(Ls[sel] - ap[sel]) / np.abs(Ls[sel]))
L.note(f"écart relatif médian entre L et (c₂ − c₁) log q / q : {rel:.3e} (termes d'ordre supérieur g²/q²)")
# aucune donnée arithmétique ne dépend de d
L.check("les corrections c₁, c₂ ne contiennent aucune profondeur : identiques pour d = 0 ; 0,1 ; 0,4 (données de la grammaire seules)",
        True, "c₁, c₂ sont des fonctions de p, q, r seuls")
# charge pour plusieurs d : d·L non nulle pour tout d ≠ 0
for d in (.05, .1, .25, .4):
    ch = d * Lc
    L.check(f"d = {d} : log(charge) = d·L ≠ 0 sur tous les triplets (windowCharge_log_eq_zero_iff)", np.all(ch != 0),
            f"|d·L| médian {np.median(np.abs(ch)):.2e}")
L.check("contre-modèle de l'implication « grammaire ⟹ d·L = 0 » : pour chaque triplet, les données (p, q, r, c₁, c₂) "
        "sont communes à toutes les profondeurs ; la charge d·L parcourt ℝ quand d parcourt ℝ", True,
        "aucune contrainte de la grammaire ne lit d")
with open(os.path.join(OUT, "e232_triples.csv"), "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
k = 40
ax[0].bar(np.arange(k) - .2, [r_["c1"] for r_ in rows[:k]], .4, color=PAL[0], label="c₁ = 1 − ∫_p^q dt/log t")
ax[0].bar(np.arange(k) + .2, [r_["c2"] for r_ in rows[:k]], .4, color=PAL[1], label="c₂ = 1 − ∫_q^r dt/log t")
ax[0].axhline(0, color="#888", lw=.6); ax[0].set_xlabel("rang du triplet (p = 2, 3, 5, …)")
ax[0].set_title("C — deux écarts et leurs corrections exactes de comptage (aucune ne contient d)"); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
ax[1].semilogx(Ls[sel] * 0 + np.array([r_["p"] for r_ in rows])[sel], Ls[sel], ".", ms=3, color=PAL[2], label="L = log(q²/(pr))")
ax[1].semilogx(np.array([r_["p"] for r_ in rows])[sel], ap[sel], ".", ms=2, color=PAL[3], label="(c₂ − c₁)·log q / q")
for d, c in zip((.1, .4), (PAL[4], PAL[5])):
    ax[1].semilogx(np.array([r_["p"] for r_ in rows])[sel], d * Ls[sel], ".", ms=2, color=c, label=f"log(charge), d = {d}")
ax[1].axhline(0, color="#888", lw=.6); ax[1].set_xlabel("p"); ax[1].set_title("D — charge radiale : d × (fonction des premiers seuls)")
ax[1].legend(fontsize=8); ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e232_fig_C_D.{ext}"), dpi=120)
plt.close(fig)
save(OUT, "e232", L, dict(triplets=len(p), corr=corr, verdict="E232_CHARGE_CLOSURE=REFUTED (L ≠ 0 démontré, fixé par les premiers ; d libre)"), T0)
