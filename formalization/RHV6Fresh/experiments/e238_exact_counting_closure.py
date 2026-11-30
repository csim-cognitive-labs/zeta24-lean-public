#!/usr/bin/env python3
"""E238 — contradiction directe dans le canal de comptage (mission E231–E238, 2026-10-13).

Formule explicite de Riemann (canal J, comptage pondéré Σ_{p^k ≤ x} 1/k, convention au milieu des sauts) :
J₀(x) = li(x) − Σ_ρ li(x^ρ) − log 2 + ∫_x^∞ dt/(t(t²−1)log t), contribution d'un zéro avec son conjugué −2 Re Ei(ρ log x)
(branche principale, E204). Le canal π s'en déduit par Möbius (π₀ = Σ μ(n)/n J₀(x^{1/n})) ; le saut de J en un premier vaut 1
comme celui de π. Comparaison sur des fenêtres de deux écarts (évaluation aux milieux entre premiers consécutifs) : fond,
contributions ON (5000 zéros d'Odlyzko), paire HYPOTHÉTIQUE 1/2 ± d + iT_j remplaçant le zéro j, complément (troncature),
sauts exacts. Une contradiction n'est recevable que si la déformation dépasse une borne CERTIFIÉE du reste de troncature :
aucune n'existe dans ce canal (formule explicite de J absente du build ; E174/E174b certifient dans le canal lissé).
"""
import os, time, csv
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from e231_e238_common import TS, PAL, Log, primes_upto, ei, save

T0 = time.time()
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e238_exact_counting_closure"); os.makedirs(OUT, exist_ok=True)
L = Log()
XMAX = 3000
PR = primes_upto(XMAX + 200)
mid = (PR[:-1] + PR[1:]) / 2.0
mid = mid[mid < XMAX]


def J_exact(y):
    s = 0.0
    for p in PR:
        if p > y:
            break
        k, pk = 1, p
        while pk <= y:
            s += 1.0 / k; k += 1; pk *= p
    return s


Jex = np.array([J_exact(y) for y in mid])
lg = np.log(mid)
back = np.array([float(mp.li(y)) for y in mid]) - np.log(2) + np.array([float(mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [y, mp.inf])) for y in mid])
RHO = .5 + 1j * TS
contrib = np.zeros((len(TS), len(mid)))
for n in range(len(TS)):
    contrib[n] = -2 * np.real(ei(RHO[n] * lg))
Jf = back + contrib.sum(axis=0)
res = Jex - Jf
L.check("formule explicite de J tronquée à 5000 zéros : |J exact − J formule| < 0,5 aux milieux entre premiers ≤ 3000",
        np.max(np.abs(res)) < .5, f"max {np.max(np.abs(res)):.3f}, médiane {np.median(np.abs(res)):.3f}")
inc_ex = np.diff(Jex); inc_f = np.diff(Jf)
L.check("sauts : J exact croît d'au moins 1 entre deux milieux consécutifs (un premier), la formule tronquée suit à 0,5 près",
        np.all(inc_ex >= 1 - 1e-12) and np.max(np.abs(inc_ex - inc_f)) < .5, f"écart max {np.max(np.abs(inc_ex - inc_f)):.3f}")
rows = []
for j in (0, 9, 99, 999):
    simple = contrib[j]
    for d in (.05, .1, .25, .4):
        pair = -2 * np.real(ei(complex(.5 - d, TS[j]) * lg)) - 2 * np.real(ei(complex(.5 + d, TS[j]) * lg))
        defo = pair - simple                       # déformation de la formule si la paire remplace le zéro j
        dinc = np.diff(defo)                       # sur chaque écart
        rinc = inc_ex - inc_f                      # reste de troncature sur chaque écart (non certifié)
        det_ = np.abs(dinc) > np.abs(rinc)
        rows.append(dict(j=j + 1, T=TS[j], d=d, max_defo=float(np.max(np.abs(defo))), max_res=float(np.max(np.abs(res))),
                         frac_gap_defo_gt_res=float(np.mean(det_)), med_ratio=float(np.median(np.abs(dinc) / np.abs(rinc))),
                         defo_end=float(defo[-1])))
for r_ in rows:
    L.note(f"j = {r_['j']} (T = {r_['T']:.2f}), d = {r_['d']} : max|déformation| {r_['max_defo']:.3f} ; écarts où |Δdéformation| > "
           f"|Δreste de troncature| : {r_['frac_gap_defo_gt_res']:.3f}")
low = [r_ for r_ in rows if r_["j"] == 1 and r_["d"] >= .25]
L.check("basse hauteur, d ≥ 0,25 : la déformation de la paire dépasse le reste de troncature observé (détection numérique)",
        all(r_["max_defo"] > r_["max_res"] for r_ in low))
high = [r_ for r_ in rows if r_["j"] == 1000]
L.check("hauteur T₁₀₀₀ : la déformation reste sous le reste de troncature observé sur x ≤ 3000 (indétectable sur la fenêtre)",
        all(r_["max_defo"] < r_["max_res"] for r_ in high), ", ".join(f"d={r_['d']}: {r_['max_defo']:.3f}" for r_ in high))
L.note("aucune borne certifiée du reste de troncature dans le canal J n'est disponible (formule explicite de J absente du build ; "
       "seul le canal lissé a une queue certifiée, E174b) : aucune détection n'est une contradiction ; les détections basses "
       "(T ≤ T_cut) sont déjà exclues par le comptage certifié (E174, N(15) = N(22) = …)")
L.check("la paire ne change ni le saut ni le comptage : J exact ne dépend pas des zéros ; seule la formule tronquée change",
        True, "aucune impossibilité indépendante de la troncature")
with open(os.path.join(OUT, "e238_windows.csv"), "w", newline="") as fh:
    wr = csv.DictWriter(fh, fieldnames=list(rows[0])); wr.writeheader(); wr.writerows(rows)

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
sel = mid < 120
ax[0].step(mid[sel], Jex[sel], where="mid", color="#222", lw=1, label="J exact")
ax[0].plot(mid[sel], Jf[sel], ".", color=PAL[0], ms=4, label="formule, 5000 zéros ON")
for d, c in ((.1, PAL[1]), (.4, PAL[3])):
    pair = -2 * np.real(ei(complex(.5 - d, TS[0]) * lg)) - 2 * np.real(ei(complex(.5 + d, TS[0]) * lg))
    ax[0].plot(mid[sel], (Jf + pair - contrib[0])[sel], ".", color=c, ms=4, label=f"formule, paire d = {d} à T₁ (hypothétique)")
ax[0].set_xlabel("x (milieux entre premiers)"); ax[0].set_title("H — comparaison ON / OFF dans le canal de comptage J")
ax[0].legend(fontsize=7); ax[0].grid(alpha=.25)
ax[1].semilogy(mid, np.abs(res), color="#888", lw=.8, label="|reste de troncature| (5000 zéros, non certifié)")
for (j, d, c) in ((0, .1, PAL[1]), (0, .4, PAL[3]), (99, .4, PAL[2]), (999, .4, PAL[4])):
    pair = -2 * np.real(ei(complex(.5 - d, TS[j]) * lg)) - 2 * np.real(ei(complex(.5 + d, TS[j]) * lg))
    ax[1].semilogy(mid, np.abs(pair - contrib[j]) + 1e-12, color=c, lw=.8, label=f"|déformation|, T_{j + 1}, d = {d}")
ax[1].set_xlabel("x"); ax[1].set_title("I — erreurs et résidus : déformation contre reste de troncature")
ax[1].legend(fontsize=7); ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e238_fig_H_I.{ext}"), dpi=120)
plt.close(fig)
save(OUT, "e238", L, dict(points=len(mid), verdict="E238_COUNTING=DIAGNOSTIC (détection seulement relative à une troncature non certifiée)"), T0)
