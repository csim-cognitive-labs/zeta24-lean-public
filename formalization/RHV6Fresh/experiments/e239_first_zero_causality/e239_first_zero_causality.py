#!/usr/bin/env python3
"""E239 — premier zéro et engagement initial (mission E239–E241, partie A, 2026-10-13).

Objets : Ξ(t) = ξ(1/2 + it) (réelle), sa représentation de Fourier Ξ(t) = 4∫_0^∞ Φ(u) cos(tu) du (noyau de Riemann–Pólya),
variation d'argument θ(t) (Riemann–Siegel), comptage N(T) = θ(T)/π + 1 + S(T) (certifié dans Lean à 15, 22, 28), structure du
premier zéro (simple, changement de signe de Z), homogénéité des contributions, part du premier zéro dans le canal de comptage
J (contribution b_n(x) = −2 Re Ei(ρ_n log x), E204), relation au fond li(x). Trois mesures par fenêtre authentique (12/24/36
premiers consécutifs, début / milieu / fin de x ≤ X) : contribution signée, contribution absolue, réduction de l'erreur de
reconstruction ; comparaison avec les zéros 2 et 3. Aucun pourcentage universel n'est affirmé : toutes les parts sont
mesurées sur des fenêtres données.
"""
import os, sys, time, csv
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.dirname(HERE))
from e231_e238_common import TS, PAL, Log, primes_upto, ei, save

T0 = time.time(); mp.mp.dps = 30
OUT = HERE
L = Log()


def Xi(t):
    s = mp.mpf("0.5") + 1j * mp.mpf(t)
    return mp.re(s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s))


def Phi(u):
    u = mp.mpf(u); tot = mp.mpf(0)
    for n in range(1, 30):
        tot += (2 * mp.pi ** 2 * n ** 4 * mp.e ** (9 * u / 2) - 3 * mp.pi * n ** 2 * mp.e ** (5 * u / 2)) * mp.e ** (-mp.pi * n ** 2 * mp.e ** (2 * u))
    return tot


# 1. Ξ réelle et ses trois premiers changements de signe
for t in (0, 5, 14, 20):
    s = mp.mpf("0.5") + 1j * t
    v = s * (s - 1) / 2 * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)
    assert abs(mp.im(v)) < 1e-20 * (1 + abs(v))
L.check("Ξ(t) = ξ(1/2 + it) est réelle (partie imaginaire < 1e−20 relative en t = 0, 5, 14, 20)", True)
tt = np.linspace(0.0, 30.0, 1201)
Xv = np.array([float(Xi(t)) for t in tt])
sc = tt[1:][np.sign(Xv[1:]) != np.sign(Xv[:-1])]
roots = [float(mp.findroot(Xi, (a - .03, a + .03), solver="anderson")) for a in sc]
L.check("Ξ a exactement trois changements de signe sur ]0, 30], aux trois premiers zéros d'Odlyzko (écart < 1e−9)",
        len(roots) == 3 and max(abs(np.array(roots) - TS[:3])) < 1e-9, ", ".join(f"{r:.9f}" for r in roots))
# 2. Fourier
L.check("noyau Φ(u) > 0 sur [0, 3] (positivité de Pólya)", all(Phi(u) > 0 for u in np.linspace(0, 3, 61)))
four = {}
for t in (0.0, 5.0, float(TS[0]), 20.0):
    four[t] = (float(4 * mp.quad(lambda u: Phi(u) * mp.cos(t * u), [0, 0.5, 1, 2, 4])), float(Xi(t)))
L.check("Ξ(t) = 4∫_0^∞ Φ(u)cos(tu)du (= ∫_ℝ Φ(u)e^{itu}du, Φ paire, normalisation du noyau ci-dessus) à 1e−12 près en t = 0, 5, T₁, 20 (représentation de Fourier)",
        all(abs(a - b) < 1e-12 for a, b in four.values()), "; ".join(f"t={k:.3f}: {v[1]:.3e}" for k, v in four.items()))
L.note("la positivité du noyau n'impose pas des zéros réels (E226 : e^{−u²}(1 + ½cos 6u), K_δ, e^{tu²}Φ) : la représentation "
       "de Fourier ne fournit aucune cause locale du premier zéro")
# 3. variation d'argument, comptage
theta = np.array([float(mp.siegeltheta(t)) for t in tt])
Ncount = np.array([np.sum(TS <= t) for t in tt])
S = Ncount - theta / np.pi - 1
L.check("θ(t)/π + 1 < 1/2 sur [1,5 ; 14] (θ(0) = 0 : partie lisse non significative près de 0) (la partie lisse du comptage n'atteint pas la demi-unité avant le premier zéro)",
        np.all(theta[(tt >= 1.5) & (tt <= 14)] / np.pi + 1 < .5), f"θ(T₁)/π + 1 = {float(mp.siegeltheta(TS[0])) / np.pi + 1:.4f}")
L.check("S(T) = N(T) − θ(T)/π − 1 reste dans ]−1, 1[ sur [1, 30] (observé ; aucune borne générale démontrée)",
        np.all(np.abs(S[tt >= 1]) < 1), f"min {S[tt >= 1].min():.3f}, max {S[tt >= 1].max():.3f}")
L.note("comptage démontré dans Lean (rectangles de ζ, axiomes standard) : N(15) = 1, N(22) = 2, N(28) = 3 ; premier zéro simple "
       "et ON (anchor_canonical_one, first_three_canonical_onLine)")
# 4. structure du premier zéro
dZ = float(mp.diff(mp.siegelz, TS[0]))
L.check("premier zéro simple : Z'(T₁) ≠ 0 et changement de signe de Z", abs(dZ) > 1e-3 and float(mp.siegelz(TS[0] - .01)) * float(mp.siegelz(TS[0] + .01)) < 0, f"Z'(T₁) = {dZ:.6f}")
# 5. homogénéité : amplitudes ON 2/|ρ_n|
amp = 2 / np.abs(.5 + 1j * TS)
L.check("amplitudes ON 2/|ρ_n| strictement décroissantes sur les 5000 zéros (hiérarchie ON, onLine_amplitude_hierarchy)",
        np.all(np.diff(amp) < 0), f"A₁ = {amp[0]:.4f}, A₂/A₁ = {amp[1] / amp[0]:.4f}, A₃/A₁ = {amp[2] / amp[0]:.4f}")
inv2 = 1 / (.25 + TS ** 2)
L.note(f"part du premier zéro dans Σ_{{n≤5000}} 1/|ρ|² : {inv2[0] / inv2.sum():.4f} (somme tronquée, queue non incluse ; E166 cite 0,216 pour la somme complète)")

# 6–8. canal de comptage J, fond li, trois mesures
X = 10000
PR = primes_upto(X + 200)
mid = (PR[:-1] + PR[1:]) / 2.0; mid = mid[mid < X]


def J_exact(y):
    s = 0.0
    for p in PR:
        if p > y:
            break
        k, pk = 1, p
        while pk <= y:
            s += 1.0 / k; k += 1; pk *= p
    return s


Jex = np.array([J_exact(y) for y in mid]); lg = np.log(mid)
li = np.array([float(mp.li(y)) for y in mid])
back = li - np.log(2) + np.array([float(mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [y, mp.inf])) for y in mid])
contrib = np.array([-2 * np.real(ei((.5 + 1j * T) * lg)) for T in TS])
full = back + contrib.sum(axis=0)
res_full = Jex - full
L.check("canal J, 5000 zéros : |J − F − Σb_n| < 0,5 aux milieux entre premiers ≤ 10⁴ (troncature non certifiée)",
        np.max(np.abs(res_full)) < .5, f"max {np.max(np.abs(res_full)):.3f}, RMS {np.sqrt(np.mean(res_full ** 2)):.4f}")
rows = []
starts = {"début": 0, "milieu": len(mid) // 2, "fin": len(mid) - 37}
for wname, i0 in starts.items():
    for m in (12, 24, 36):
        sl = slice(i0, i0 + m)
        rms_full = np.sqrt(np.mean(res_full[sl] ** 2))
        for n in (0, 1, 2):
            b = contrib[n, sl]
            res_wo = res_full[sl] + b
            rows.append(dict(fenetre=wname, m=m, x0=float(mid[sl][0]), zero=n + 1, signee=float(b.mean()),
                             absolue=float(np.abs(b).mean()), part_abs=float(np.abs(b).mean() / np.abs(contrib[:, sl]).mean(axis=1).sum()),
                             rms_sans=float(np.sqrt(np.mean(res_wo ** 2))), rms_avec=float(rms_full),
                             reduction=float(np.sqrt(np.mean(res_wo ** 2)) - rms_full),
                             rapport_li=float(np.abs(b).mean() / li[sl].mean())))
with open(os.path.join(OUT, "e239_windows.csv"), "w", newline="") as fh:
    wr = csv.DictWriter(fh, fieldnames=list(rows[0])); wr.writeheader(); wr.writerows(rows)
for r in rows:
    if r["m"] == 24:
        L.note(f"fenêtre {r['fenetre']} (24 premiers dès x = {r['x0']:.1f}), zéro {r['zero']} : signée {r['signee']:+.4f}, absolue "
               f"{r['absolue']:.4f} (part {r['part_abs']:.4f}), réduction RMS {r['reduction']:+.4f}, |b|/li {r['rapport_li']:.2e}")
first_dom = [r for r in rows if r["zero"] == 1]
sec = {(r["fenetre"], r["m"]): r for r in rows if r["zero"] == 2}
nd = sum(r["absolue"] > sec[(r["fenetre"], r["m"])]["absolue"] for r in first_dom)
L.check("contribution absolue du zéro 1 supérieure à celle du zéro 2 sur au moins une fenêtre ET inférieure sur au moins une "
        "(aucune domination universelle par fenêtre)", 0 < nd < len(first_dom), f"{nd}/{len(first_dom)} fenêtres")
red_neg = sum(r["reduction"] < 0 for r in rows)
L.check("chacun des trois premiers zéros réduit l'erreur de reconstruction sur toutes les fenêtres 12/24/36 (début, milieu, "
        "fin) : retirer sa contribution augmente le RMS local", red_neg == 0, f"{len(rows) - red_neg}/{len(rows)} cas")
glob = []
for n in range(3):
    glob.append(np.sqrt(np.mean((res_full + contrib[n]) ** 2)) - np.sqrt(np.mean(res_full ** 2)))
L.check("sur tout x ≤ 10⁴, retirer le zéro 1 dégrade la reconstruction plus que retirer le zéro 2 ou 3",
        glob[0] > glob[1] and glob[0] > glob[2], ", ".join(f"zéro {i + 1}: +{g:.4f}" for i, g in enumerate(glob)))
L.check("relation au fond : |b₁|/li décroît (∝ 1/(T₁√x) au facteur log près) entre début et fin",
        first_dom[0]["rapport_li"] > first_dom[-1]["rapport_li"], f"{first_dom[0]['rapport_li']:.2e} → {first_dom[-1]['rapport_li']:.2e}")
# 9. invariant transmissible ?
L.note("propriétés du premier événement démontrées (Lean) : ON, simple, mode borné, courant réduit plat, premier membre "
       "canonique (aucun prédécesseur) ; chacune est INDIVIDUELLE. Transmission à l'arrivée = test E240 C/E "
       "(two_point_current_transport_iff_radialFactor) : caractérisation du but, aucune flèche. Sonde ProbeE239_FirstZero : but "
       ":399 inchangé")
L.note("contre-modèles : regimeWitness (premier zéro en ligne, jumeaux hors ligne ensuite, même miroir et réalité sur la ligne) ; "
       "Λ(s − δ)Λ(s + δ) (même équation fonctionnelle) : l'état ON du premier membre ne se transmet par aucune structure partagée")

# figures
fig, ax = plt.subplots(2, 2, figsize=(14, 9))
ax[0, 0].plot(tt, Xv, color=PAL[0], lw=1.2); ax[0, 0].axhline(0, color="#888", lw=.6)
for r in roots:
    ax[0, 0].axvline(r, color=PAL[1], lw=.6, ls="--")
ax[0, 0].set_title("A — Ξ(t) = ξ(1/2 + it), trois premiers zéros"); ax[0, 0].set_xlabel("t"); ax[0, 0].grid(alpha=.25)
uu = np.linspace(0, 1.5, 300)
ax[0, 1].plot(uu, [float(Phi(u)) for u in uu], color=PAL[2]); ax[0, 1].set_title("B — noyau de Fourier Φ(u) > 0")
ax[0, 1].set_xlabel("u"); ax[0, 1].grid(alpha=.25)
ax[1, 0].plot(tt, theta / np.pi + 1, color=PAL[0], label="θ(t)/π + 1")
ax[1, 0].step(tt, Ncount, where="post", color="#222", label="N(t)")
ax[1, 0].plot(tt, S, color=PAL[1], label="S(t)"); ax[1, 0].axhline(.5, color="#888", lw=.6, ls=":")
ax[1, 0].set_title("C — variation d'argument et comptage"); ax[1, 0].legend(fontsize=8); ax[1, 0].grid(alpha=.25)
for n, c in zip(range(3), PAL):
    ax[1, 1].plot(mid[:300], contrib[n, :300], color=c, lw=.9, label=f"b_{n + 1}(x)")
ax[1, 1].plot(mid[:300], res_full[:300], color="#888", lw=.7, label="résidu J − F − Σ₅₀₀₀")
ax[1, 1].set_title("D — contributions des trois premiers zéros, canal J"); ax[1, 1].set_xlabel("x"); ax[1, 1].legend(fontsize=8)
ax[1, 1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e239_fig.{ext}"), dpi=120)
plt.close(fig)
save(OUT, "e239", L, dict(roots=roots, global_degradation=[float(g) for g in glob],
                          first_beats_second_windows=f"{nd}/{len(first_dom)}",
                          verdict="FIRST_ZERO_CAUSE = position fixée par Ξ entière (comptage certifié, changement de signe) ; aucune cause locale ; FIRST_ZERO_ARITHMETIC_SHARE = dépendante de la fenêtre"), T0)
