#!/usr/bin/env python3
"""E163b (figure) — les trois premiers zéros publiés ON et trois paires OFF hypothétiques aux mêmes hauteurs.

Même construction que E163 (e163_on_off_tower_geometry.py) : Tour ramenée à √x, Γ_ρ(u) = e^{u(ρ−1/2)}/ρ, u = log x ∈ [0, 4],
premiers ≤ 53 ; plan des valeurs : axe arithmétique = axe réel (porte les contacts), axe critique = axe imaginaire,
origine (0, 0) = centre de la Tour ; plan des membres : Re s = 0, ligne critique Re s = 1/2, Re s = 1, centre 1/2 + iT_n.
OFF hypothétique : d = 0,1 (monde décalé W_0,1, comme E163), ρ± = 1/2 ± d + iT_n, le second étant le miroir du premier.

Deux normalisations sont tracées, chacune nommée sur son panneau :
  (E163) facteur commun |ρ_1| pour toutes les Tours : Z = |ρ_1|·Γ_ρ ;
  (propre) facteur |ρ_ON(T_n)| de la hauteur de la Tour : Z = |ρ_n|·Γ_ρ.
Questions de l'auteur : (1) les Tours ON des trois premiers zéros s'enroulent-elles à l'intérieur de la première ?
(2) une paire OFF a-t-elle la même Tour et le même centre que le membre ON de même hauteur, et peut-elle passer inaperçue ?
Toutes les réponses sont des assertions exécutées avant le dessin.

CORRECTION DES LÉGENDES (2026-10-05, audit E173, AUDIT_SOLUTION_20261005.md §10-§11) : la forme « cercle × cosh(du) »
n'est exacte que SANS les dénominateurs 1/ρ± ; avec les dénominateurs exacts, la demi-somme en diffère (écart mesuré,
imprimé) ; la demi-somme d'une paire isolée n'est pas « ce que lit le côté arithmétique » (celui-ci lit la somme de
TOUS les termes, et le reste lissé lit les termes −m x^ρ/(ρ(ρ+1))). L'origine (0, 0) est le pôle de rotation des Tours.
Sorties corrigées sous de nouveaux noms (*_corrige.png, *_output_corrige.md) ; versions antérieures conservées.
"""
import math, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Wedge

HERE = os.path.dirname(os.path.abspath(__file__))
TS = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()][:3]
D, U = 0.1, 4.0
ON = [0.5 + 1j * t for t in TS]
OFFP = [0.5 + D + 1j * t for t in TS]
OFFM = [1 - np.conj(r) for r in OFFP]                     # miroir : 1 − conj ρ₊ = 1/2 − d + iT
N1 = abs(ON[0])
PR = [p for p in range(2, 54) if all(p % q for q in range(2, int(p ** .5) + 1))]
uu = np.linspace(0, U, 40001)

def G(rho, u): return np.exp(np.asarray(u) * (rho - 0.5)) / rho
def contacts_u(rho, t):
    return np.array([(np.angle(rho) + k * np.pi) / t for k in range(0, 400) if (np.angle(rho) + k * np.pi) / t <= U])

L = []
def check(label, cond, detail):
    L.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label

# ------------------------------------------------------------------ (1) les trois Tours ON
for n, (t, r) in enumerate(zip(TS, ON), 1):
    zp = abs(r) * G(r, uu)                                 # normalisation propre
    check(f"ON T_{n} rayon propre constant", np.max(np.abs(np.abs(zp) - 1)) < 1e-12,
          f"max |rayon − 1| = {np.max(np.abs(np.abs(zp) - 1)):.1e} : cercle, aucune spirale")
    w = np.gradient(np.unwrap(np.angle(zp)), uu)
    check(f"ON T_{n} vitesse angulaire = T_{n}", np.max(np.abs(w - t)) < 1e-6, f"T_{n} = {t:.9f}")
    nturn = int(t * U / (2 * np.pi))
    m = uu <= nturn * 2 * np.pi / t
    check(f"ON T_{n} centre (0, 0)", abs(np.mean(zp[m])) < 2e-3,
          f"moyenne sur {nturn} tours complets = {abs(np.mean(zp[m])):.1e}")
    zc = N1 * G(r, uu)                                     # normalisation E163 (facteur commun |ρ_1|)
    rc = N1 / abs(r)
    check(f"ON T_{n} rayon E163 constant", np.max(np.abs(np.abs(zc) - rc)) < 1e-12,
          f"rayon = |ρ_1|/|ρ_{n}| = {rc:.6f}, constant sur tout u ∈ [0, {U:.0f}]")
# même ensemble de points en normalisation propre : chaque point d'une Tour est sur le cercle unité commun
_pts = [abs(r) * G(r, uu) for r in ON]
check("ON trois Tours = même cercle (normalisation propre)",
      max(np.max(np.abs(np.abs(z) - 1)) for z in _pts) < 1e-12 and max(abs(np.mean(z[uu <= int(t * U / (2 * np.pi)) * 2 * np.pi / t])) for z, t in zip(_pts, TS)) < 2e-3,
      "les trois rayons propres valent 1 à 1e−12 près et les trois centres sont l'origine : un seul cercle, parcouru à trois vitesses T_1, T_2, T_3")
rads = [N1 / abs(r) for r in ON]
check("ON aucune spirale vers l'intérieur", all(np.max(np.abs(np.abs(N1 * G(r, uu)) - N1 / abs(r))) < 1e-12 for r in ON),
      f"en normalisation E163, rayons {rads[0]:.4f}, {rads[1]:.4f}, {rads[2]:.4f} : cercles concentriques de rayon constant ; "
      "l'écart entre eux est le seul facteur d'amplitude 1/|ρ|, aucune Tour ne s'enroule vers le centre")
# enroulement au sens compilé (TowerWinding) : sur l'axe des premiers, le contact k arrive plus tôt
uk = [contacts_u(r, t) for r, t in zip(ON, TS)]
check("enroulement = contacts plus tôt sur l'axe des premiers", all(uk[j + 1][k] < uk[j][k] for j in range(2) for k in range(1, len(uk[0]))),
      f"u_k(T_3) < u_k(T_2) < u_k(T_1) pour k = 1..{len(uk[0]) - 1} ; c'est la position du contact le long de log x, "
      "pas une position dans le plan des valeurs")

# ------------------------------------------------------------------ (2) les paires OFF aux mêmes hauteurs
rows = []
for n, (t, r0, rp, rm) in enumerate(zip(TS, ON, OFFP, OFFM), 1):
    check(f"OFF T_{n} miroir", abs(rm - (0.5 - D + 1j * t)) < 1e-15, "ρ₋ = 1 − conj ρ₊ = 1/2 − d + iT")
    n0 = abs(r0)
    zp_, zm_ = n0 * G(rp, uu), n0 * G(rm, uu)
    for lab, z, rr in (("ρ₊", zp_, rp), ("ρ₋", zm_, rm)):
        w = np.gradient(np.unwrap(np.angle(z)), uu)
        check(f"OFF T_{n} {lab} même rotation", np.max(np.abs(w - t)) < 1e-6, "vitesse angulaire = T_n, celle du membre ON")
        ratio = np.abs(z) / (np.exp((rr.real - 0.5) * uu) * n0 / abs(rr))
        check(f"OFF T_{n} {lab} rayon e^(±du)", np.max(np.abs(ratio - 1)) < 1e-12,
              f"rayon = e^({rr.real - .5:+.1f}u)·|ρ_ON|/|{lab}| : spirale, pas le cercle ON (sauf d = 0)")
    half = (zp_ + zm_) / 2
    zon = n0 * G(r0, uu)
    # demi-somme : |ρ_ON|·e^{iTu}·(e^{du}/ρ₊ + e^{−du}/ρ₋)/2 ; écart au cercle ON
    dev = np.abs(half - zon)
    cosh_dev = np.abs(np.abs(half) - np.cosh(D * uu))
    du = contacts_u(rp, t) - contacts_u(r0, t)[: len(contacts_u(rp, t))]
    rows.append((n, t, np.max(np.abs(np.abs(zp_) - 1)), dev.max(), np.cosh(D * U) - 1, np.max(np.abs(du))))
    check(f"OFF T_{n} demi-somme ≈ cercle ON × cosh(du) (forme sans dénominateurs ; écart mesuré)", np.max(cosh_dev) < 2e-3,
          f"max ||demi-somme| − cosh(du)| = {np.max(cosh_dev):.1e} (correction d/T² seulement)")
    check(f"OFF T_{n} même centre", abs(np.mean(half[uu <= int(t * U / (2 * np.pi)) * 2 * np.pi / t])) < 3e-2,
          "centre de la demi-somme = origine (0, 0), comme ON ; centre des membres = 1/2 + iT_n, comme ON")
    check(f"OFF T_{n} contacts au même endroit", np.max(np.abs(du)) < 1e-3,
          f"décalage des contacts sur l'axe des premiers ≤ {np.max(np.abs(du)):.1e} en log x (< 1/(πT) = {1 / (np.pi * t):.1e})")

eps = 0.01
u_hor = math.acosh(1 + eps) / D
check("horizon d'inaperçu (1 %)", abs(np.cosh(D * u_hor) - 1.01) < 1e-12 and np.all(np.cosh(D * uu[uu < u_hor]) < 1.01),
      f"la demi-somme reste à 1 % du cercle ON tant que u < arccosh(1,01)/d = {u_hor:.3f}, x < {math.exp(u_hor):.2f} pour d = 0,1 ; "
      f"pour d = 0,01 : x < {math.exp(math.acosh(1 + eps) / 0.01):.3e} ; pour d = 0,001 : x < e^{math.acosh(1 + eps) / 0.001:.0f}")

# ------------------------------------------------------------------ dessin
C_ON = ["#1f5fa8", "#2e86c1", "#76b7e5"]
C_P = ["#c0392b", "#e67e22", "#f1c40f"]
C_M = ["#7d3c98", "#a569bd", "#d2b4de"]
C_AX = "#333333"
fig = plt.figure(figsize=(26, 25), dpi=100)
gs = fig.add_gridspec(3, 4, width_ratios=[0.55, 1.3, 0.55, 1.3], height_ratios=[1.0, 1.0, 0.62], wspace=0.28, hspace=0.27)

def member_plane(ax, pts, title):
    ax.set_xlim(-0.3, 1.3); ax.set_ylim(TS[0] - 2.5, TS[2] + 2.5)
    ax.axvline(0, color="black", lw=1.6); ax.text(0.01, TS[2] + 2.3, "Re s = 0\n(axe zéro)", fontsize=8.5, va="top")
    ax.axvline(0.5, color=C_ON[0], lw=1.6, ls="--")
    ax.text(0.51, TS[0] - 2.4, "ligne critique\nRe s = 1/2", color=C_ON[0], fontsize=8.5)
    ax.axvline(1, color="gray", lw=1.0, ls=":"); ax.text(0.98, TS[2] + 2.3, "Re s = 1", color="gray", fontsize=8.5, va="top", ha="right")
    for n, t in enumerate(TS, 1):
        ax.axhline(t, color=C_AX, lw=0.8, ls="-.")
        ax.text(-0.28, t - 0.75, f"T_{n} = {t:.4f}", fontsize=8, color=C_AX)
        ax.plot(0.5, t, "s", ms=11, mfc="none", mec=C_AX, mew=1.6, zorder=5)
        ax.text(0.53, t - 0.75, f"centre 1/2 + iT_{n}", fontsize=8)
    for x, y, c, lab in pts:
        ax.plot(x, y, "o", ms=10, color=c, mec="black", zorder=6)
        ax.text(x + (0.06 if x >= 0.5 else -0.06), y + 0.45, lab, ha="left" if x >= 0.5 else "right", color=c, fontsize=8.5, weight="bold")
    ax.set_xlabel("Re s  (profondeur β)"); ax.set_ylabel("Im s  (hauteur)"); ax.set_title(title, fontsize=10.5); ax.grid(alpha=0.2)

def value_axes(ax, lim, xlabel):
    ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_aspect("equal")
    for (a1, a2, col) in ((0, 90, "#eaf1fb"), (90, 180, "#fbf3e6"), (180, 270, "#eaf1fb"), (270, 360, "#fbf3e6")):
        ax.add_patch(Wedge((0, 0), lim * 1.5, a1, a2, color=col, zorder=0))
    ax.axhline(0, color=C_AX, lw=1.8, zorder=1); ax.axvline(0, color=C_AX, lw=1.8, ls="--", zorder=1)
    ax.text(-lim * 0.98, -0.03 * lim, "axe arithmétique\n(axe réel des valeurs,\nporte les contacts)", ha="left", va="top",
            fontsize=8.5, color=C_AX, bbox=dict(fc="white", ec="none", alpha=0.8, pad=0.4))
    ax.text(0.03 * lim, lim * 0.97, "axe critique\n(axe imaginaire\ndes valeurs)", ha="left", va="top", fontsize=8.5,
            color=C_AX, bbox=dict(fc="white", ec="none", alpha=0.8, pad=0.4))
    ax.plot(0, 0, "+", ms=18, mew=2.4, color="black", zorder=9)
    ax.annotate("origine (0, 0)\n= centre de toutes les Tours", (0, 0), xytext=(-0.98 * lim, -0.9 * lim), fontsize=8.5,
                arrowprops=dict(arrowstyle="->", lw=0.8))
    ax.set_xlabel(xlabel); ax.set_ylabel("Im")

# --- ligne 1 : ON
ax = fig.add_subplot(gs[0, 0])
member_plane(ax, [(0.5, t, C_ON[n], f"ρ_{n+1} = 1/2 + iT_{n+1}") for n, t in enumerate(TS)],
             "Plan des membres — ON\n(trois premiers zéros publiés, chacun au centre)")
ax = fig.add_subplot(gs[0, 1]); LIM = 1.6
value_axes(ax, LIM, "Re(normalisation E163 : |ρ_1|·x^{ρ−1/2}/ρ, facteur commun)")
for n, (t, r) in enumerate(zip(TS, ON)):
    z = N1 * G(r, uu)
    ax.plot(z.real, z.imag, color=C_ON[n], lw=2.2 - 0.5 * n, label=f"Tour ON T_{n+1} : cercle, rayon constant {N1 / abs(r):.4f} = |ρ_1|/|ρ_{n+1}|")
    for p in PR:
        w = N1 * G(r, math.log(p)); ax.plot(w.real, w.imag, "D", ms=3.5, color=C_ON[n], mec="black", zorder=7)
    for c in contacts_u(r, t)[:2]:
        w = N1 * G(r, c); ax.plot(w.real, 0, "o", ms=7, color=C_ON[n], mec="black", zorder=8)
ax.legend(loc="lower right", fontsize=8.5)
ax.set_title("Plan des valeurs — trois Tours ON, normalisation E163 (facteur commun |ρ_1|)\n"
             "trois cercles concentriques de centre (0, 0) ; aucun ne spirale : l'écart des rayons\n"
             "est le seul facteur d'amplitude 1/|ρ|, constant le long des premiers", fontsize=10)
ax = fig.add_subplot(gs[0, 2])
member_plane(ax, [(0.5 + D, t, C_P[n], f"ρ₊(T_{n+1})") for n, t in enumerate(TS)] +
             [(0.5 - D, t, C_M[n], f"ρ₋(T_{n+1})") for n, t in enumerate(TS)],
             "Plan des membres — OFF HYPOTHÉTIQUE\n(trois paires miroir, d = 0,1, aucun membre au centre)")
ax = fig.add_subplot(gs[0, 3])
value_axes(ax, LIM, "Re(normalisation E163 : |ρ_1|·x^{ρ−1/2}/ρ, facteur commun)")
for n, (t, r0, rp, rm) in enumerate(zip(TS, ON, OFFP, OFFM)):
    z0 = N1 * G(r0, uu); ax.plot(z0.real, z0.imag, color=C_ON[n], lw=0.9, ls=":")
    for rr, col, s in ((rp, C_P[n], "₊"), (rm, C_M[n], "₋")):
        z = N1 * G(rr, uu)
        ax.plot(z.real, z.imag, color=col, lw=0.9, label=f"Tour{s} T_{n+1} : spirale {'vers l’extérieur' if s == '₊' else 'vers l’intérieur'}")
        ax.plot(z[0].real, z[0].imag, "o", ms=6, mfc="white", mec=col, mew=1.6, zorder=7)
        ax.plot(z[-1].real, z[-1].imag, "X", ms=8, color=col, mec="black", zorder=7)
ax.legend(loc="lower right", fontsize=7.8, ncol=2)
ax.set_title("Plan des valeurs — trois paires OFF hypothétiques, même normalisation\n"
             "pointillés : cercles ON de même hauteur ; même centre (0, 0), même rotation T_n ;\n"
             "○ début u = 0, ✕ fin u = 4", fontsize=10)

# --- ligne 2 : normalisation propre
ax = fig.add_subplot(gs[1, 0:2]); LIM2 = 1.6
value_axes(ax, LIM2, "Re(normalisation propre : |ρ_ON(T_n)|·x^{ρ−1/2}/ρ)")
for n, (t, r) in enumerate(zip(TS, ON)):
    z = abs(r) * G(r, uu)
    ax.plot(z.real, z.imag, color=C_ON[n], lw=6 - 2 * n, alpha=0.9, label=f"Tour ON T_{n+1} (rayon {np.abs(z).mean():.12f})", zorder=3 + n)
    for p in PR[:6]:
        w = abs(r) * G(r, math.log(p)); ax.plot(w.real, w.imag, "D", ms=5, color=C_ON[n], mec="black", zorder=8)
        if n == 0: ax.annotate(f"p={p}", (w.real, w.imag), xytext=(w.real * 1.13, w.imag * 1.13), fontsize=7.5, color=C_ON[n], ha="center")
ax.legend(loc="lower right", fontsize=9)
ax.set_title("Plan des valeurs — trois Tours ON, chacune ramenée par son propre |ρ_n|\n"
             "UN SEUL cercle de rayon 1 et de centre (0, 0) : les trois Tours sont le même cercle,\n"
             "parcouru à trois vitesses T_1 < T_2 < T_3 (losanges : 2, 3, 5, 7, 11, 13 à des angles différents)", fontsize=10)
ax = fig.add_subplot(gs[1, 2:4])
value_axes(ax, LIM2, "Re(normalisation propre : |ρ_ON(T_n)|·x^{ρ−1/2}/ρ)")
th = np.linspace(0, 2 * np.pi, 400)
ax.plot(np.cos(th), np.sin(th), color=C_ON[0], lw=3, label="cercle ON commun (les trois Tours ON)", zorder=3)
for n, (t, r0, rp, rm) in enumerate(zip(TS, ON, OFFP, OFFM)):
    n0 = abs(r0)
    zp_, zm_ = n0 * G(rp, uu), n0 * G(rm, uu)
    ax.plot(zp_.real, zp_.imag, color=C_P[n], lw=0.6, alpha=0.8)
    ax.plot(zm_.real, zm_.imag, color=C_M[n], lw=0.6, alpha=0.8)
    h = (zp_ + zm_) / 2
    ax.plot(h.real, h.imag, color="black", lw=0.35, label="demi-somme de la paire isolée (termes bruts, dénominateurs exacts)" if n == 0 else None, zorder=4)
ax.plot([], [], color=C_P[0], label="Tours₊ (spirales vers l’extérieur), trois hauteurs")
ax.plot([], [], color=C_M[0], label="Tours₋ (spirales vers l’intérieur), trois hauteurs")
ax.legend(loc="lower right", fontsize=8.5)
ax.set_title("Plan des valeurs — paires OFF, normalisation propre\n"
             "chaque spirale quitte le cercle (e^{±du}) ; la demi-somme de la paire isolée suit cosh(du)\n"
             f"(forme exacte SANS dénominateurs ; avec 1/ρ± exacts, écart mesuré au tableau) : cosh(dU) − 1 ≤ {np.cosh(D * U) - 1:.3f} à u = 4, < 1 % tant que x < {math.exp(u_hor):.2f} (d = 0,1)", fontsize=10)

# --- ligne 3 : rayon et contacts le long de l'axe arithmétique
ax = fig.add_subplot(gs[2, 0:2])
for n, (t, r0, rp, rm) in enumerate(zip(TS, ON, OFFP, OFFM)):
    n0 = abs(r0)
    ax.plot(uu, np.abs(n0 * G(r0, uu)), color=C_ON[n], lw=3 - n, label=f"ON T_{n+1} : rayon constant 1" if n == 0 else f"ON T_{n+1} (confondu)")
    ax.plot(uu, np.abs(n0 * G(rp, uu)), color=C_P[n], lw=1.2, label=f"OFF₊ T_{n+1} : e^(+du)" if n == 0 else None)
    ax.plot(uu, np.abs(n0 * G(rm, uu)), color=C_M[n], lw=1.2, label=f"OFF₋ T_{n+1} : e^(−du)" if n == 0 else None)
ax.plot(uu, np.cosh(D * uu), color="black", lw=1.4, ls="--", label="cosh(du) : forme sans dénominateurs (la demi-somme exacte en diffère, écart mesuré)")
for p in PR:
    ax.axvline(math.log(p), color="gray", lw=0.5, alpha=0.6); ax.text(math.log(p), 1.56, str(p), fontsize=7, ha="center", color="gray")
ax.set_xlim(0, U); ax.set_ylim(0.5, 1.62); ax.grid(alpha=0.25); ax.legend(loc="upper left", fontsize=8.5)
ax.set_xlabel("u = log x  (ordre croissant des premiers ; traits gris = premiers)"); ax.set_ylabel("rayon (normalisation propre)")
ax.set_title("Rayon le long de l'axe arithmétique, trois hauteurs : hauteur = rotation, profondeur = dilatation", fontsize=10)

ax = fig.add_subplot(gs[2, 2:4]); ax.axis("off")
tab = "\n".join(f"  T_{n} = {t:9.6f} | spirale max |r−1| {a:.3f} | demi-somme − ON ≤ {b:.3f} | cosh(dU)−1 = {c:.3f} | Δ contacts ≤ {e:.1e}"
                for n, t, a, b, c, e in rows)
txt = ("CONSTATS (assertions exécutées avant le dessin)\n\n"
       "ON : les trois premiers zéros ont la MÊME Tour, un cercle de centre (0, 0) ; aucune ne\n"
       "     s'enroule vers l'intérieur de la première dans le plan des valeurs. Normalisation\n"
       "     commune : cercles concentriques, écart = facteur d'amplitude 1/|ρ| seul.\n"
       "     « Enroulement » compilé (E151) = le contact k arrive plus tôt le long de log x.\n\n"
       "OFF : même centre (0, 0), même centre des membres 1/2 + iT_n, même rotation T_n,\n"
       "     mêmes contacts à 1e−3 près ; chaque spirale prise seule n'est pas le cercle ;\n"
       "     demi-somme de la paire isolée ≈ cercle ON × cosh(du) : exact sans les\n"
       "     dénominateurs 1/ρ± ; écart d'ordre 2 en d (ce n'est pas la somme collective),\n"
       "     inaperçu jusqu'à un horizon qui croît comme 1/d.\n\n" + tab +
       f"\n\nd = {D} ; u ∈ [0, {U:.0f}] ; |ρ_1| = {N1:.6f} ; horizon 1 % : u < {u_hor:.3f} (d = 0,1).")
ax.text(0.0, 0.98, txt, va="top", family="monospace", fontsize=9.6, bbox=dict(boxstyle="round", fc="white", ec="black"))
fig.suptitle("E163b — trois premiers zéros ON et trois paires OFF hypothétiques aux mêmes hauteurs (d = 0,1), conventions de E163",
             fontsize=15, y=0.92)
OUTP = os.path.join(HERE, "e163b_three_zeros_on_off_towers_corrige.png")
fig.savefig(OUTP, bbox_inches="tight")

out = ["# E163b — trois premiers zéros ON, trois paires OFF hypothétiques aux mêmes hauteurs", "",
       f"T = {', '.join(f'{t:.9f}' for t in TS)} ; d = {D} ; u ∈ [0, {U:.0f}] ; conventions de E163.", ""] + L + ["",
       "| n | T_n | max \\|rayon spirale − 1\\| | max \\|demi-somme − ON\\| | cosh(dU) − 1 | décalage max des contacts |",
       "|---|---|---|---|---|---|"] + [f"| {n} | {t:.6f} | {a:.4f} | {b:.4f} | {c:.4f} | {e:.1e} |" for n, t, a, b, c, e in rows] + [
       "", f"Figure : {os.path.basename(OUTP)}. Toutes les assertions passent."]
open(os.path.join(HERE, "e163b_three_zeros_on_off_towers_output_corrige.md"), "w").write("\n".join(out) + "\n")
print("\n".join(out))
