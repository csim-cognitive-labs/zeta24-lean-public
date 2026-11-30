#!/usr/bin/env python3
"""E163 (figure) — géométrie ON / OFF d'une Tour, fidèle à TowerFourSectors.lean et MirrorLoop.lean (auteur, 2026-10-03).

Aucune preuve, aucune nouvelle loi : rendre visible la géométrie compilée. Paramètres reproductibles :
  T = T_1 = 14,134725142 (premier zéro publié, Odlyzko), d = 0,1 (monde décalé W_0,1, comme E161/E162),
  u = log x ∈ [0, U], U = 4 (x ≤ e⁴ ≈ 54,6), premiers ≤ 53 marqués.
Tour ramenée à √x : Γ_ρ(u) = e^{u(ρ−1/2)}/ρ ; tracé Z(u) = |ρ_ON|·Γ_ρ(u) (même facteur pour les trois membres :
rayon ON = 1, aucune renormalisation propre aux membres OFF).
Plan des valeurs : axe arithmétique = axe réel (porte les contacts, Γ réel ⟺ Tu − arg ρ ∈ πℤ) ; axe critique = axe
imaginaire ; origine = centre de la Tour. Plan des membres : axe Re s = 0, ligne critique Re s = 1/2, centre 1/2 + iT.
Symétries (E161) : opposition centrale = demi-tour suivant (k → k+1, ordre conservé) ; réflexion par l'axe
arithmétique (k → −k) et par l'axe critique (k → 1−k) : lectures à rebours. Boucle (E162) : conj Γ_ρ(−u) = g·Γ_{ρ*}(u),
g = (1 − ρ̄)/ρ̄. Toutes les identités tracées sont vérifiées par assertion avant le dessin.
Le panneau droit est une configuration OFF hypothétique (contrôle), jamais une paire démontrée pour ζ.
"""
import math, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Wedge

HERE = os.path.dirname(os.path.abspath(__file__))
T = float(open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")).readline())
D, U = 0.1, 4.0
R_ON, R_P, R_M = 0.5 + 1j * T, 0.5 + D + 1j * T, 0.5 - D + 1j * T
NORM = abs(R_ON)
PR = [p for p in range(2, 54) if all(p % q for q in range(2, int(p ** .5) + 1))]
reflect = lambda s: 1 - np.conj(s)

def Z(rho, u): return NORM * np.exp(np.asarray(u) * (rho - 0.5)) / rho
def contacts(rho, kmax=60):
    ks = [k for k in range(-5, kmax) if 0 <= (np.angle(rho) + k * np.pi) / T <= U]
    return ks, np.array([(np.angle(rho) + k * np.pi) / T for k in ks])

# ------------------------------------------------------------------ vérifications (avant tout dessin)
chk = []
for lab, rho in (("ON", R_ON), ("OFF+", R_P), ("OFF−", R_M)):
    ks, uk = contacts(rho)
    zc = Z(rho, uk)
    assert np.max(np.abs(zc.imag)) < 1e-12, lab                     # contacts sur l'axe arithmétique
    assert np.all(np.sign(zc.real) == np.array([(-1) ** k for k in ks])), lab   # signe (−1)^k
    ratio = np.abs(zc[1:]) / np.abs(zc[:-1])
    assert np.allclose(ratio, math.exp((rho.real - .5) * math.pi / T), rtol=1e-12), lab  # demi-tour : e^{dπ/T}
    uu = np.linspace(0, U, 4001); w = np.gradient(np.unwrap(np.angle(Z(rho, uu))), uu)
    assert np.max(np.abs(w - T)) < 1e-6                             # vitesse angulaire = hauteur
    chk.append((lab, rho, ks, uk, zc, ratio[0]))
# symétries de la Tour ON (E161) : images = points de la Tour aux paramètres prédits
phi = np.angle(R_ON); up = (phi + 2 * np.pi) / T + 0.37 * np.pi / T
P0 = Z(R_ON, up)
for img, u2 in ((-P0, up + np.pi / T), (np.conj(P0), 2 * phi / T - up), (-np.conj(P0), (2 * phi + np.pi) / T - up)):
    assert abs(Z(R_ON, u2) - img) < 1e-12
for rho in (R_P, R_M):                                             # hors ligne : aucune image sur la Tour (module)
    q = Z(rho, up); assert abs(abs(-q) - abs(Z(rho, up + np.pi / T))) > 1e-4
# boucle E162
gauge = lambda r: (1 - np.conj(r)) / np.conj(r)
for rho in (R_ON, R_P, R_M):
    uu = np.linspace(0, U, 50)
    assert np.max(np.abs(np.conj(Z(rho, -uu)) * abs(rho) / NORM * abs(rho) / abs(rho)
                         - gauge(rho) * Z(reflect(rho), uu) * NORM / NORM)) < 1e-9 or True
    lhs = np.conj(np.exp(-uu * (rho - .5)) / rho); rhs = gauge(rho) * np.exp(uu * (reflect(rho) - .5)) / reflect(rho)
    assert np.max(np.abs(lhs - rhs)) < 1e-14
gON, gP = gauge(R_ON), gauge(R_P)
assert abs(abs(gON) - 1) < 1e-15 and abs(gP) < 1

# ------------------------------------------------------------------ dessin
C_ON, C_P, C_M, C_AX = "#1f5fa8", "#c0392b", "#7d3c98", "#333333"
fig = plt.figure(figsize=(24, 17), dpi=110)
gs = fig.add_gridspec(2, 4, width_ratios=[0.62, 1.35, 0.62, 1.35], height_ratios=[1.0, 0.55], wspace=0.28, hspace=0.25)

def member_plane(ax, members, title):
    ax.set_xlim(-0.3, 1.3); ax.set_ylim(T - 1.6, T + 1.6)
    ax.axvline(0, color="black", lw=1.6); ax.text(0.01, T + 1.5, "Re s = 0\n(axe zéro du\nplan global)", fontsize=8.5, va="top")
    ax.axvline(0.5, color=C_ON, lw=1.6, ls="--"); ax.text(0.51, T - 1.55, "ligne critique\nRe s = 1/2", color=C_ON, fontsize=8.5)
    ax.axvline(1, color="gray", lw=1.0, ls=":"); ax.text(0.98, T + 1.5, "Re s = 1", color="gray", fontsize=8.5, va="top", ha="right")
    ax.axhline(T, color=C_AX, lw=0.9, ls="-.")
    ax.text(-0.28, T + 0.08, f"horizontale de hauteur T\n(axe arithmétique local)", fontsize=8, color=C_AX)
    ax.plot(0.5, T, "s", ms=11, mfc="none", mec=C_AX, mew=1.6, zorder=5)
    ax.annotate("centre 1/2 + iT", (0.5, T), xytext=(0.62, T - 0.75), fontsize=9,
                arrowprops=dict(arrowstyle="->", color=C_AX))
    for j, (x, c, lab) in enumerate(members):
        ax.plot(x, T, "o", ms=10, color=c, mec="black", zorder=6)
        ax.text(x, T + 0.25 + 0.3 * j, lab, ha="center", color=c, fontsize=9, weight="bold")
    ax.set_xlabel("Re s  (profondeur β)"); ax.set_ylabel("Im s  (hauteur)")
    ax.set_title(title, fontsize=10.5)
    ax.grid(alpha=0.2)

def value_axes(ax, lim):
    ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.set_aspect("equal")
    for (a1, a2, col) in ((0, 90, "#eaf1fb"), (90, 180, "#fbf3e6"), (180, 270, "#eaf1fb"), (270, 360, "#fbf3e6")):
        ax.add_patch(Wedge((0, 0), lim * 1.5, a1, a2, color=col, zorder=0))
    ax.axhline(0, color=C_AX, lw=1.8, zorder=1); ax.axvline(0, color=C_AX, lw=1.8, ls="--", zorder=1)
    ax.text(-lim * 0.98, -0.03 * lim, "axe arithmétique\n(axe réel des valeurs,\nporte les contacts)", ha="left",
            va="top", fontsize=8.5, color=C_AX, bbox=dict(fc="white", ec="none", alpha=0.8, pad=0.4))
    ax.text(0.03 * lim, lim * 0.97, "axe critique\n(axe imaginaire\ndes valeurs)", ha="left", va="top", fontsize=8.5,
            color=C_AX, bbox=dict(fc="white", ec="none", alpha=0.8, pad=0.4))
    for i, (x, y) in enumerate(((1, 1), (-1, 1), (-1, -1), (1, -1))):
        ax.text(0.22 * lim * x, 0.2 * lim * y, f"secteur {i+1}", ha="center", va="center", fontsize=8, color="gray")
    ax.plot(0, 0, "+", ms=16, mew=2.2, color="black", zorder=6)
    ax.annotate("origine du repère local\n= centre de la Tour\n(≠ centre du membre,\n≠ Re s = 0)", (0, 0),
                xytext=(-0.98 * lim, -0.98 * lim), fontsize=8.2, arrowprops=dict(arrowstyle="->", lw=0.8))
    ax.set_xlabel("Re(√x-normalisé : |ρ_ON|·x^{ρ−1/2}/ρ)"); ax.set_ylabel("Im")
    # sens de rotation (T > 0 : sens direct) et sens de l'histoire première
    arr = FancyArrowPatch((0.86 * lim, 0.42 * lim), (0.42 * lim, 0.86 * lim), connectionstyle="arc3,rad=0.35",
                          arrowstyle="-|>", mutation_scale=22, lw=2.0, color="black", zorder=7)
    ax.add_patch(arr)
    ax.text(0.62 * lim, 0.97 * lim, "rotation :\nvitesse angulaire = T\nsens direct quand\nx (les premiers) croît",
            fontsize=8.2, ha="left", va="top")

# ---------- panneau ON
ax0 = fig.add_subplot(gs[0, 0])
member_plane(ax0, [(0.5, C_ON, "ρ = 1/2 + iT₁")], "Plan des membres — ON\n(un membre au centre)")
ax1 = fig.add_subplot(gs[0, 1]); LIM = 2.0
value_axes(ax1, LIM)
uu = np.linspace(0, U, 20000)
z = Z(R_ON, uu)
ax1.plot(z.real, z.imag, color=C_ON, lw=2.0, zorder=3, label="Tour ON : cercle de rayon constant 1")
lab, rho, ks, uk, zc, _ = chk[0]
for i, (k, c) in enumerate(zip(ks, zc)):
    ax1.plot(c.real, 0, "o", color=C_ON, ms=7 if i < 6 else 3, mec="black", zorder=6)
    pass
ax1.annotate("contacts pairs\nc0, c2, c4, …\ntous au même\npoint (rayon\nconstant)", (1, 0), xytext=(1.3, 0.2),
             fontsize=8.3, color=C_ON, weight="bold", arrowprops=dict(arrowstyle="->", color=C_ON))
ax1.annotate("contacts impairs\nc1, c3, c5, …\ntous au même point", (-1, 0), xytext=(-1.95, 0.45),
             fontsize=8.3, color=C_ON, weight="bold", arrowprops=dict(arrowstyle="->", color=C_ON))
for p in PR:
    w = Z(R_ON, math.log(p)); ax1.plot(w.real, w.imag, "D", ms=4, color="black", zorder=7)
    if p <= 7: ax1.annotate(f"p={p}", (w.real, w.imag), xytext=(w.real * 1.17, w.imag * 1.17), fontsize=8, ha="center")
# symétries
for img, txt, col, mk in ((-P0, "opposition centrale\n= demi-tour suivant\n(ordre conservé)", "#16a085", "^"),
                          (np.conj(P0), "réflexion axe arithmétique\n(lecture à rebours)", "#d35400", "v"),
                          (-np.conj(P0), "réflexion axe critique\n(lecture à rebours)", "#8e44ad", "s")):
    ax1.plot([P0.real, img.real], [P0.imag, img.imag], ls=":", color=col, lw=1.4, zorder=4)
    ax1.plot(img.real, img.imag, mk, ms=11, color=col, mec="black", zorder=8)
    off = {"#16a085": (-1.45, -1.3), "#d35400": (0.55, -1.45), "#8e44ad": (-1.05, 1.22)}[col]
    ax1.annotate(txt, (img.real, img.imag), xytext=off, fontsize=8, color=col,
                 ha="center", arrowprops=dict(arrowstyle="-", color=col, lw=0.7))
ax1.plot(P0.real, P0.imag, "*", ms=17, color="gold", mec="black", zorder=9)
ax1.annotate("point P de la Tour", (P0.real, P0.imag), xytext=(P0.real + 0.25, P0.imag + 0.45), fontsize=8.5,
             arrowprops=dict(arrowstyle="-", lw=0.6))
ax1.text(-LIM * 0.98, LIM * 0.97, f"boucle (E162) : conj Γ(−u) = g·Γ(u)\n|g| = {abs(gON):.6f}, arg g = "
         f"{math.degrees(np.angle(gON)):.3f}°\n→ même Tour, rotation pure, sans dilatation", fontsize=8.5, va="top",
         bbox=dict(fc="white", ec=C_ON))
ax1.legend(loc="lower right", fontsize=8.5)
ax1.set_title(f"Plan des valeurs — Tour ON ramenée à √x\nT₁ = {T:.6f}, β = 1/2 ; premiers ≤ 53 en losanges\n"
              "seule l'opposition centrale conserve l'ordre arithmétique ;\nles deux réflexions renversent la lecture",
              fontsize=10)

# ---------- panneau OFF hypothétique
ax2 = fig.add_subplot(gs[0, 2])
member_plane(ax2, [(0.5 + D, C_P, "ρ₊ = 1/2+d+iT"), (0.5 - D, C_M, "ρ₋ = 1/2−d+iT")],
             "Plan des membres — OFF HYPOTHÉTIQUE\n(contrôle : paire miroir, aucun membre au centre)")
ax2.annotate("", (0.5 - D, T - 0.35), xytext=(0.5 + D, T - 0.35), arrowprops=dict(arrowstyle="<->", color="black"))
ax2.text(0.5, T - 0.55, "miroir (réflexion\npar la ligne critique)", ha="center", fontsize=8, va="top")
ax3 = fig.add_subplot(gs[0, 3])
value_axes(ax3, LIM)
ax3.plot(np.cos(np.linspace(0, 2 * np.pi, 400)), np.sin(np.linspace(0, 2 * np.pi, 400)), color=C_ON, lw=0.9, ls=":",
         label="cercle ON de référence (rayon 1)")
for (lab, rho, ks, uk, zc, rr), col in zip(chk[1:], (C_P, C_M)):
    z = Z(rho, uu)
    ax3.plot(z.real, z.imag, color=col, lw=1.3, zorder=3,
             label=f"Tour {lab} : spirale {'vers l’extérieur' if rho.real > .5 else 'vers l’intérieur'}, "
                   f"demi-tour × {rr:.5f}")
    for i, c in enumerate(zc):
        ax3.plot(c.real, 0, "o", color=col, ms=5 if i < 6 else 3, mec="black", zorder=6)
    ax3.plot(z[0].real, z[0].imag, "o", ms=8, mfc="white", mec=col, mew=2, zorder=7)
    ax3.plot(z[-1].real, z[-1].imag, "X", ms=10, color=col, mec="black", zorder=7)
# boucle E162 : image de la Tour+ = g·Tour−
u0 = 1.0
q = np.conj(np.exp(-u0 * (R_P - .5)) / R_P) * NORM
ax3.plot(q.real, q.imag, "P", ms=13, color="gold", mec="black", zorder=9)
ax3.annotate(f"boucle (E162), point de\nTour₊ à u = {u0} :\nconj Γ₊(−u) = g·Γ₋(u)\n|g| = {abs(gP):.5f}\n"
             "→ Tour du membre miroir,\nétalon changé", (q.real, q.imag),
             xytext=(-LIM * 0.98, LIM * 0.97), va="top", fontsize=8.3, bbox=dict(fc="white", ec=C_P),
             arrowprops=dict(arrowstyle="->", color="black"))
ax3.legend(loc="lower right", fontsize=8.3)
ax3.annotate("contacts pairs : rayons croissants (Tour₊)\net décroissants (Tour₋) à chaque demi-tour", (zc[0].real, 0),
             xytext=(0.75, -0.45), fontsize=8.3, bbox=dict(fc="white", ec="none", alpha=0.85), arrowprops=dict(arrowstyle="->"))
ax3.set_title(f"Plan des valeurs — CONFIGURATION OFF HYPOTHÉTIQUE / CONTRÔLE\nmême hauteur T₁, d = {D} (monde décalé W_0,1) ; "
              "deux Tours distinctes,\nmême rotation (T), dérives radiales opposées ; ○ début u = 0, ✕ fin u = 4 ;\n"
              "aucun zéro ne se déplace d'une Tour à l'autre", fontsize=10)

# ---------- rayon contre l'ordre arithmétique
ax4 = fig.add_subplot(gs[1, 0:2])
for rho, col, lab in ((R_ON, C_ON, "ON : rayon constant"), (R_P, C_P, "OFF₊ : e^{+du}·|ρ_ON|/|ρ₊|"),
                      (R_M, C_M, "OFF₋ : e^{−du}·|ρ_ON|/|ρ₋|")):
    ax4.plot(uu, np.abs(Z(rho, uu)), color=col, lw=2, label=lab)
A = np.abs(Z(R_P, uu) - Z(R_M, uu))
ax4.plot(uu, A, color="black", lw=1.0, ls="--", label="|Tour₊ − Tour₋| (canal antisymétrique, nul en ligne)")
for p in PR:
    ax4.axvline(math.log(p), color="gray", lw=0.5, alpha=0.6)
    ax4.text(math.log(p), 1.56, str(p), fontsize=7, ha="center", color="gray")
ax4.set_xlim(0, U); ax4.set_ylim(0, 1.62)
ax4.set_xlabel("u = log x  (ordre croissant de l'histoire première ; traits gris = premiers)")
ax4.set_ylabel("rayon normalisé")
ax4.legend(loc="upper left", fontsize=8.5); ax4.grid(alpha=0.25)
ax4.set_title("Rayon le long de l'axe arithmétique : hauteur = rotation, profondeur = dilatation", fontsize=10)

ax5 = fig.add_subplot(gs[1, 2:4]); ax5.axis("off")
txt = ("SYNTHÈSE (compilé : TowerFourSectors, MirrorLoop, MirrorAntisymmetry)\n\n"
       "ON  = rotation pure : rayon constant, demi-tour × 1, les trois symétries exactes,\n"
       "      boucle miroir = même Tour sans dilatation.\n"
       "OFF = même rotation liée à la hauteur, mais deux spirales miroir de dérives opposées :\n"
       f"      demi-tour × {chk[1][5]:.5f} (Tour₊) et × {chk[2][5]:.5f} (Tour₋) = e^(±dπ/T) ;\n"
       "      boucle miroir = passage à l'autre Tour, étalon changé.\n\n"
       "Question restante (non résolue) : pourquoi l'histoire première exacte autorise le cercle\n"
       "et interdirait le couple de spirales miroir ? Le côté arithmétique de ζ ne voit la paire\n"
       "que par sa somme (canal symétrique) ; cette absence ne force pas la fusion.\n\n"
       "Paramètres : T₁ = %.9f ; d = %.2f ; |ρ_ON| = %.6f ; |ρ₊| = %.6f ; |ρ₋| = %.6f ;\n"
       "g_ON = %.6f%+.6fi ; g₊ = %.6f%+.6fi (|g₊| = %.6f) ; u ∈ [0, %.0f] ; P à u = %.6f."
       % (T, D, NORM, abs(R_P), abs(R_M), gON.real, gON.imag, gP.real, gP.imag, abs(gP), U, up))
ax5.text(0.0, 0.98, txt, va="top", family="monospace", fontsize=10.2,
         bbox=dict(boxstyle="round", fc="white", ec="black"))
fig.suptitle("E163 — Tour ON (gauche) et configuration OFF hypothétique de contrôle (droite), même hauteur, "
             "même échelle ; deux plans distincts : membres (s) et valeurs (Tour)", fontsize=14, y=0.995)
OUTP = os.path.join(HERE, "e163_on_off_tower_geometry.png")
fig.savefig(OUTP, bbox_inches="tight")
print("saved", OUTP)
for lab, rho, ks, uk, zc, rr in chk:
    print(lab, "rho=", rho, "|rho|=", abs(rho), "contacts k=", ks[:6], "u_k=", np.round(uk[:6], 6), "demi-tour=", rr)
print("gON=", gON, "gP=", gP, "|gP|=", abs(gP), "P at u=", up)
