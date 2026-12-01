#!/usr/bin/env python3
"""
E088d — E088c corrigée (auteur, 2026-10-03) : mêmes données, mêmes formules ; ajouts et corrections de représentation :
  * axes nommés : axe arithmétique (axe réel du plan des valeurs, porte les contacts), axe critique (axe imaginaire),
    origine = centre des Tours (≠ centre du membre 1/2 + iT, ≠ Re s = 0) ; secteurs ;
  * sens de parcours (flèches le long de chaque Tour, q croissant) et sens de rotation (direct, vitesse angulaire T) ;
  * encart « plan des membres » : Re s = 0, ligne critique, ρ₁, ρ₂ ;
  * encart « ramené à √q » : la spirale brute des Tours ON devient un cercle (rayon constant 1/|ρ|) — la spirale du plan
    brut est le facteur q^{1/2}, pas une profondeur ;
  * étiquettes de contacts décalées (elles se chevauchaient : C⁺ = C_5 de la Tour 1 masquait C_3) ; segments
    origine → contact retirés (superposés à l'axe, invisibles) ;
  * assertions : contacts réels de signe (−1)^k, cellule du pivot contenant p_min, rayon √q-normalisé constant.

E088c — deux Tours consécutives en ligne (auteur, 2026-10-02) : premier et deuxième zéros publiés
(Odlyzko), β = 1/2, même représentation qu'E088 (terme q ↦ q^ρ/ρ de la formule explicite dans le plan
complexe, contacts = points où le terme est réel).

Formules (compilées) :
  phase      φ(β,T) = arctan(T/β)                       (`linePhase`, β = 1/2 : arctan 2T)
  contacts   C_k = exp((φ + kπ)/T)                      (`lineContact`, `contactMinusAt z k = C_k`,
                                                         `contactPlusAt z k = C_{k+1}`)
  pas        log C_{k+1} − log C_k = π/T                (`contactAt_consecutive_logWidth`)
  position   Π(q) = (T·log q − φ)/π                     (`towerPosition`)
  pivot      k = ⌈Π(q)⌉ − 1, unique k avec C_k < q ≤ C_{k+1} (`pivotCoordinate`)
  rayon      |q^ρ/ρ| = q^β/|ρ|, |ρ| = √(β² + T²)
  au contact C_k, q^ρ/ρ = (−1)^k · C_k^β/|ρ| (réel).
  facteur radial r = 1 en ligne (D = 0) : la Tour est la Tour de ligne à sa hauteur.

Étiquettes de rang (`occurrence_is_rank_label`) : Occ(z_1) = 2, p_min(z_1) = 3 = Occ(z_2) = M,
p_min(z_2) = 5. La Tour est une grille infinie (`every_prime_in_every_tower`) : tout premier a sa
cellule dans chaque Tour ; seule une fenêtre finie est tracée.

Illustration, aucune expérience de comptage ; ne prouve ni ne réfute rien.
"""
import math, os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
T1, T2 = pub[0], pub[1]
BETA = 0.5
Q_MIN, Q_MAX = 1.8, 8.6
PRIMES = [p for p in range(2, 9) if all(p % d for d in range(2, int(p ** 0.5) + 1))]

def phi(b, T): return math.atan(T / b)
def C(b, T, k): return math.exp((phi(b, T) + k * math.pi) / T)
def Pi(b, T, q): return (T * math.log(q) - phi(b, T)) / math.pi
def pivot(b, T, q): return math.ceil(Pi(b, T, q)) - 1
def term(b, T, q):
    rho = complex(b, T)
    return q ** rho / rho

TOWERS = [
    dict(name="Tour 1 (z₁)", T=T1, occ=2, pmin=3, col="#1f5fa8", ls=(0, (1, 2.2)), lsname="pointillés fins"),
    dict(name="Tour 2 (z₂)", T=T2, occ=3, pmin=5, col="#c4561b", ls=(0, (6, 3)), lsname="tirets longs"),
]
for t in TOWERS:
    T = t["T"]
    t["rho_abs"] = math.hypot(BETA, T)
    t["phi"] = phi(BETA, T)
    t["ks"] = [k for k in range(-5, 60) if Q_MIN <= C(BETA, T, k) <= Q_MAX]
    t["k"] = pivot(BETA, T, t["pmin"])
    t["Cm"], t["Cp"] = C(BETA, T, t["k"]), C(BETA, T, t["k"] + 1)

for t in TOWERS:
    T = t["T"]
    for k in t["ks"]:
        w = term(BETA, T, C(BETA, T, k))
        assert abs(w.imag) < 1e-12 * abs(w) and (w.real > 0) == (k % 2 == 0), (t["name"], k)
    assert t["Cm"] < t["pmin"] <= t["Cp"]
    qs = np.geomspace(Q_MIN, Q_MAX, 500)
    rr = np.array([abs(term(BETA, T, q)) / q ** 0.5 for q in qs])
    assert np.allclose(rr, 1 / t["rho_abs"], rtol=1e-12)
fig = plt.figure(figsize=(21, 26), dpi=110)
gs = fig.add_gridspec(4, 3, height_ratios=[8.0, 2.6, 1.7, 1.5], width_ratios=[1, 2.4, 1], hspace=0.16, wspace=0.05)

# --------------------------------------------------------------- plan complexe : les deux Tours superposées
ax = fig.add_subplot(gs[0, 1])
YL = 0.27
for ti, t in enumerate(TOWERS):
    T = t["T"]
    qs = np.geomspace(Q_MIN, Q_MAX, 8000)
    pts = np.array([term(BETA, T, q) for q in qs])
    ax.plot(pts.real, pts.imag, color=t["col"], lw=1.3, zorder=2, label=f"{t['name']} : q ↦ q^ρ/ρ, T = {T:.6f}")
    sgn = 1 if ti == 0 else -1
    for i, k in enumerate(t["ks"]):
        ck = C(BETA, T, k)
        x = ((-1) ** k) * ck ** BETA / t["rho_abs"]
        special = k in (t["k"], t["k"] + 1)
        # rayon du contact : de l'origine au point de contact, puis repère vertical (haut : Tour 1, bas : Tour 2)
        ax.plot([x, x], [0, sgn * YL * 1.0], color=t["col"], ls=t["ls"], lw=2.0 if special else 1.1, zorder=3)
        ax.plot(x, 0, "o", color=t["col"], ms=7 if special else 4.5, mec="white", mew=0.6, zorder=6)
        lab = f"C_{k} = {ck:.4f}"
        if k == t["k"]: lab = f"C⁻ = C_{k} = {ck:.4f}"
        if k == t["k"] + 1: lab = f"C⁺ = C_{k} = {ck:.4f}"
        lab += f"   R = {ck**BETA/t['rho_abs']:.4f}"
        ax.text(x, sgn * YL * 1.02, lab, rotation=90, ha="center", va="bottom" if sgn > 0 else "top",
                fontsize=7.6, color=t["col"], weight="bold" if special else "normal",
                bbox=dict(fc="white", ec="none", alpha=0.75, pad=0.5))
    for p in PRIMES:
        w = term(BETA, T, p)
        kp = pivot(BETA, T, p)
        mk, ms, c = ("o", 8, t["col"])
        tag = f"{p} : C_{kp} < {p} ≤ C_{kp+1}"
        if p == t["pmin"]:
            mk, ms = "*", 17; tag = "p_min = " + tag
        elif p == t["occ"]:
            mk, ms = "D", 8; tag = "Occ = " + tag
        ax.plot([0, w.real], [0, w.imag], color=t["col"], lw=0.5, alpha=0.45, zorder=2)
        ax.plot(w.real, w.imag, mk, color=c, ms=ms, mec="black", mew=0.7, zorder=7)
        ang = math.atan2(w.imag, w.real)
        rr = 0.215 + 0.04 * ti
        ax.annotate(f"T{ti+1} · {tag}", (w.real, w.imag), xytext=(rr * math.cos(ang), rr * math.sin(ang)),
                    textcoords="data", ha="left" if math.cos(ang) >= 0 else "right", va="center",
                    fontsize=8.6, color=c, weight="bold",
                    arrowprops=dict(arrowstyle="-", color=c, lw=0.8, ls=t["ls"]),
                    bbox=dict(fc="white", ec=c, alpha=0.9, pad=0.25, lw=0.6), zorder=8)
# ---- axes nommés, secteurs, sens de parcours et de rotation (E088d)
ax.axhline(0, color="black", lw=1.8, zorder=1); ax.axvline(0, color="black", lw=1.4, ls="--", zorder=1)
ax.text(0.297, -0.006, "axe arithmétique →\n(axe réel des valeurs ;\nporte les contacts)", ha="right", va="top", fontsize=9,
        weight="bold", bbox=dict(fc="white", ec="none", alpha=0.85))
ax.text(0.004, YL * 2.02, "axe critique\n(axe imaginaire\ndes valeurs)", ha="left", va="top", fontsize=9, weight="bold",
        bbox=dict(fc="white", ec="none", alpha=0.85))
for i, (x, y) in enumerate(((1, 1), (-1, 1), (-1, -1), (1, -1))):
    ax.text(0.035 * x, 0.035 * y, f"S{i+1}", ha="center", va="center", fontsize=8, color="gray")
ax.plot(0, 0, "+", ms=16, mew=2.2, color="black", zorder=9)
ax.annotate("origine = centre des deux Tours\n(≠ centre du membre 1/2 + iT,\n ≠ axe Re s = 0)", (0, 0),
            xytext=(0.15, -0.36), fontsize=8.5, arrowprops=dict(arrowstyle="->", lw=0.8),
            bbox=dict(fc="white", ec="gray", alpha=0.9))
for ti, t in enumerate(TOWERS):
    for q in (2.4, 4.4, 7.4) if ti == 0 else (2.1, 3.3, 6.0):
        w = term(BETA, t["T"], q); dw = term(BETA, t["T"], q * 1.012) - w
        ax.annotate("", (w.real + dw.real, w.imag + dw.imag), xytext=(w.real, w.imag),
                    arrowprops=dict(arrowstyle="-|>", color=t["col"], lw=1.6, mutation_scale=18), zorder=9)
axs = fig.add_subplot(gs[1, 1]); axs.axis("off")
axs.text(0.5, 0.5, "flèches le long des Tours : q croissant\n(ordre de l'histoire première) ;\n"
        "rotation en sens direct, vitesse angulaire T\nen u = log q ; le rayon brut croît comme √q\n"
        "(facteur commun, pas une profondeur)", ha="center", va="center", fontsize=10, transform=axs.transAxes,
        bbox=dict(fc="white", ec="black", alpha=0.9))
# ---- encart : plan des membres
axm = fig.add_subplot(gs[1, 0])
axm.set_xlim(-0.2, 1.2); axm.set_ylim(10, 25)
axm.axvline(0, color="black", lw=1.4); axm.axvline(0.5, color="#1f5fa8", lw=1.2, ls="--")
axm.axvline(1, color="gray", lw=0.8, ls=":")
for t in TOWERS:
    axm.plot(0.5, t["T"], "o", color=t["col"], mec="black", ms=7)
    axm.axhline(t["T"], color=t["col"], lw=0.6, ls="-.")
    axm.text(0.56, t["T"] + 0.4, f"ρ = 1/2 + i·{t['T']:.3f}", fontsize=7, color=t["col"])
axm.text(0.02, 24.3, "Re s = 0", fontsize=8, va="top"); axm.text(0.52, 11.0, "ligne critique Re s = 1/2", fontsize=8, color="#1f5fa8"); axm.text(0.98, 24.3, "Re s = 1", fontsize=8, va="top", ha="right", color="gray")
axm.set_title("plan des membres (s)", fontsize=9); axm.tick_params(labelsize=7)
axm.set_xlabel("Re s", fontsize=7, labelpad=0); axm.set_ylabel("Im s", fontsize=7, labelpad=0)
# ---- encart : Tours ramenées à √q (cercles)
axr = fig.add_subplot(gs[1, 2])
for t in TOWERS:
    qs = np.geomspace(Q_MIN, Q_MAX, 4000)
    z = np.array([term(BETA, t["T"], q) for q in qs]) / np.sqrt(qs) * t["rho_abs"]
    axr.plot(z.real, z.imag, color=t["col"], lw=1.4 if t is TOWERS[0] else 0.9, ls="-" if t is TOWERS[0] else "--")
axr.axhline(0, color="black", lw=1.0); axr.axvline(0, color="black", lw=0.8, ls="--")
axr.set_xlim(-1.3, 1.3); axr.set_ylim(-1.3, 1.3); axr.set_aspect("equal"); axr.tick_params(labelsize=6)
axr.set_title("valeurs ramenées à √q, × |ρ| : rayon constant 1\n(les deux Tours ON = cercles superposés ;\naxe arithmétique horizontal, axe critique vertical)", fontsize=9)
ax.set_xlim(-0.30, 0.30); ax.set_ylim(-YL * 2.05, YL * 2.05)
ax.set_aspect("equal")
ax.grid(alpha=0.18)
ax.set_xlabel("Re(q^ρ/ρ)   —   axe arithmétique"); ax.set_ylabel("Im(q^ρ/ρ)   —   axe critique")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.07), ncol=2, fontsize=9, framealpha=0.9)
ax.set_title("Plan complexe : Tour 1 (bleu, contacts en pointillés, repères vers le haut) et Tour 2 "
             "(orange, contacts en tirets, repères vers le bas)\nles contacts sont sur l'axe réel : "
             "q^ρ/ρ = (−1)^k · C_k^β/|ρ| ; R = rayon du contact", fontsize=10.5)

for col, t in ((0, TOWERS[0]), (2, TOWERS[1])):
    axb = fig.add_subplot(gs[0, col]); axb.axis("off")
    T = t["T"]; pm = t["pmin"]
    box = (f"{t['name']}\n"
           f"contacts : {t['lsname']}\n\n"
           f"β = 1/2\nT = {T:.9f}\n"
           f"ρ = 1/2 + i·{T:.6f}\n"
           f"|ρ| = √(β² + T²)\n    = {t['rho_abs']:.6f}\n\n"
           f"phase\nφ = arctan(T/β)\n  = arctan({T/BETA:.6f})\n  = {t['phi']:.6f} rad\n  = {math.degrees(t['phi']):.4f}°\n\n"
           f"pas\nπ/T = {math.pi/T:.6f}\ne^(π/T) = {math.exp(math.pi/T):.6f}\n\n"
           f"contacts\nC_k = exp((φ + kπ)/T)\n    = exp(({t['phi']:.5f} + kπ)\n          / {T:.5f})\n\n"
           f"facteur radial\nr = e^(−D/T) = 1\n(D = 0, en ligne)\n\n"
           f"position\nΠ(q) = (T·ln q − φ)/π\n"
           + "".join(f"Π({p}) = {Pi(BETA, T, p):.5f}\n" for p in PRIMES) +
           f"\npivot\nk = ⌈Π({pm})⌉ − 1 = {t['k']}\n"
           f"C⁻ = C_{t['k']} = {t['Cm']:.6f}\n"
           f"C⁺ = C_{t['k']+1} = {t['Cp']:.6f}\n"
           f"C⁻ < p_min = {pm} ≤ C⁺\n\n"
           f"rayon\n|q^ρ/ρ| = q^β/|ρ|\n"
           f"R(C⁻) = {t['Cm']**BETA/t['rho_abs']:.6f}\n"
           f"R({pm})  = {pm**BETA/t['rho_abs']:.6f}\n"
           f"R(C⁺) = {t['Cp']**BETA/t['rho_abs']:.6f}\n\n"
           f"Occ = {t['occ']}, p_min = {pm}")
    axb.text(0.5, 0.5, box, transform=axb.transAxes, fontsize=9.2, va="center", ha="center",
             family="monospace", bbox=dict(boxstyle="round", fc="white", ec=t["col"], lw=1.8))

# --------------------------------------------------------------- axe des q : les deux grilles et les premiers
axq = fig.add_subplot(gs[2, :])
axq.set_xscale("log")
axq.set_xlim(Q_MIN * 0.98, Q_MAX * 1.02)
axq.set_ylim(-1.6, 1.6)
axq.set_yticks([0.8, -0.8]); axq.set_yticklabels(["Tour 1", "Tour 2"])
axq.axhline(0, color="black", lw=0.8)
for t, y, sgn in ((TOWERS[0], 0.8, 1), (TOWERS[1], -0.8, -1)):
    for k in t["ks"]:
        ck = C(BETA, t["T"], k)
        special = k in (t["k"], t["k"] + 1)
        axq.plot([ck, ck], [0, y * 1.6], color=t["col"], ls=t["ls"], lw=1.8 if special else 1.0)
        axq.text(ck, y * 1.75, f"{k}", ha="center", va="center", fontsize=7, color=t["col"])
    axq.axvspan(t["Cm"], t["Cp"], ymin=0.5 if sgn > 0 else 0, ymax=1 if sgn > 0 else 0.5,
                color=t["col"], alpha=0.12)
for p in PRIMES:
    k1, k2 = pivot(BETA, T1, p), pivot(BETA, T2, p)
    axq.plot(p, 0, "|", color="black", ms=22, mew=2)
    axq.text(p, 0.18, f"{p}", ha="center", fontsize=11, weight="bold")
    axq.text(p, -0.32, f"k₁={k1}, k₂={k2}", ha="center", fontsize=7.5)
axq.set_xticks([2, 3, 4, 5, 6, 7, 8]); axq.set_xticklabels(["2", "3", "4", "5", "6", "7", "8"])
axq.set_xlabel("q (échelle logarithmique) — chaque premier tombe dans une cellule ]C_k, C_{k+1}] de chaque Tour ; "
               "zones colorées = cellule du p_min (C⁻, C⁺)")
axq.set_title("Axe réel des q : grille de la Tour 1 (au-dessus, pointillés) et de la Tour 2 (au-dessous, tirets), "
              "numéros k des contacts", fontsize=10)

# --------------------------------------------------------------- table des valeurs
axt = fig.add_subplot(gs[3, :]); axt.axis("off")
rows = []
for t in TOWERS:
    for k in t["ks"]:
        ck = C(BETA, t["T"], k)
        inside = [p for p in PRIMES if C(BETA, t["T"], k) < p <= C(BETA, t["T"], k + 1)]
        rows.append((t["name"].split(" (")[0], k, ck, ((-1) ** k) * ck ** BETA / t["rho_abs"], inside))
half = sum(1 for r in rows if r[0] == "Tour 1")
def fmt(r):
    tag = ",".join(map(str, r[4])) if r[4] else "—"
    return f"{r[0]:7s} k={r[1]:2d}  C_k={r[2]:8.5f}  q^ρ/ρ={r[3]:+.5f}  premiers de ]C_k,C_k+1] : {tag}"
lines_l = [fmt(r) for r in rows[:half]]
lines_r = [fmt(r) for r in rows[half:]]
axt.text(0.0, 1.0, "\n".join(lines_l), family="monospace", fontsize=8.2, va="top")
axt.text(0.51, 1.0, "\n".join(lines_r), family="monospace", fontsize=8.2, va="top")
p1, p2 = TOWERS
footer = (f"Passage z₁ → z₂ : premier partagé M = p_min(z₁) = Occ(z₂) = 3 ;  Π₁(3) = {Pi(BETA,T1,3):.4f}, "
          f"Π₂(3) = {Pi(BETA,T2,3):.4f} ;  pas π/T₁ = {math.pi/T1:.5f} → π/T₂ = {math.pi/T2:.5f} "
          f"(contraction {T1/T2:.5f}, translation 0 : passage vertical pur, les deux Tours en ligne).")
axt.text(0.0, 0.0, footer, fontsize=10, va="top", weight="bold")

fig.suptitle("E088d (E088c corrigée : axes, sens, plans) — deux Tours consécutives en ligne : premiers zéros publiés T₁ = %.9f et T₂ = %.9f, β = 1/2\n"
             "terme q^ρ/ρ de la formule explicite ; contacts C_k (terme réel, signe (−1)^k) ; "
             "la Tour est une grille infinie, fenêtre q ∈ [%.1f, %.1f]" % (T1, T2, Q_MIN, Q_MAX), fontsize=13)
out = os.path.join(HERE, "e088d_two_consecutive_on_towers_axes.png")
fig.savefig(out, bbox_inches="tight")
print("saved", out)
for t in TOWERS:
    print(t["name"], "phi=", t["phi"], "k=", t["k"], "C-=", t["Cm"], "C+=", t["Cp"], "ks=", t["ks"])
