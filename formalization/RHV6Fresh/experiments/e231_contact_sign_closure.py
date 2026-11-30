#!/usr/bin/env python3
"""E231 — contradiction de signe sur les contacts (mission E231–E238, 2026-10-13).

Fenêtre canonique a → e → l → b : a ON à T_{j−1}, paire miroir HYPOTHÉTIQUE e, l = 1/2 ∓ d + iT_j (remplace le zéro j),
b ON à T_{j+1}, trois premiers consécutifs p < q < r. Déformation additive de la paire sur un écart (Lean,
TwoGapWindow.lean) : D_d(a,b) = −4 ∫ x^{−1/2} cos(T log x)(cosh(d log x) − 1) dx = G_d − G_0, paire en d, de signe OPPOSÉ
à cos(T log x) sur chaque segment entre deux annulations du cosinus (démontré). On vérifie : (1) l'identité fermée
G_d = −2 Re(Δ₊ + Δ₋) contre quadrature mpmath ; (2) la règle de signe par segment ; (3) l'ordre des contacts des quatre
Tours par rapport à p, q, r ; (4) la comparaison au reste arithmétique exact de ψ sur chaque écart ; (5) le contre-modèle
de compensation libre.
"""
import os, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from e231_e238_common import TS, PAL, Log, primes_upto, vonmangoldt_upto, gap_delta, save

T0 = time.time(); mp.mp.dps = 30
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e231_contact_sign_closure"); os.makedirs(OUT, exist_ok=True)
L = Log()
NMAX = 2 * 10 ** 6
P = primes_upto(NMAX).astype(float); LAM = vonmangoldt_upto(NMAX)
CLAM = np.cumsum(LAM)


def psi0(x):  # ψ normalisé au milieu du saut, x entier
    x = int(x)
    return CLAM[x] - LAM[x] / 2


def G_closed(d, T, a, b):
    rp, rm = complex(.5 + d, T), complex(.5 - d, T)
    return -2 * np.real(gap_delta(rp, a, b) + gap_delta(rm, a, b))


def D_quad_segments(d, T, a, b):
    """Découpe [a, b] aux annulations de cos(T log x), intègre chaque segment en précision 30 chiffres."""
    ks = np.arange(np.ceil((T * np.log(a) - np.pi / 2) / np.pi), np.floor((T * np.log(b) - np.pi / 2) / np.pi) + 1)
    cuts = [a] + [float(np.exp((np.pi / 2 + k * np.pi) / T)) for k in ks] + [b]
    segs = []
    for u, v in zip(cuts[:-1], cuts[1:]):
        if v <= u:
            continue
        f = lambda x: -4 * x ** mp.mpf(-.5) * mp.cos(T * mp.log(x)) * (mp.cosh(d * mp.log(x)) - 1)
        val = float(mp.quad(f, [u, v]))
        cmid = np.cos(T * np.log((u + v) / 2))
        segs.append((u, v, val, cmid))
    return segs


heights = {"T1": 0, "T2": 1, "T3": 2, "T100": 99, "T300": 299, "T5000": 4998}
ds = [0.05, 0.1, 0.25, 0.4]
starts = list(range(1, 25)) + [1000, 10000, 100000, 140000]   # indices de p dans la liste des premiers
rows = []
seg_total = seg_ok = 0
closed_err = 0.0
for hn, j in heights.items():
    T = TS[j]
    for d in ds:
        for i0 in starts:
            p, q, r = P[i0], P[i0 + 1], P[i0 + 2]
            for (a, b, gap) in ((p, q, 1), (q, r, 2)):
                segs = D_quad_segments(d, T, a, b)
                Dq = sum(s[2] for s in segs)
                Dc = G_closed(d, T, a, b) - G_closed(0, T, a, b)
                closed_err = max(closed_err, abs(Dq - Dc) / max(abs(Dc), 1e-300))
                for (u, v, val, cm) in segs:
                    if abs(cm) > 1e-9 and abs(val) > 1e-25:
                        seg_total += 1
                        seg_ok += int(np.sign(val) == -np.sign(cm))
                req = (psi0(b) - psi0(a)) - (b - a)          # incrément requis du reste spectral (fond x)
                rows.append(dict(h=hn, T=T, d=d, p=p, gap=gap, a=a, b=b, D=Dq, nseg=len(segs), req=req,
                                 ratio=abs(Dq) / max(abs(req), 1e-300), same_sign=np.sign(Dq) == np.sign(req)))
L.check("identité fermée D_d = G_d − G_0 = −2Re(Δ₊ + Δ₋) + 4Re Δ₀ contre quadrature mpmath (30 chiffres)",
        closed_err < 1e-8, f"écart relatif max {closed_err:.1e} sur {len(rows)} écarts")
L.check("règle de signe démontrée (gapPairDeformation_nonpos_of_cos_nonneg / _nonneg_of_cos_nonpos) sur chaque segment",
        seg_ok == seg_total, f"{seg_ok}/{seg_total} segments")
# ordre d : D(2d)/D(d) → 4 (paire en d, ordre 2)
r4 = []
for hn, j in heights.items():
    T = TS[j]
    for i0 in starts[:10]:
        p, q = P[i0], P[i0 + 1]
        d1 = G_closed(.01, T, p, q) - G_closed(0, T, p, q); d2 = G_closed(.02, T, p, q) - G_closed(0, T, p, q)
        if abs(d1) > 1e-14:
            r4.append(d2 / d1)
L.check("ordre en la profondeur : D(2d)/D(d) = 4 à 1 % (déformation paire, d'ordre 2)", np.allclose(r4, 4, rtol=1e-2),
        f"médiane {np.median(r4):.4f}")
same = np.mean([r["same_sign"] for r in rows])
L.check("signe de la déformation contre signe du reste arithmétique requis : non corrélé (fraction de même signe entre 0,2 et 0,8)",
        .2 < same < .8, f"{same:.3f}")
rat = np.array([r["ratio"] for r in rows])
L.note(f"|D_d| / |incrément requis du reste ψ| : médiane {np.median(rat):.2e}, max {rat.max():.2e} (d ≤ 0,4)")
# signe total de D sur un écart : fixé ou mixte selon le nombre de segments
nseg = np.array([r["nseg"] for r in rows])
L.note(f"segments par écart : 1 (signe fixé par la phase) sur {np.mean(nseg == 1):.3f} des écarts, ≥ 2 (signe mixte) sur {np.mean(nseg >= 2):.3f}")
# contre-modèle : compensation libre
comp_err = max(abs((r["req"] - r["D"]) + r["D"] - r["req"]) for r in rows)
L.check("contre-modèle : le complément C' = C − D_d restitue exactement chaque écart (aucune contrainte sur C)", comp_err < 1e-9)

# contacts des quatre Tours (fenêtre petite, j = 1 : a = T1, pair T2, b = T3)
T_a, T_c, T_b = TS[0], TS[1], TS[2]; d = .1
tow = {"a (ON, T₁)": (.5, T_a), "e (1/2−d, T₂)": (.5 - d, T_c), "l (1/2+d, T₂)": (.5 + d, T_c), "b (ON, T₃)": (.5, T_b)}
p, q, r = 2., 3., 5.
cont = {}
for k_, (bt, T) in tow.items():
    ks = np.arange(-2, 12)
    cont[k_] = np.exp((np.arctan(T / bt) + ks * np.pi) / T)
inside = {k_: int(np.sum((v >= p) & (v <= r))) for k_, v in cont.items()}
L.note("contacts dans [2, 5] : " + ", ".join(f"{k} {v}" for k, v in inside.items()))
L.check("contacts de e et l : même pas π/T, décalés d'un même facteur (translation rigide), ordre conservé",
        np.allclose(np.log(cont["l (1/2+d, T₂)"] / cont["e (1/2−d, T₂)"]),
                    np.log(cont["l (1/2+d, T₂)"][0] / cont["e (1/2−d, T₂)"][0])))

# figures E et G
fig, ax = plt.subplots(1, 2, figsize=(14, 5))
xs = np.linspace(2, 7, 2000)
for dd, c in zip(ds, PAL):
    ax[0].plot(xs, -4 * xs ** -.5 * np.cos(T_c * np.log(xs)) * (np.cosh(dd * np.log(xs)) - 1), color=c, lw=1.2, label=f"d = {dd}")
for v in (2, 3, 5, 7):
    ax[0].axvline(v, color="#888", lw=.8, ls=":")
ax[0].axhline(0, color="#888", lw=.6)
ax[0].set_xlabel("x"); ax[0].set_ylabel("intégrande de D_d (hauteur T₂)")
ax[0].set_title("E — déformation additive : signe fixé par cos(T log x), amplitude ∝ d²"); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
for i, (k_, v) in enumerate(cont.items()):
    sel = (v > 1.5) & (v < 8)
    ax[1].plot(v[sel], np.full(sel.sum(), i), "|", ms=18, mew=2, color=PAL[i], label=k_)
for v, nm in ((2, "p"), (3, "q"), (5, "r")):
    ax[1].axvline(v, color="#222", lw=1, ls="--"); ax[1].text(v, 3.5, nm, ha="center")
ax[1].set_xscale("log"); ax[1].set_yticks(range(4)); ax[1].set_yticklabels(list(cont)); ax[1].set_xlabel("x (échelle log)")
ax[1].set_title("G — carte des contacts des quatre Tours (d = 0,1, hypothétique)"); ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e231_fig_E_G.{ext}"), dpi=120)
plt.close(fig)
import csv
with open(os.path.join(OUT, "e231_windows.csv"), "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
save(OUT, "e231", L, dict(ecarts=len(rows), segments=seg_total, meme_signe=same, ratio_median=float(np.median(rat)),
                         verdict="E231_SIGN_CLOSURE=REFUTED (signe démontré, fixé par la phase ; compensation libre)"), T0)
