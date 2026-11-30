#!/usr/bin/env python3
"""E229 — réponse harmonique d'un mode sur les écarts premiers (mission E224–E230, 2026-10-13).

Signature exacte d'un zéro sur un écart : Δ_{ρ,n} = (p_{n+1}^ρ − p_n^ρ)/ρ = ∫_{p_n}^{p_{n+1}} t^{ρ−1} dt (Lean :
gapVariation_eq_integral). Canal de comptage (E204/E220, conventions identiques) : b_ρ(x) = −2 Re Ei(ρ log x), incrément
Δb_{ρ,n} = −2 Re ∫ t^{ρ−1}/log t dt sur l'écart. Modes étudiés à la hauteur T_1 : ON (d = 0), OFF amplifié (d = +0,1), OFF
amorti (d = −0,1) — HYPOTHÉTIQUES, jamais des zéros de zeta — et la paire miroir complète.
« Énergie de réponse » normalisée par l'échelle ON : A_n = |Δ_{ρ,n}|·√p_n/g_n ≈ p_n^d (Δ ≈ g p^{ρ−1}, sans facteur 1/ρ) ; pente de log A contre log p = d.
Collectif : l'incrément du canal de comptage n'est porté par aucun zéro isolé (E220 : corrélation ≤ 0,03, complément médian
0,74 de l'incrément) ; ici on vérifie seulement que la réponse d'un mode est un DÉTECTEUR de d (signal aval exact), et que la
paire miroir répond en 2cosh(d log p) : aucune propriété amont démontrée ne lui est opposée.
"""
import os, json, math, time
import numpy as np
from scipy.special import exp1
from scipy.integrate import quad
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e229_prime_gap_harmonic_response"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
LOG = []


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


def ei(z):
    return -exp1(-z) + 1j * np.pi * np.sign(np.imag(z))


N = 10 ** 6
s = np.ones(N + 1, dtype=bool); s[:2] = False
for i in range(2, int(N ** .5) + 1):
    if s[i]:
        s[i * i::i] = False
P = np.nonzero(s)[0].astype(float)
a, b = P[:-1], P[1:]; g = b - a
T1 = TS[0]
modes = {"ON d = 0": complex(.5, T1), "amplifié d = +0,1": complex(.6, T1), "amorti d = −0,1": complex(.4, T1)}
D = {k: (b ** r - a ** r) / r for k, r in modes.items()}
D["paire miroir"] = D["amplifié d = +0,1"] + D["amorti d = −0,1"]

# identité intégrale sur 20 écarts
errs = []
for j in np.linspace(0, len(a) - 1, 20).astype(int):
    r = modes["amplifié d = +0,1"]
    re_ = quad(lambda t: (t ** (r - 1)).real, a[j], b[j], epsabs=0, epsrel=1e-12)[0]
    im_ = quad(lambda t: (t ** (r - 1)).imag, a[j], b[j], epsabs=0, epsrel=1e-12)[0]
    errs.append(abs(complex(re_, im_) - D["amplifié d = +0,1"][j]) / abs(D["amplifié d = +0,1"][j]))
check("Δ_{ρ,n} = ∫ t^{ρ−1} sur 20 écarts (quadrature)", max(errs) < 1e-8, f"{max(errs):.1e}")

lp = np.log(a)
slopes = {}
for k in modes:
    A = np.abs(D[k]) * np.sqrt(a) / g
    sel = a > 1000
    slopes[k] = np.polyfit(lp[sel], np.log(A[sel]), 1)[0]
LOG.append("- pente de log(|Δ|√p/g) contre log p (p > 1000) : " + ", ".join(f"{k} {v:+.4f}" for k, v in slopes.items()))
check("réponse par écart = détecteur exact de d (pentes 0, +0,1, −0,1 à 0,005 près)",
      abs(slopes["ON d = 0"]) < 5e-3 and abs(slopes["amplifié d = +0,1"] - 0.1) < 5e-3 and abs(slopes["amorti d = −0,1"] + 0.1) < 5e-3)
Apair = np.abs(D["paire miroir"]) * np.sqrt(a) / g
pred = 2 * np.cosh(0.1 * lp)
sel = a > 10 ** 4
check("paire miroir : réponse normalisée ≈ 2cosh(d log p) (écart relatif médian < 2 %, p > 10⁴)",
      np.median(np.abs(Apair[sel] / pred[sel] - 1)) < 0.02, f"{np.median(np.abs(Apair[sel] / pred[sel] - 1)):.4f}")

# canal de comptage sur un sous-ensemble
idx = np.unique(np.concatenate([np.arange(0, 400), np.linspace(400, len(a) - 1, 600).astype(int)]))
cnt = {}
for k, r in modes.items():
    bb = -2 * np.real(ei(r * np.log(b[idx]))); ba = -2 * np.real(ei(r * np.log(a[idx])))
    cnt[k] = bb - ba
viol = 0
for k, r in modes.items():
    env = 2 * np.maximum(a[idx] ** (r.real - 1), b[idx] ** (r.real - 1)) * g[idx] / np.log(a[idx])
    viol += int(np.sum(np.abs(cnt[k]) > env * (1 + 1e-9)))
check("canal de comptage : |Δb_{ρ,n}| ≤ 2 max(p_n^{β−1}, p_{n+1}^{β−1}) g_n / log p_n (enveloppe de PrimeGapLedger) sur 1000 écarts",
      viol == 0, f"{viol} dépassement(s)")
rc = np.abs(cnt["amplifié d = +0,1"]) / np.maximum(np.abs(cnt["ON d = 0"]), 1e-300)
check("canal de comptage : rapport OFF/ON des enveloppes croît comme p^d (observation sur l'enveloppe, pas sur chaque écart)",
      np.median(rc[a[idx] > 1e5]) > np.median(rc[(a[idx] > 100) & (a[idx] < 1000)]))

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
for (k, c) in zip(modes, PAL):
    A = np.abs(D[k]) * np.sqrt(a) / g
    ax[0].loglog(a[::200], A[::200], ".", color=c, ms=3, label=f"{k} : pente {slopes[k]:+.3f}")
ax[0].loglog(a[::200], Apair[::200] / 2, ".", color=PAL[3], ms=3, label="paire miroir / 2 ≈ cosh(d log p)")
ax[0].set_xlabel("p_n"); ax[0].set_ylabel("|Δ_{ρ,n}|·√p_n / g_n  (≈ p^d)")
ax[0].set_title("Réponse d'un mode sur chaque écart : enveloppe p^d"); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
sub = idx[:400]
ax[1].plot(a[sub], cnt["ON d = 0"][:400], color=PAL[0], lw=1, label="Δb ON (T₁)")
ax[1].plot(a[sub], cnt["amplifié d = +0,1"][:400], color=PAL[1], lw=1, label="Δb amplifié (hypothétique)")
ax[1].set_xscale("log"); ax[1].set_xlabel("p_n"); ax[1].set_ylabel("incrément du canal de comptage")
ax[1].set_title("Canal de comptage par écart (400 premiers écarts)"); ax[1].legend(fontsize=8); ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e229_fig_gaps.{ext}"), dpi=120)
plt.close(fig)
metrics = dict(duree_s=round(time.time() - T0, 1), pass_=sum(": PASS" in l for l in LOG), fail=sum(": FAIL" in l for l in LOG),
               pentes=slopes, ecarts=int(len(a)))
json.dump(metrics, open(os.path.join(OUT, "e229_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e229_output.md"), "w").write("# E229 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(metrics["pass_"], metrics["fail"], metrics["duree_s"])
