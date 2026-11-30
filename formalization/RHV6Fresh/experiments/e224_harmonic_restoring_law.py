#!/usr/bin/env python3
"""E224 — loi harmonique des Tours et recherche d'une loi de restauration (mission E224–E230, 2026-10-13).

Coordonnée t = log x (abscisse logarithmique, PAS un temps physique). Mode d'un zéro rho = beta + iT, d = beta − 1/2 :
v(t) = e^{(rho − 1/2)t} = e^{dt} e^{iTt} ; mode réel y = e^{dt} cos(Tt − phi).
Lean (Terminal/HarmonicRestoringLaw.lean, FERMÉ) : y'' − 2d y' + (T² + d²) y = 0 ; E = ½((y' − dy)² + T²y²) = (T²/2)e^{2dt} ;
E' = 2dE ; E' = 0 ⟺ d = 0 ⟺ radialFactor = 1 (caractérisation).
Mesures :
  M1 identités sur 300 vrais zéros × 5 phases × profils hypothétiques d = ±0,1 (différences finies) ;
  M2 énergie du signal ARITHMÉTIQUE exact s(t) = (psi(e^t) − e^t)/e^{t/2} à la fréquence T_n (fenêtres glissantes de Hann) :
     pente de log E = 2d mesurée (zeta) ;
  M3 même mesure dans le monde témoin W_delta (poids Lambda(n)(n^delta + n^{−delta}), même support premier) : pente 2·delta.
Conclusion attendue : l'énergie DÉTECTE d (M2, M3) ; rien ne l'impose stationnaire hors de l'identité elle-même.
"""
import os, json, math, time
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e224_harmonic_restoring_law"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
LOG = []


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


# M1 identités
def y(d, T, phi, t):
    return np.exp(d * t) * np.cos(T * t - phi)


worst_ode, worst_E = 0.0, 0.0
h = 1e-4
for T in TS[:300]:
    for d in (0.0, 0.1, -0.1):
        for phi in np.linspace(0, 3, 5):
            t = np.linspace(0.5, 3.0, 7)
            y0, yp, ym = y(d, T, phi, t), y(d, T, phi, t + h), y(d, T, phi, t - h)
            y1 = (yp - ym) / (2 * h); y2 = (yp - 2 * y0 + ym) / h ** 2
            res = (y2 - 2 * d * y1 + (T ** 2 + d ** 2) * y0) / (T ** 2 * np.exp(d * t))
            worst_ode = max(worst_ode, np.max(np.abs(res)))
            # énergie avec la dérivée exacte
            y1e = d * y0 - T * np.exp(d * t) * np.sin(T * t - phi)
            E = 0.5 * ((y1e - d * y0) ** 2 + T ** 2 * y0 ** 2)
            worst_E = max(worst_E, np.max(np.abs(E / (T ** 2 / 2 * np.exp(2 * d * t)) - 1)))
check("M1 : équation y'' − 2dy' + (T²+d²)y = 0 (différences finies, relative)", worst_ode < 1e-3, f"max {worst_ode:.2e}")
check("M1 : énergie E = (T²/2)e^{2dt} (dérivée exacte)", worst_E < 1e-12, f"max écart relatif {worst_E:.1e}")

# M2/M3 : énergie du signal arithmétique à la fréquence T_n
N = 10 ** 7
lam = np.zeros(N + 1)
s = np.ones(N + 1, dtype=bool); s[:2] = False
for i in range(2, int(N ** .5) + 1):
    if s[i]:
        s[i * i::i] = False
primes = np.nonzero(s)[0]
for p in primes:
    lp = math.log(p); v = p
    while v <= N:
        lam[v] = lp; v *= p
n = np.arange(N + 1, dtype=float); n[0] = 1
psi = np.cumsum(lam)
U0, U1, NU = math.log(10.0), math.log(N), 2 ** 17
u = np.linspace(U0, U1, NU); x = np.exp(u); ix = np.floor(x).astype(int)
sig = (psi[ix] - x) / np.sqrt(x)
DELTA = 0.1
w_delta = lam * (n ** DELTA + n ** (-DELTA))
psi_d = np.cumsum(w_delta)
main_d = x ** (1 + DELTA) / (1 + DELTA) + x ** (1 - DELTA) / (1 - DELTA)
sig_d = (psi_d[ix] - main_d) / np.sqrt(x)

L = 6.0
centers = np.linspace(U0 + L / 2, U1 - L / 2, 12)


def window_energy(sgl, T, c):
    m = (u >= c - L / 2) & (u <= c + L / 2)
    w = np.hanning(m.sum()); uu = u[m]
    S = np.sum(sgl[m] * w * np.exp(-1j * T * uu)) / np.sum(w)
    return abs(S) ** 2


rows = []
for k in range(5):
    for name, sgl, dtrue in (("zeta", sig, 0.0), ("W_0.1", sig_d, DELTA)):
        lE = [math.log(window_energy(sgl, TS[k], c)) for c in centers]
        sl, ic = np.polyfit(centers, lE, 1)
        rows.append(dict(monde=name, zero=k + 1, T=TS[k], pente_logE=sl, d_mesure=sl / 2, d_attendu=dtrue, logE=lE))
zr = [r for r in rows if r["monde"] == "zeta"]; wr = [r for r in rows if r["monde"] != "zeta"]
LOG.append("- M2 (zeta) : d mesuré = pente(log E)/2 : " + ", ".join(f"T_{r['zero']} {r['d_mesure']:+.4f}" for r in zr))
LOG.append("- M3 (W_0.1) : d mesuré : " + ", ".join(f"T_{r['zero']} {r['d_mesure']:+.4f}" for r in wr))
check("M2 : énergie arithmétique de zeta stationnaire aux 5 premières fréquences (|d| < 0,02 ; observation sur x ≤ 10^7)",
      all(abs(r["d_mesure"]) < 0.02 for r in zr))
pred = np.polyfit(centers, np.log(np.cosh(DELTA * centers) ** 2), 1)[0] / 2
LOG.append(f"- M3 : prédiction de la paire miroir u ↦ 2cosh(δu) (membres ρ ± δ à la même fréquence) : d_eff = δ⟨tanh δu⟩ = {pred:.4f}")
check("M3 : énergie du monde témoin croît, pente = celle de la paire miroir cosh (|d − d_eff| < 0,01) : le détecteur lit d, il ne l'interdit pas",
      all(abs(r["d_mesure"] - pred) < 0.01 for r in wr))

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
tt = np.linspace(0, 6, 2000); T = TS[0]
for d, c, lab in ((0.0, PAL[0], "ON d = 0 : oscillation pure"), (0.25, PAL[1], "d = +0,25 : amplifiée"),
                  (-0.25, PAL[2], "d = −0,25 : amortie")):
    ax[0].plot(tt, y(d, T, 0, tt), color=c, lw=1, label=lab)
    ax[0].plot(tt, np.exp(d * tt), color=c, lw=2, ls="--")
ax[0].set_xlabel("t = log x"); ax[0].set_ylabel("y(t) = e^{dt} cos(T₁ t)")
ax[0].set_title("Mode harmonique d'une Tour (enveloppe e^{dt} en tirets)"); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
for r, c in ((zr[0], PAL[0]), (wr[0], PAL[1]), (zr[2], PAL[2]), (wr[2], PAL[3])):
    ax[1].plot(centers, r["logE"], "o-", color=c, ms=4,
               label=f"{r['monde']} T_{r['zero']} : pente {r['pente_logE']:+.3f} (2d)")
ax[1].set_xlabel("centre de fenêtre u = log x"); ax[1].set_ylabel("log E (énergie au pic)")
ax[1].set_title("Énergie du signal arithmétique : stationnaire pour ζ, croissante pour W_δ")
ax[1].legend(fontsize=8); ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e224_fig_energy.{ext}"), dpi=120)
plt.close(fig)

for r in rows:
    r.pop("logE")
metrics = dict(duree_s=round(time.time() - T0, 1), pass_=sum(": PASS" in l for l in LOG), fail=sum(": FAIL" in l for l in LOG),
               worst_ode=worst_ode, worst_energy=worst_E, rows=rows)
json.dump(metrics, open(os.path.join(OUT, "e224_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e224_output.md"), "w").write("# E224 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(metrics["pass_"], metrics["fail"], metrics["duree_s"])
