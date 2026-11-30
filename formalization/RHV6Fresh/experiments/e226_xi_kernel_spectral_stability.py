#!/usr/bin/env python3
"""E226 — noyau de Fourier de Xi et stabilité des fréquences (mission E224–E230, 2026-10-13).

xi(s) = ½ s(s−1) π^{−s/2} Γ(s/2) ζ(s), Xi(z) = xi(1/2 + iz), Xi(z) = Xi(−z).
Noyau (Riemann ; Titchmarsh, The Theory of the Riemann Zeta-Function, 2e éd., §2.16, éq. (2.16.1)) :
  Xi(z) = 2 ∫_0^∞ Φ(u) cos(zu) du,  Φ(u) = 2 Σ_{n≥1} (2π² n⁴ e^{9u/2} − 3π n² e^{5u/2}) exp(−π n² e^{2u}),
Φ pair, > 0, décroissance doublement exponentielle. La normalisation est VÉRIFIÉE numériquement contre mpmath (M1), pas supposée.
Propriétés candidates :
  P1 positivité / parité / décroissance du noyau ; P2 opérateur symétrique (E228) ; P3 stabilité des fréquences.
Contre-modèles (noyaux pairs, > 0, décroissance rapide, dont la transformée a des zéros NON réels) :
  K_a,b(u) = e^{−u²}(1 + a cos bu), 0 < a < 1 : transformée √π e^{−z²/4}(1 + a e^{−b²/4} cosh(bz/2)), > 0 sur ℝ, zéros
     z = (2/b)(±arccosh(C) + iπ(2k+1)), C = e^{b²/4}/a : TOUS non réels (exact) ;
  K_δ = (Φ e^{δ·}) ∗ (Φ e^{−δ·}) (convolution sur ℝ, Φ prolongé pair) : transformée Xi(z − iδ)Xi(z + iδ), > 0, zéros
     γ ± iδ (côté s : 1/2 ∓ δ + iγ, hors ligne) — c'est le monde W_δ d'E135 ;
  de Bruijn–Newman Φ_t = e^{tu²}Φ, t < 0 : pair, > 0, et transformée à zéros non réels pour tout t < 0 (Rodgers–Tao 2018,
     Λ ≥ 0 ; cité, non recalculé : zéros à des hauteurs hors de portée).
"""
import os, json, math, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
mp.mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e226_xi_kernel_spectral_stability"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
LOG = []


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


def Phi(u):
    u = mp.mpf(u)
    return 2 * mp.nsum(lambda n: (2 * mp.pi ** 2 * n ** 4 * mp.e ** (9 * u / 2) - 3 * mp.pi * n ** 2 * mp.e ** (5 * u / 2))
                       * mp.e ** (-mp.pi * n ** 2 * mp.e ** (2 * u)), [1, mp.inf])


def xi(s):
    return mp.mpf(1) / 2 * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def Xi_kernel(z):
    return 2 * mp.quad(lambda u: Phi(u) * mp.cos(z * u), [0, 0.5, 1, 2, 4])


# M1 normalisation
errs = []
for z in (0, 3, 7.5, 10):
    a, b = Xi_kernel(z), xi(mp.mpf(1) / 2 + 1j * z)
    errs.append(abs(a - b) / abs(b))
check("M1 : Xi(z) = 2∫Φ(u)cos(zu)du coïncide avec ½s(s−1)π^{−s/2}Γ(s/2)ζ(s), s = 1/2 + iz (z = 0 ; 3 ; 7,5 ; 10)",
      max(errs) < 1e-15, f"écart relatif max {float(max(errs)):.1e}")
zz = [abs(Xi_kernel(mp.mpf(T))) / abs(Xi_kernel(mp.mpf(T) + 0.5)) for T in TS[:3]]
check("M1 : la transformée du noyau s'annule aux hauteurs publiées T_1..T_3 (rapport à Xi(T + 0,5))",
      max(zz) < 1e-6, ", ".join(f"{float(v):.1e}" for v in zz))

# M2 propriétés du noyau
ug = np.linspace(0, 2.5, 251)
ph = np.array([float(Phi(v)) for v in ug])
evd = max(abs(Phi(-mp.mpf(v)) - Phi(mp.mpf(v))) / Phi(mp.mpf(v)) for v in ug[::25] if v <= 1.5)
check("P1 : Φ > 0 sur [0 ; 2,5] (grille)", np.all(ph > 0), f"min {ph.min():.2e}")
check("P1 : Φ pair (Φ(−u) = Φ(u), u ≤ 1,5, 30 chiffres ; au-delà la série en −u perd la précision par annulation)", evd < 1e-15, f"{float(evd):.1e}")
check("P1 : Φ strictement décroissante sur ]0 ; 2,5] (grille)", np.all(np.diff(ph) < 0))

# M3 contre-modèle gaussien modulé (exact)
a, b = 0.5, 6.0
C = mp.e ** (mp.mpf(b) ** 2 / 4) / a
L = mp.acosh(C)
zeros_mp = [mp.mpc(2 / mp.mpf(b) * L, 2 / mp.mpf(b) * mp.pi * (2 * k + 1)) for k in range(3)]
zeros_cm = [complex(z) for z in zeros_mp]
Fcm = lambda z: mp.sqrt(mp.pi) * mp.e ** (-z * z / 4) * (1 + a * mp.e ** (-b * b / 4) * mp.cosh(b * z / 2))
Kcm = lambda u: mp.e ** (-u * u) * (1 + a * mp.cos(b * u))
num = [abs(mp.quad(lambda u: Kcm(u) * mp.e ** (1j * z * u), mp.linspace(-9, 9, 19))) /
       abs(mp.sqrt(mp.pi) * mp.e ** (-z * z / 4)) for z in zeros_mp]
check("M3 : noyau e^{−u²}(1 + ½cos 6u) > 0, pair ; sa transformée s'annule en z = (2/b)(arccosh C + iπ(2k+1)), NON réels",
      max(num) < 1e-10 and min(Kcm(mp.mpf(v)) for v in np.linspace(-5, 5, 1001)) > 0,
      "zéros " + ", ".join(f"{z.real:.3f}{z.imag:+.3f}i" for z in zeros_cm) + f" ; |F|/|√π e^(−z²/4)| {float(max(num)):.1e}")
xr = np.linspace(-20, 20, 2001)
check("M3 : transformée > 0 sur l'axe réel (aucun zéro réel, tous ses zéros sont non réels)",
      min(float(mp.re(Fcm(mp.mpf(v)))) for v in xr) > 0)

# M4 contre-modèle W_delta : noyau (Φ e^{δu}) ∗ (Φ e^{−δu})
delta = 0.25
uu = np.linspace(-3.0, 3.0, 1201); du = uu[1] - uu[0]
phi_full = np.array([float(Phi(abs(v))) for v in uu])
f1, f2 = phi_full * np.exp(delta * uu), phi_full * np.exp(-delta * uu)
Kd = np.convolve(f1, f2, mode="same") * du
check("M4 : noyau K_δ = (Φe^{δu}) ∗ (Φe^{−δu}) > 0 et pair (δ = 1/4)",
      np.all(Kd[np.abs(uu) < 2.5] > 0) and np.max(np.abs(Kd - Kd[::-1])) / Kd.max() < 1e-10)
g1 = mp.mpf(TS[0])
Wd = lambda z: xi(mp.mpf(1) / 2 + 1j * (z - 1j * delta)) * xi(mp.mpf(1) / 2 + 1j * (z + 1j * delta))
# transformée de K_δ = Xi(z − iδ)Xi(z + iδ) ; vérification en z réel
zchk = 5.0
Fnum = np.sum(Kd * np.cos(zchk * uu)) * du
check("M4 : transformée de K_δ = Xi(z − iδ)Xi(z + iδ) (z = 5, quadrature)", abs(Fnum - float(mp.re(Wd(zchk)))) /
      abs(float(mp.re(Wd(zchk)))) < 1e-4, f"{Fnum:.6e} contre {float(mp.re(Wd(zchk))):.6e}")
check("M4 : zéros de la transformée en γ₁ ± iδ, c'est-à-dire s = 1/2 ∓ δ + iγ₁ (hors de la ligne)",
      abs(Wd(g1 + 1j * delta)) < 1e-15 * abs(Wd(g1 + 1j * delta + 0.5)) * 1e10 and abs(Wd(g1 - 1j * delta)) < 1e-12)

fig, ax = plt.subplots(1, 3, figsize=(17, 5))
ax[0].semilogy(ug, ph, color=PAL[0], lw=2, label="Φ (Riemann) : pair, > 0, décroissant")
ax[0].semilogy(uu[uu >= 0], Kd[uu >= 0] / Kd.max() * ph[0], color=PAL[1], lw=1.5, ls="--",
               label="K_δ (W_δ), normalisé : pair, > 0")
ax[0].set_xlabel("u"); ax[0].set_title("Noyaux positifs et pairs"); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
zr = np.linspace(0, 40, 801)
ax[1].plot(zr, [float(mp.re(xi(0.5 + 1j * v))) for v in zr], color=PAL[0], lw=1.5, label="Ξ(z) : zéros réels γ_n")
ax[1].axhline(0, color="#888", lw=1)
for T in TS[:6]:
    ax[1].axvline(T, color=PAL[2], lw=.8, ls=":")
ax[1].set_xlabel("z réel"); ax[1].set_title("Ξ et ses zéros (pointillés : hauteurs publiées)"); ax[1].legend(fontsize=8)
ax[1].grid(alpha=.25)
ax[2].plot([z.real for z in zeros_cm] + [-z.real for z in zeros_cm], [z.imag for z in zeros_cm] * 2, "o", color=PAL[1],
           ms=8, markeredgecolor="white", label="noyau e^{−u²}(1+½cos 6u)")
ax[2].plot([TS[0], TS[1]] * 2, [delta, delta, -delta, -delta], "s", color=PAL[3], ms=8, markeredgecolor="white",
           label="noyau K_δ (W_δ), δ = 1/4")
ax[2].plot(TS[:2], [0, 0], "D", color=PAL[0], ms=8, markeredgecolor="white", label="Ξ (ζ)")
ax[2].axhline(0, color="#888", lw=1); ax[2].set_xlabel("Re z"); ax[2].set_ylabel("Im z")
ax[2].set_title("Noyaux positifs : zéros réels (ζ) ou non réels"); ax[2].legend(fontsize=8); ax[2].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e226_fig_kernel.{ext}"), dpi=120)
plt.close(fig)
metrics = dict(duree_s=round(time.time() - T0, 1), pass_=sum(": PASS" in l for l in LOG), fail=sum(": FAIL" in l for l in LOG),
               zeros_contre_modele=[str(z) for z in zeros_cm])
json.dump(metrics, open(os.path.join(OUT, "e226_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e226_output.md"), "w").write("# E226 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(metrics["pass_"], metrics["fail"], metrics["duree_s"])
