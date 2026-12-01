#!/usr/bin/env python3
"""E227 — contrainte de restauration tirée de l'équation fonctionnelle (mission E224–E230, 2026-10-13).

F(d, T) = xi(1/2 + d + iT). Symétries : F(d, T) = F(−d, −T) (équation fonctionnelle), conj F(d, T) = F(d, −T) (réalité),
donc |F(d, T)| = |F(−d, T)| (parité radiale à hauteur fixée) et ∂_d log|F| = Re (xi'/xi) s'annule en d = 0 hors des zéros.
« Force de restauration radiale » : R(d, T) = ∂_d log|F(d, T)| = Re xi'/xi(1/2 + d + iT) = Σ_ρ (1/2 + d − β)/|s − ρ|²
(produit de Hadamard, termes appariés ρ ↔ 1 − ρ̄). Contribution d'un zéro : > 0 si σ > β, < 0 si σ < β.
Critère connu (Lagarias 1999, « On a positivity property of the Riemann ξ-function », Acta Arith. 89) : RH ⟺ R > 0 sur
Re s > 1/2 (hors zéros) ; forme monotone (Sondow–Dumitrescu 2010) : RH ⟺ |ξ(σ + iT)| croissante en σ > 1/2 pour tout T.
Mesures : symétries ; R > 0 sur une grille de zeta ; décomposition de Hadamard tronquée ; contre-modèle
F_δ(s) = xi(s − δ)xi(s + δ) (même équation fonctionnelle, réel sur la ligne) : R_δ < 0 juste sous le zéro décalé 1/2 + δ + iγ₁.
"""
import os, json, math, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
mp.mp.dps = 25
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e227_functional_equation_restoring_constraint"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
LOG = []


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


def xi(s):
    return mp.mpf(1) / 2 * s * (s - 1) * mp.pi ** (-s / 2) * mp.gamma(s / 2) * mp.zeta(s)


def F(d, T):
    return xi(mp.mpf(1) / 2 + d + 1j * T)


def R(fun, s):
    return mp.re(mp.diff(fun, s) / fun(s))


errs = []
for d, T in ((0.1, 7.0), (0.3, 18.0), (0.2, 25.5), (0.45, 40.0)):
    errs.append(abs(F(d, T) - F(-d, -T)) / abs(F(d, T)))
    errs.append(abs(mp.conj(F(d, T)) - F(d, -T)) / abs(F(d, T)))
    errs.append(abs(abs(F(d, T)) - abs(F(-d, T))) / abs(F(d, T)))
check("symétries F(d,T) = F(−d,−T), conj F(d,T) = F(d,−T), |F(d,T)| = |F(−d,T)|", max(errs) < 1e-20, f"{float(max(errs)):.1e}")

# R > 0 sur une grille de zeta
grid_d = [0.02, 0.05, 0.1, 0.2, 0.35, 0.5, 0.75]
grid_T = np.linspace(5, 60, 111)
Rz = np.array([[float(R(xi, mp.mpf(1) / 2 + d + 1j * T)) for T in grid_T] for d in grid_d])
check("zeta : R(d, T) = Re ξ'/ξ > 0 sur la grille d ∈ [0,02 ; 0,75], T ∈ [5 ; 60] (observation ; ⟺ RH une fois quantifiée)",
      np.all(Rz > 0), f"min {Rz.min():.3e}")
# monotonie de |xi| en sigma
mono = all(abs(F(grid_d[i + 1], T)) > abs(F(grid_d[i], T)) for T in grid_T[::10] for i in range(len(grid_d) - 1))
check("zeta : |ξ(σ + iT)| croissante en σ > 1/2 sur la grille (forme de Sondow–Dumitrescu, ⟺ RH quantifiée)", mono)

# Hadamard tronqué
s0 = mp.mpf(0.75) + 20j
had = sum((float(mp.re(s0)) - 0.5) / abs(complex(s0) - complex(0.5, g)) ** 2 +
          (float(mp.re(s0)) - 0.5) / abs(complex(s0) - complex(0.5, -g)) ** 2 for g in TS)
ref = float(R(xi, s0))
check("R = Σ_ρ (σ − β)/|s − ρ|² (5000 zéros publiés, ON ; queue < 1e−3)", abs(had - ref) < 2e-3, f"{had:.6f} contre {ref:.6f}")

# contre-modèle F_delta
delta = mp.mpf(0.25)
Fd = lambda s: xi(s - delta) * xi(s + delta)
errs_d = [abs(Fd(1 - s) - Fd(s)) / abs(Fd(s)) for s in (mp.mpc(0.3, 9), mp.mpc(0.9, 21))]
check("contre-modèle F_δ = ξ(s−δ)ξ(s+δ) : même équation fonctionnelle F_δ(1−s) = F_δ(s)", max(errs_d) < 1e-20)
g1 = mp.mpf(TS[0])
Rd_below = float(R(Fd, mp.mpf(0.5) + delta - mp.mpf(0.05) + 1j * g1))
Rd_above = float(R(Fd, mp.mpf(0.5) + delta + mp.mpf(0.05) + 1j * g1))
check("contre-modèle : R_δ < 0 juste sous le zéro décalé (σ = 1/2 + δ − 0,05), > 0 juste au-dessus : la « restauration » "
      "n'est pas une conséquence de l'équation fonctionnelle", Rd_below < 0 < Rd_above, f"{Rd_below:.3f} / {Rd_above:.3f}")
lineval = [float(mp.im(Fd(mp.mpf(0.5) + 1j * t))) / max(1e-300, abs(float(mp.re(Fd(mp.mpf(0.5) + 1j * t))))) for t in (3, 11, 17)]
check("contre-modèle : F_δ réel sur la ligne critique (comme ξ)", max(abs(v) for v in lineval) < 1e-15)

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
for i, d in enumerate(grid_d[:5]):
    ax[0].plot(grid_T, Rz[i], color=PAL[i], lw=1.3, label=f"ζ : d = {d}")
ax[0].set_yscale("log"); ax[0].set_xlabel("T"); ax[0].set_ylabel("R = Re ξ'/ξ(1/2 + d + iT)")
ax[0].set_title("Force radiale R(d, T) > 0 pour ζ (grille)"); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
ds = np.linspace(0.005, 0.7, 140)
ax[1].plot(ds, [float(R(xi, mp.mpf(0.5) + v + 1j * g1)) for v in ds], color=PAL[0], lw=2, label="ζ, T = γ₁")
ax[1].plot(ds, [float(R(Fd, mp.mpf(0.5) + v + 1j * g1)) for v in ds], color=PAL[1], lw=2, label="F_δ = ξ(s−δ)ξ(s+δ), δ = 1/4")
ax[1].axhline(0, color="#888", lw=1); ax[1].axvline(float(delta), color=PAL[1], ls=":", lw=1)
ax[1].set_ylim(-30, 30); ax[1].set_xlabel("d = σ − 1/2"); ax[1].set_ylabel("R")
ax[1].set_title("Même équation fonctionnelle, signe de R opposé sous le zéro décalé"); ax[1].legend(fontsize=8)
ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e227_fig_restoring.{ext}"), dpi=120)
plt.close(fig)
metrics = dict(duree_s=round(time.time() - T0, 1), pass_=sum(": PASS" in l for l in LOG), fail=sum(": FAIL" in l for l in LOG),
               R_min_zeta=float(Rz.min()), R_delta_below=Rd_below, R_delta_above=Rd_above, hadamard=[had, ref])
json.dump(metrics, open(os.path.join(OUT, "e227_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e227_output.md"), "w").write("# E227 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(metrics["pass_"], metrics["fail"], metrics["duree_s"])
