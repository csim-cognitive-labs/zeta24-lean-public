#!/usr/bin/env python3
"""E228 — stabilité des modes et théorème spectral (mission E224–E230, 2026-10-13).

Question : quelle structure exclut réellement les fréquences complexes ? Modèles de contrôle (dimension finie, exacts) :
  A oscillateur autoadjoint : H = Hᵀ réel (ou hermitien) ⟹ spectre réel (théorème spectral) ;
  B amorti / C amplifié : générateur de y'' − 2dy' + (T²+d²)y = 0, matrice compagnon [[0,1],[−(T²+d²), 2d]] : valeurs
    propres d ± iT, complexes pour d ≠ 0 ;
  D symétrique mais non autoadjoint : A = Aᵀ à coefficients complexes : valeurs propres complexes ;
  E fonction entière paire réelle à zéros complexes : f(z) = (z² − w²)(z² − w̄²) e^{−z²}, w = 3 + 0,4i ; et Ξ_δ du monde W_δ.
  F « construction de Hilbert–Pólya circulaire » : diag(γ_n) est autoadjoint ⟺ γ_n réels : l'opérateur construit DEPUIS les
    zéros n'apporte rien ; il faudrait un opérateur défini SANS les zéros, de spectre démontré égal à {γ_n}.
Mesure de la séparation : pour chaque modèle, liste des propriétés vraies (symétrie, réalité de la fonction sur l'axe,
parité, positivité du noyau, autoadjonction) et réalité du spectre. Seule l'autoadjonction (avec un produit scalaire défini
positif) sépare.
"""
import os, json, time
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e228_zero_mode_stability"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
LOG = []
rng = np.random.default_rng(228)


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


rows = []
# A autoadjoint
M = rng.standard_normal((40, 40)); H = M + M.T
evA = np.linalg.eigvals(H)
rows.append(("A autoadjoint réel", True, True, True, float(np.max(np.abs(evA.imag)))))
check("A : H = Hᵀ réel ⟹ spectre réel", np.max(np.abs(evA.imag)) < 1e-10)
# B, C compagnon
for name, d in (("B amorti d = −0,1", -0.1), ("C amplifié d = +0,1", 0.1), ("ON d = 0", 0.0)):
    T = TS[0]
    Cm = np.array([[0, 1], [-(T * T + d * d), 2 * d]])
    ev = np.linalg.eigvals(Cm)
    check(f"{name} : générateur compagnon, valeurs propres d ± iT", np.allclose(sorted(ev.real), [d, d]) and
          np.allclose(sorted(np.abs(ev.imag)), [T, T]), ", ".join(f"{e:.4f}" for e in ev))
    rows.append((name, False, True, False, float(abs(ev[0].real))))
# D symétrique complexe
Mc = rng.standard_normal((40, 40)) + 1j * rng.standard_normal((40, 40)); Ac = Mc + Mc.T
evD = np.linalg.eigvals(Ac)
check("D : A = Aᵀ complexe (symétrique, non autoadjoint) : spectre complexe", np.max(np.abs(evD.imag)) > 1,
      f"max |Im λ| {np.max(np.abs(evD.imag)):.2f}")
rows.append(("D symétrique non autoadjoint", True, False, False, float(np.max(np.abs(evD.imag)))))
# E fonction paire réelle à zéros complexes
w = 3 + 0.4j
coeffs = np.poly([w, -w, np.conj(w), -np.conj(w)])
check("E : f(z) = (z² − w²)(z² − w̄²) e^{−z²} : paire, réelle sur ℝ, zéros ±w, ±w̄ non réels",
      np.allclose(coeffs.imag, 0) and np.allclose(coeffs[1::2], 0), f"coefficients {np.round(coeffs.real, 4)}")
rows.append(("E paire réelle à zéros complexes", True, False, False, 0.4))
# F Hilbert–Polya circulaire
g = TS[:50]
Hd = np.diag(g)
check("F : diag(γ_n) autoadjoint et de spectre {γ_n} ; avec un γ complexe il cesse de l'être (construction circulaire)",
      np.allclose(np.linalg.eigvals(Hd), g) and not np.allclose(np.diag(g + 0.1j), np.diag(g + 0.1j).conj().T))
# compagnon de Jacobi : matrice tridiagonale réelle symétrique de spectre prescrit {γ_n} existe (Lanczos) : circularité
Q, _ = np.linalg.qr(rng.standard_normal((50, 50)))
J = Q @ Hd @ Q.T
check("F : toute famille réelle finie est le spectre d'une matrice symétrique réelle (conjugaison orthogonale) : "
      "l'existence d'un opérateur de spectre {γ_n} ne démontre rien tant qu'il n'est pas défini sans les γ_n",
      np.allclose(np.sort(np.linalg.eigvals(J).real), np.sort(g)))

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
ax[0].plot(evA.real, evA.imag, "o", color=PAL[0], ms=5, label="A autoadjoint")
ax[0].plot(evD.real, evD.imag, "s", color=PAL[1], ms=5, label="D symétrique complexe")
ax[0].axhline(0, color="#888", lw=1); ax[0].set_xlabel("Re λ"); ax[0].set_ylabel("Im λ")
ax[0].set_title("Symétrie seule ≠ autoadjonction : spectre réel ou non"); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
tt = np.linspace(0, 8, 1500)
for d, c in ((0.0, PAL[0]), (0.1, PAL[1]), (-0.1, PAL[2])):
    ax[1].plot(tt, np.exp(d * tt) * np.cos(TS[0] * tt), color=c, lw=1, label=f"mode d = {d:+.1f} (valeurs propres d ± iT)")
ax[1].set_xlabel("t = log x"); ax[1].set_title("Modes du générateur compagnon"); ax[1].legend(fontsize=8); ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e228_fig_modes.{ext}"), dpi=120)
plt.close(fig)
metrics = dict(duree_s=round(time.time() - T0, 1), pass_=sum(": PASS" in l for l in LOG), fail=sum(": FAIL" in l for l in LOG),
               modeles=[dict(modele=r[0], symetrique=r[1], spectre_reel=r[2], autoadjoint=r[3], mesure=r[4]) for r in rows])
json.dump(metrics, open(os.path.join(OUT, "e228_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e228_output.md"), "w").write("# E228 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(metrics["pass_"], metrics["fail"], metrics["duree_s"])
