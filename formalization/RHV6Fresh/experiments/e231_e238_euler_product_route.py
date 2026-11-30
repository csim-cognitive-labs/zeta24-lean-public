#!/usr/bin/env python3
"""Route transversale IV — identités du produit eulérien (mission E231–E238, 2026-10-13).

Pour Re s > 1 : −ζ'/ζ(s) = Σ Λ(n) n^{−s}. Propriété plus faible démontrable dans le domaine de convergence : pour σ > 1, le
noyau K_σ(t) = −ζ'/ζ(σ + it) est de type positif (Bochner : transformée d'une mesure positive Σ Λ(n) n^{−σ} δ_{log n}) ;
toute matrice [K_σ(t_j − t_k)] est hermitienne semi-définie positive (Lean : weighted_gram_nonneg pour les sommes finies).
Questions : (1) cette positivité est-elle propre à ζ ? (contrôle : monde témoin W_δ, poids Λ(n)(n^δ + n^{−δ}) ≥ 0, zéros
hors ligne) ; (2) se transporte-t-elle dans la bande critique ? (prolongement analytique : test à σ = 0,75 et σ = 0,55).
"""
import os, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from e231_e238_common import PAL, Log, vonmangoldt_upto, save

T0 = time.time(); mp.mp.dps = 25
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e231_e238_euler_product_route"); os.makedirs(OUT, exist_ok=True)
L = Log()
N = 20000
LAM = vonmangoldt_upto(N); n = np.arange(N + 1, dtype=float); n[0] = 1.0
ts = np.linspace(0, 40, 33)


def gram(weights, sigma):
    sel = weights > 0
    a = weights[sel] * n[sel] ** (-sigma); lg = np.log(n[sel])
    D = ts[:, None] - ts[None, :]
    return np.array([[np.sum(a * np.exp(-1j * D[i, k] * lg)) for k in range(len(ts))] for i in range(len(ts))])


for delta in (0.0, .1, .25):
    w = LAM * (n ** delta + n ** (-delta)) / (2 if delta == 0 else 1)
    ev = np.linalg.eigvalsh(gram(w, 1.5 + delta))
    L.check(f"Gram eulérien tronqué (N = {N}), σ = {1.5 + delta}, poids {'Λ' if delta == 0 else f'Λ(n)(n^δ + n^−δ), δ = {delta} (monde témoin, zéros hors ligne)'} : "
            "semi-défini positif", ev.min() > -1e-9 * abs(ev).max(), f"valeur propre min {ev.min():.3e}")
# noyau exact −ζ'/ζ(σ + it) : type positif à σ = 2, pas dans la bande
def K(sigma, t):
    s = mp.mpc(sigma, t)
    return complex(-mp.diff(mp.zeta, s) / mp.zeta(s))


res = {}
for sigma in (2.0, 1.2, .75, .55):
    M = np.array([[K(sigma, ts[i] - ts[k]) for k in range(len(ts))] for i in range(len(ts))])
    herm = np.max(np.abs(M - M.conj().T))
    ev = np.linalg.eigvalsh((M + M.conj().T) / 2)
    res[sigma] = (ev.min(), ev.max(), herm)
L.check("σ = 2 et σ = 1,2 : matrice [−ζ'/ζ(σ + i(t_j − t_k))] hermitienne semi-définie positive (Bochner, domaine de convergence)",
        res[2.0][0] > -1e-8 and res[1.2][0] > -1e-8, f"min {res[2.0][0]:.2e} ; {res[1.2][0]:.2e}")
L.check("σ = 0,75 et 0,55 (bande critique, prolongement) : la matrice a des valeurs propres NÉGATIVES — la positivité ne se "
        "transporte pas par prolongement analytique", res[.75][0] < 0 and res[.55][0] < 0,
        f"min {res[.75][0]:.2e} ; {res[.55][0]:.2e}")
tt = np.linspace(0, 50, 1001)
re75 = [K(.75, t).real for t in tt]
L.check("Re(−ζ'/ζ(0,75 + it)) prend des valeurs négatives sur [0, 50] (le pôle et les zéros dominent)", min(re75) < 0,
        f"min {min(re75):.3f}")
L.note("monde témoin W_δ = ζ(s−δ)ζ(s+δ) : −W'/W = Σ Λ(n)(n^δ + n^{−δ}) n^{−s} à poids positifs (shiftedWorld_weight_ge) : même "
       "positivité de Gram pour σ > 1 + δ, zéros hors ligne : la positivité eulérienne ne sépare pas (E153)")
L.note("formes de positivité équivalentes à RH (Weil, Li, Lagarias) : non réintroduites")
fig, ax = plt.subplots(figsize=(10, 5))
for s_, c in ((2.0, PAL[0]), (1.2, PAL[1]), (.75, PAL[2]), (.55, PAL[3])):
    ax.plot(tt, [K(s_, t).real for t in tt], color=c, lw=1, label=f"Re(−ζ'/ζ({s_} + it))")
ax.axhline(0, color="#888", lw=.6); ax.set_ylim(-6, 8); ax.set_xlabel("t")
ax.set_title("Route eulérienne : positivité dans Re s > 1, perdue dans la bande critique"); ax.legend(fontsize=8); ax.grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"euler_fig.{ext}"), dpi=120)
plt.close(fig)
save(OUT, "euler_route", L, dict(eig={str(k): v for k, v in res.items()},
                                 verdict="EULER_PRODUCT_ROUTE=REFUTED (positivité vraie pour W_δ ; non transportée dans la bande)"), T0)
