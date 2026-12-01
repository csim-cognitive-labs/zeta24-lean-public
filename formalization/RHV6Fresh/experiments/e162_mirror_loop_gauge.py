"""E162 — trajectoire d'une Tour et boucle miroir remise dans l'ordre arithmétique (auteur, 2026-10-03).

1. Une Tour est une trajectoire en u = log x : phase, rayon, vitesse angulaire (hauteur), taux radial (profondeur).
2. Boucle : conjugaison (réflexion par l'axe arithmétique) puis lecture à rebours. Membre par membre :
   conj Gamma_rho(-u) = g(rho) Gamma_{rho*}(u), rho* = 1 - conj(rho), g = (1 - conj rho)/conj rho.
3. Niveau collectif : la somme après boucle porte les mêmes exposants, coefficients 1/(1 - sigma) ; côté premier, c'est
   la somme des poids divisés par l'entier (normalisation miroir), pas la somme des poids.
Mondes : zêta (zéros d'Odlyzko), monde décalé W_delta (membres 1/2 +- delta + iT).
"""
import os, time
import numpy as np

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e162_mirror_loop_gauge_output.md")
Z = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
out = []; P = lambda s="": out.append(s)
G = lambda rho, u: np.exp(u * (rho - 0.5)) / rho
refl = lambda rho: 1 - np.conj(rho)
gauge = lambda rho: refl(rho) / np.conj(rho)

P("# E162 — trajectoire d'une Tour et boucle miroir")
P()
P("## 1. La Tour comme trajectoire (u de log 2 à log 10^6)")
P()
P("| membre | vitesse angulaire mesurée | hauteur | taux radial mesuré d log r/du | profondeur | sens |")
P("|---|---|---|---|---|---|")
u = np.linspace(np.log(2), np.log(1e6), 200001)
for name, rho in [("zêta T_1", 0.5 + 1j * Z[0]), ("zêta T_100", 0.5 + 1j * Z[99]),
                  ("W_0,1 T_1 (+)", 0.6 + 1j * Z[0]), ("W_0,1 T_1 (−)", 0.4 + 1j * Z[0])]:
    g = G(rho, u)
    ang = np.polyfit(u, np.unwrap(np.angle(g)), 1)[0]
    rad = np.polyfit(u, np.log(np.abs(g)), 1)[0]
    P(f"| {name} | {ang:.6f} | {rho.imag:.6f} | {rad:+.6f} | {rho.real - 0.5:+.2f} | "
      f"{'rayon constant' if abs(rad) < 1e-9 else ('rayon croissant' if rad > 0 else 'rayon décroissant')} |")
P()
P("## 2. Boucle membre par membre")
P()
P("| membre | défaut de l'identité de boucle | module de l'étalon | point d'arrivée | même membre |")
P("|---|---|---|---|---|")
uu = np.linspace(0.5, 12, 2001)
for name, rho in [("zêta T_1", 0.5 + 1j * Z[0]), ("zêta T_10", 0.5 + 1j * Z[9]), ("zêta T_100", 0.5 + 1j * Z[99]),
                  ("W_0,1 T_1 (+)", 0.6 + 1j * Z[0]), ("W_0,1 T_1 (−)", 0.4 + 1j * Z[0]),
                  ("W_0,4 T_1 (+)", 0.9 + 1j * Z[0])]:
    lhs = np.conj(G(rho, -uu)); rhs = gauge(rho) * G(refl(rho), uu)
    d = np.max(np.abs(lhs - rhs) / np.abs(lhs))
    P(f"| {name} | {d:.1e} | {abs(gauge(rho)):.9f} | {refl(rho).real:.1f} + {refl(rho).imag:.4f} i | "
      f"{'oui' if abs(refl(rho) - rho) < 1e-12 else 'non (membre miroir)'} |")
P()
P("## 3. Niveau collectif")
P()
P("Famille stable par la réflexion : somme après boucle = somme sur la même famille, coefficients 1/(1 − sigma).")
P()
P("| famille | membres hors ligne | défaut de la fermeture collective |")
P("|---|---|---|")
for name, fam in [("zêta, 200 membres et conjugués", np.concatenate([0.5 + 1j * Z[:200], 0.5 - 1j * Z[:200]])),
                  ("W_0,1, 200 hauteurs, quadruplets", np.concatenate([b + s * 1j * Z[:200] for b in (0.4, 0.6) for s in (1, -1)])),
                  ("W_0,4, 200 hauteurs, quadruplets", np.concatenate([b + s * 1j * Z[:200] for b in (0.1, 0.9) for s in (1, -1)]))]:
    lhs = np.conj(sum(G(r, -uu) for r in fam))
    rhs = sum(np.exp(uu * (s - 0.5)) / (1 - s) for s in fam)
    off = int(np.sum(np.abs(fam.real - 0.5) > 1e-12))
    P(f"| {name} | {off}/{len(fam)} | {np.max(np.abs(lhs - rhs)) / np.max(np.abs(lhs)):.1e} |")
P()
P("L'objet après boucle n'est pas l'objet de départ : côté premier (zêta, 5000 zéros et conjugués), au point x :")
P()
N = 20000
sv = np.ones(N + 1, bool); sv[:2] = False
for i in range(2, int(N ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
lam = np.zeros(N + 1)
for p in np.nonzero(sv)[0]:
    q = p
    while q <= N: lam[q] = np.log(p); q *= p
n = np.arange(N + 1)
rho = 0.5 + 1j * Z
P("| x | somme d'origine (zéros) | poids exacts : (x − psi − log 2pi)/sqrt x | somme après boucle (zéros) | poids/n : sqrt x (somme Lambda/n − log x + gamma) |")
P("|---|---|---|---|---|")
for x in (100.5, 1000.5, 10000.5):
    uu1 = np.log(x); m = n <= x
    orig = 2 * np.sum((np.exp(uu1 * (rho - 0.5)) / rho).real)
    loop = 2 * np.sum((np.exp(uu1 * (rho - 0.5)) / (1 - rho)).real)
    a1 = (x - lam[m].sum() - np.log(2 * np.pi) - 0.5 * np.log(1 - x ** -2.0)) / np.sqrt(x)
    k = np.arange(1, 60)
    a2 = np.sqrt(x) * (np.sum(lam[m][1:] / n[m][1:]) - np.log(x) + np.euler_gamma + np.sum(x ** (-2.0 * k - 1) / (2 * k + 1)))
    P(f"| {x} | {orig:+.4f} | {a1:+.4f} | {loop:+.4f} | {a2:+.4f} |")
P()
P("Lecture : la boucle envoie chaque membre sur son miroir (lui-même en ligne), avec un étalon de module un exactement")
P("en ligne. La somme après boucle est fermée sur la même famille dans zêta comme dans le monde décalé, où tous les")
P("membres sont hors ligne : la fermeture collective est la symétrie de l'ensemble des membres, pas l'invariance de")
P("chaque membre. L'objet arithmétique après boucle est la somme des poids divisés par l'entier, un autre objet que la")
P("somme des poids, en ligne compris.")
P()
P(f"Durée : {time.time() - t0:.1f} s")
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(out))
