"""E159 — paire miroir contre double en ligne : courbure radiale et horizon de lecture (auteur, 2026-10-03).

Référence : la paire 1/2 ± d + iT est comparée au double membre en ligne 1/2 + iT de même hauteur (la configuration que
le certificat global de zeta23 ne sépare pas de la paire serrée), pas à « rien ».

A. Défaut exact dans le terme x^rho/rho contre l'atome de courbure (PairCurvature.lean) : erreur relative.
B. Toute lecture linéaire côté premier à horizon X : séparation normalisée <= 2(cosh(d log X) - 1) ; lecture alignée
   pondérée par Lambda.
C. Horizon d'émergence : premier x où l'enveloppe du défaut paire − double dépasse le reste exact local de psi.
D. Comptage : la paire et le double ont le même comptage et la même absence de changement de signe (analytique).
"""
import os
import time

import numpy as np

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e159_pair_vs_double_curvature_horizon_output.md")
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
out = []
P = lambda s="": out.append(s)

X = 10_000_000
sieve = np.ones(X + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(X ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = False
primes = np.nonzero(sieve)[0]
lam = np.zeros(X + 1)
for p in primes:
    lp = np.log(p); q = p
    while q <= X:
        lam[q] = lp; q *= p
psi = np.cumsum(lam)


def pair_defect(x, t, d):
    s0 = 0.5 + 1j * t
    L = np.log(x)
    return np.exp((s0 + d) * L) / (s0 + d) + np.exp((s0 - d) * L) / (s0 - d) - 2 * np.exp(s0 * L) / s0


def atom_over_s0(x, t, d):
    s0 = 0.5 + 1j * t
    L = np.log(x)
    return np.exp(s0 * L) * 2 * (np.cosh(d * L) - 1) / s0


P("# E159 — paire miroir contre double en ligne : courbure radiale et horizon de lecture")
P()
P("Zéros d'Odlyzko ; premiers <= 1e7 ; reste exact de psi. Référence = double membre en ligne de même hauteur.")
P()

# ---------- A ----------
P("## A. Défaut exact contre atome de courbure")
P()
P("| hauteur | d | x | |défaut| | |atome/point| | erreur relative | borne compilée |d|(x^{1/2+d}+x^{1/2-d})/T² rel. |")
P("|---|---|---|---|---|---|---|")
for t in (T[0], T[19], T[99]):
    for d in (0.4, 0.1, 0.01):
        for x in (1e2, 1e4, 1e7):
            D = pair_defect(x, t, d); A = atom_over_s0(x, t, d)
            bnd = abs(d) * (x ** (0.5 + d) + x ** (0.5 - d)) / t ** 2
            P(f"| {t:.2f} | {d} | {x:.0e} | {abs(D):.3e} | {abs(A):.3e} | {abs(D - A) / abs(D):.2e} | {bnd / abs(D):.2e} |")
P()

# ---------- B ----------
P("## B. Lecture côté premier à horizon X : séparation normalisée paire / double")
P()
P("Borne compilée (toute lecture linéaire portée par n <= X) : 2(cosh(d log X) − 1). Lecture alignée à poids Lambda(n)/n :")
P("moyenne de 2(cosh(d log n) − 1) pondérée par Lambda(n) n^{-1/2}.")
P()
P("| d | X | borne 2(cosh(d log X)−1) | (d log X)² | lecture alignée Lambda |")
P("|---|---|---|---|---|")
for d in (0.4, 0.1, 0.03, 0.01, 0.001):
    for Xh in (10 ** 3, 10 ** 5, 10 ** 7):
        n = np.arange(2, Xh + 1); w = lam[2:Xh + 1] / n * np.sqrt(n)
        al = np.sum(w * 2 * (np.cosh(d * np.log(n)) - 1)) / np.sum(w)
        P(f"| {d} | 1e{int(np.log10(Xh))} | {2 * (np.cosh(d * np.log(Xh)) - 1):.3e} | {(d * np.log(Xh)) ** 2:.3e} | {al:.3e} |")
P()
P("Horizon nécessaire pour une séparation normalisée 1 (2(cosh u − 1) = 1, u = 0,9624) : log X = 0,9624/d.")
P()
P("| d | log X requis | X requis |")
P("|---|---|---|")
for d in (0.4, 0.1, 0.03, 0.01, 0.001):
    u = np.arccosh(1.5) / d
    P(f"| {d} | {u:.1f} | 10^{u / np.log(10):.1f} |")
P()

# ---------- C ----------
P("## C. Horizon d'émergence contre le reste exact de psi")
P()
xs = np.unique(np.logspace(np.log10(20), np.log10(X - 1), 6000).astype(int))
R = psi[xs] - xs
# RMS local de R/sqrt(x) sur fenêtres de 1/20 de décade
r = R / np.sqrt(xs)
lx = np.log10(xs)
rms = np.array([np.sqrt(np.mean(r[(lx > l - 0.1) & (lx <= l + 0.1)] ** 2)) for l in lx])
P(f"RMS local de (psi − x)/√x : médiane {np.median(rms):.3f}, min {rms.min():.3f}, max {rms.max():.3f}.")
P()
P("Enveloppe du défaut paire − double dans psi : 2|défaut| (moitié supérieure et conjuguée). Horizon = premier x où")
P("2|défaut|/√x dépasse le RMS local ; prédiction par la courbure : 4(cosh(d log x) − 1)/|s0| = RMS.")
P()
P("| hauteur | d | horizon mesuré | prédit (courbure) | d · log horizon |")
P("|---|---|---|---|---|")
for t in (T[0], T[19], T[99], T[999]):
    for d in (0.4, 0.3, 0.2, 0.1, 0.05):
        env = 2 * np.abs(pair_defect(xs.astype(float), t, d)) / np.sqrt(xs)
        hit = np.nonzero(env >= rms)[0]
        m = f"{xs[hit[0]]:.3g}" if len(hit) else "> 1e7"
        u = np.arccosh(1 + np.median(rms) * abs(0.5 + 1j * t) / 4) / d
        P(f"| {t:.2f} | {d} | {m} | {np.exp(u):.3g} | {d * np.log(xs[hit[0]]) if len(hit) else float('nan'):.2f} |")
P()

# ---------- D ----------
P("## D. Comptage : la paire et le double ne se séparent pas")
P()
P("Double membre en ligne en T : le comptage avec multiplicité saute de 2 en T ; la fonction réelle de la ligne s'annule à")
P("l'ordre 2, sans changement de signe. Paire 1/2 ± d + iT : le comptage saute de 2 en T ; la fonction réelle de la ligne")
P("ne s'annule pas près de T, sans changement de signe. Comptage et changements de signe sont identiques ; l'écart E147")
P("(+1 par intervalle) sépare la paire du membre simple, pas du double. Le rang par membre distinct (étiquette) les")
P("distingue, mais ce n'est pas une lecture côté premier.")
P()
# ---------- E ----------
P("## E. Les deux signes : paires en ligne serrées réelles contre paire hors ligne de même écart")
P()
P("Pour les plus petits écarts entre zéros consécutifs (1..5000), h = demi-écart ; courbures lues contre le double à")
P("l'horizon X : 2(cos(h log X) − 1) (paire en ligne, réelle) et 2(cosh(h log X) − 1) (paire hors ligne de profondeur h).")
P()
P("| rang | T | h | X | en ligne (réel) | hors ligne (même écart) | (h log X)² |")
P("|---|---|---|---|---|---|---|")
g = np.diff(T)
for i in np.argsort(g)[:5]:
    h = g[i] / 2
    for Xh in (1e3, 1e7):
        u = h * np.log(Xh)
        P(f"| {i + 1} | {(T[i] + T[i + 1]) / 2:.2f} | {h:.4f} | {Xh:.0e} | {2 * (np.cos(u) - 1):+.4f} | {2 * (np.cosh(u) - 1):+.4f} | {u * u:.4f} |")
P()
P(f"Durée : {time.time() - t0:.1f} s")
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(out))
