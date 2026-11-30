"""E160 — les deux continuations de la configuration dégénérée et leur interaction avec les Tours engagées (auteur, 2026-10-03).

Configuration de référence : double membre en ligne 1/2 + iT (point de comparaison, pas un événement de l'histoire).
Continuation radiale : paire 1/2 ± d + iT (eps = +d²). Continuation verticale : paire 1/2 + i(T ± h) (eps = −h²).
Canal réel : contribution −2 Re(x^rho/rho) au reste psi(x) − x.

A. Factorisation (PairInteraction.lean) : changement d'interaction avec chaque Tour engagée = courbure × interaction du
   double ; signe de l'interaction double / Tour sur fenêtres, Tour par Tour.
B. Interaction avec tout le côté premier (reste exact), au premier ordre en eps : J = ∫ (log x)² · canal du double · reste,
   mesure d log x / x. Changement radial ≈ +d² J, vertical ≈ −h² J. Signe de J par hauteur et fenêtre, dans :
   zêta avec le terme propre, zêta sans le terme propre, écarts premiers permutés (ordre détruit, poids gardés),
   signes aléatoires sur Lambda (support et |poids| gardés, structure multiplicative détruite), monde W_delta.
C. Raffinement : courbure verticale bornée par 4, radiale non bornée.
"""
import os
import time

import numpy as np

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e160_continuations_interaction_engaged_towers_output.md")
Z = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
out = []
P = lambda s="": out.append(s)
rng = np.random.default_rng(160)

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
n_all = np.arange(X + 1, dtype=float)

# grille log-uniforme fine (pas 6e-5 en log x)
U = np.linspace(np.log(1e2), np.log(X - 1), 190_000)
xs = np.exp(U).astype(np.int64)
xf = xs.astype(float)
L = np.log(xf)
dU = U[1] - U[0]


def member_channel(t, x=xf):
    s = 0.5 + 1j * t
    return -2 * np.real(np.exp(s * np.log(x)) / s)


def remainder(weights, background):
    c = np.cumsum(weights)
    return c[xs] - background


worlds = {}
worlds["zêta (reste exact de psi)"] = remainder(lam, xf)
# ordre détruit : écarts premiers permutés, poids log p aux nouvelles positions (premiers seuls, comparé à theta)
gaps = np.diff(primes); rng.shuffle(gaps)
pp = np.concatenate([[2], 2 + np.cumsum(gaps)]); pp = pp[pp <= X]
w_perm = np.zeros(X + 1); w_perm[pp] = np.log(pp)
w_theta = np.zeros(X + 1); w_theta[primes] = np.log(primes)
worlds["zêta, premiers seuls (theta)"] = remainder(w_theta, xf)
worlds["écarts permutés (ordre détruit)"] = remainder(w_perm, xf)
sg = rng.choice([-1.0, 1.0], size=X + 1)
worlds["signes aléatoires sur Lambda"] = remainder(lam * sg, 0.0)
dl = 0.1
w_sh = lam * (n_all ** dl + np.where(n_all > 0, n_all, 1.0) ** (-dl))
worlds[f"W_δ, δ = {dl}"] = remainder(w_sh, xf ** (1 + dl) / (1 + dl) + xf ** (1 - dl) / (1 - dl))

P("# E160 — les deux continuations de la configuration dégénérée et leur interaction avec les Tours engagées")
P()
P("Zéros d'Odlyzko (5000) ; premiers <= 1e7 ; grille log-uniforme de 190 000 points sur [1e2, 1e7].")
P("Référence = double membre en ligne (point de comparaison) ; continuation radiale eps = +d², verticale eps = −h².")
P()

# ---------- A ----------
P("## A. Factorisation et signe de l'interaction, Tour par Tour")
P()
P("Pour la référence au rang k (hauteur T_k), Tours engagées = membres j ≠ k (j < 1000). Interaction intégrée sur la")
P("fenêtre [1e3, 1e5] (mesure d log x / x). Rapport changement exact / (courbure × interaction du double) et part des")
P("Tours d'interaction positive avec le double.")
P()
P("| k | T_k | d = h | rapport radial | rapport vertical | radial × vertical < 0 | part des Tours positives |")
P("|---|---|---|---|---|---|---|")
win = (xf >= 1e3) & (xf <= 1e5)
Lw, xw = L[win], xf[win]
for k in (0, 9, 99):
    t = Z[k]; s0 = 0.5 + 1j * t
    ref = member_channel(t, xw)              # canal d'un membre en ligne (le double = 2 fois)
    others = [j for j in range(1000) if j != k]
    cross = np.array([np.sum(ref * member_channel(Z[j], xw) / xw) * dU for j in others])
    pos = np.mean(cross > 0)
    for e in (0.1, 0.01):
        kap = 2 * (np.cosh(e * Lw) - 1); cl = 2 * (np.cos(e * Lw) - 1)
        rad = -2 * np.real(np.exp(s0 * Lw) / s0) * kap      # atome radial (canal)
        ver = -2 * np.real(np.exp(s0 * Lw) / s0) * cl
        oth = sum(member_channel(Z[j], xw) for j in others[:200])
        Ir = np.sum(rad * oth / xw) * dU; Iv = np.sum(ver * oth / xw) * dU
        # exact (paire avec dénominateurs)
        exr = -2 * np.real(np.exp((s0 + e) * Lw) / (s0 + e) + np.exp((s0 - e) * Lw) / (s0 - e) - 2 * np.exp(s0 * Lw) / s0)
        exv = -2 * np.real(np.exp((s0 + 1j * e) * Lw) / (s0 + 1j * e) + np.exp((s0 - 1j * e) * Lw) / (s0 - 1j * e)
                           - 2 * np.exp(s0 * Lw) / s0)
        Er = np.sum(exr * oth / xw) * dU; Ev = np.sum(exv * oth / xw) * dU
        P(f"| {k + 1} | {t:.2f} | {e} | {Er / Ir:.3f} | {Ev / Iv:.3f} | {'oui' if Er * Ev < 0 else 'non'} | {pos:.3f} |")
P()
P("(rapports : changement exact avec dénominateurs / atome courbure × interaction, sur 200 Tours engagées.)")
P()

# ---------- B ----------
P("## B. Interaction avec tout le côté premier, au premier ordre en eps")
P()
P("J(T, fenêtre) = ∫ (log x)² · canal du membre de hauteur T · reste du monde, d log x / x. Changement radial ≈ +d²·J,")
P("vertical ≈ −h²·J. Hauteurs : les 300 premiers membres de zêta. Part des hauteurs où J > 0 (0,5 = signe libre) et")
P("|moyenne|/écart-type.")
P()
P("| monde | fenêtre | part J > 0 | |moyenne|/écart-type |")
P("|---|---|---|---|")
wins = [(1e3, 1e5), (1e5, 1e7)]
Ts = Z[:300]
res = {}
for name, R in list(worlds.items()) + [("zêta sans le terme propre", None)]:
    for (a, b) in wins:
        m = (xf >= a) & (xf <= b)
        Lm, xm = L[m], xf[m]
        Js = []
        for t in Ts:
            ch = member_channel(t, xm)
            Rm = worlds["zêta (reste exact de psi)"][m] - ch if R is None else R[m]
            Js.append(np.sum(Lm ** 2 * ch * Rm / xm) * dU)
        Js = np.array(Js)
        res[(name, a)] = Js
        P(f"| {name} | [{a:.0e}, {b:.0e}] | {np.mean(Js > 0):.3f} | {abs(Js.mean()) / Js.std():.2f} |")
P()
selfpart = []
for t in Ts[:50]:
    m = (xf >= 1e5) & (xf <= 1e7)
    ch = member_channel(t, xf[m])
    selfpart.append(np.sum(L[m] ** 2 * ch * ch / xf[m]) * dU)
P(f"Terme propre seul (le membre de zêta lu contre lui-même, fenêtre haute) : toujours > 0, moyenne {np.mean(selfpart):.1f}.")
P()

# ---------- C ----------
P("## C. Raffinement : courbure verticale bornée, courbure radiale non bornée")
P()
P("| eps (= d² ou h²) | X | max courbure radiale sur [2, X] | min courbure verticale sur [2, X] |")
P("|---|---|---|---|")
for e in (0.1, 0.01, 0.001):
    for Xh in (1e3, 1e7, 1e30, 1e300):
        lx = np.linspace(np.log(2), np.log(Xh), 200_000)
        P(f"| {e * e:.0e} | {Xh:.0e} | {np.max(2 * (np.cosh(e * lx) - 1)):.3e} | {np.min(2 * (np.cos(e * lx) - 1)):.3f} |")
P()
P(f"Durée : {time.time() - t0:.1f} s")
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(out))
