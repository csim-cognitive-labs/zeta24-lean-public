#!/usr/bin/env python3
"""E153 — audit Landau, canal réel, Li → J/π (auteur, 2026-10-02).

Corrections de l'audit de l'auteur sur E150/E152, appliquées ici :
  * la route compilée est Λ → reste lissé de ψ → θ → β → D ; Li n'y figure pas. Le panneau C ajoute la lecture
    Li → J/π → reste de comptage, séparément, sans la confondre avec la route compilée ;
  * tout est écrit en réel : un couple conjugué (ρ, ρ̄) contribue au reste lissé par
        −2·a·x^β·cos(T log x − φ),   a = 1/(√(β²+T²)·√((β+1)²+T²)),   φ = arctan(T/β) + arctan(T/(β+1)),
    forme réelle exacte du coefficient −m/(ρ(ρ+1)) de la formule explicite lissée (m = 1) ; aucune unité imaginaire ;
  * E153 est un AUDIT de ce que Λ ≥ 0 donne sur l'exposant du reste après soustraction du fond.

Objets : premiers ≤ 10⁷, poids exacts, 300 hauteurs publiées d'Odlyzko.
  ζ   : A(x) = Σ_{n<x} Λ(n)(1 − n/x) − [x/2 − log 2π + (ζ'/ζ)(−1)/x − Σ_k x^{−2k}/(2k(2k−1))]   (objet compilé).
  W_δ : ζ(s−δ)ζ(s+δ) ; poids Λ(n)(n^δ + n^{−δ}) ; fond lissé : résidus en 1 ± δ, 0, −1 et zéros triviaux −2k ± δ ;
        membres ρ ± δ aux mêmes hauteurs.
Panneaux :
  A. Canal réel : écart entre A(x) (premiers seuls) et la somme réelle des 300 couples ; même chose dans W_δ.
  B. Audit Landau : positivité (plancher A ≥ −fond), signes de A après soustraction, enveloppes A/√x par décade,
     exposant mesuré ; balayage δ : mondes à poids positifs, ζ(σ) ≠ 0 sur l'axe réel, exposant 1/2 + δ.
  C. Li → J/π : erreurs π − Li, J − Li, π − R en unités √x/log x ; monde témoin J_W − [Li(x^{1+δ}) + Li(x^{1−δ})].
"""
import math, os, time
import numpy as np
import mpmath as mp

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e153_landau_audit_real_channel_li_output.md")
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()])
assert len(T) == 300
XMAX = 10 ** 7
DELTA = 0.1
mp.mp.dps = 30
out = []
P = out.append

# ---------- arithmétique exacte ----------
s = np.ones(XMAX + 1, dtype=bool); s[:2] = False
for i in range(2, int(XMAX ** .5) + 1):
    if s[i]: s[i * i::i] = False
PR = np.nonzero(s)[0]
PICUM = np.cumsum(s)  # π(n)
del s
ev, lw, kk = [], [], []
for p in PR[PR <= int(XMAX ** .5) + 1]:
    q, k = int(p) * int(p), 2
    while q <= XMAX: ev.append(q); lw.append(math.log(p)); kk.append(k); q *= int(p); k += 1
EV = np.concatenate([PR.astype(np.float64), np.array(ev, dtype=np.float64)])
LW = np.concatenate([np.log(PR.astype(np.float64)), np.array(lw)])
KK = np.concatenate([np.ones(len(PR)), np.array(kk, dtype=np.float64)])
o = np.argsort(EV); EV, LW, KK = EV[o], LW[o], KK[o]


def make_smoothed(weights):
    c0, c1 = np.cumsum(weights), np.cumsum(weights * EV)

    def S(x):  # Σ_{n<x} w(n)(1 − n/x)
        i = np.searchsorted(EV, x, side="left")  # n < x strictement
        a = np.where(i > 0, c0[np.maximum(i - 1, 0)], 0.0)
        b = np.where(i > 0, c1[np.maximum(i - 1, 0)], 0.0)
        return a - b / x
    return S


def nld(s):  # (ζ'/ζ)(s)
    return mp.diff(mp.zeta, s) / mp.zeta(s)


S_Z = make_smoothed(LW)
c_m1 = float(nld(-1))


def bg_Z(x):
    v = x / 2 - math.log(2 * math.pi) + c_m1 / x
    for k in range(1, 40):
        v = v - x ** (-2.0 * k) / (2 * k * (2 * k - 1))
    return v


def world_W(d):
    W = LW * (EV ** d + EV ** (-d))
    S = make_smoothed(W)
    c0 = float(-(nld(d) + nld(-d)))                 # résidu en s = 0 de −F'/F · x^s/(s(s+1))
    cm1 = float(nld(-1 - d) + nld(-1 + d))         # résidu en s = −1 : (F'/F)(−1)/x

    def bg(x):
        v = x ** (1 + d) / ((1 + d) * (2 + d)) + x ** (1 - d) / ((1 - d) * (2 - d)) + c0 + cm1 / x
        for k in range(1, 40):
            for t in (-2 * k + d, -2 * k - d):
                v = v - x ** t / (t * (t + 1))
        return v
    return S, bg


def real_channel(x, betas):  # Σ_n −2 a_n x^β cos(T_n log x − φ_n), forme réelle
    u = np.log(x)
    acc = np.zeros_like(u)
    for b in betas:
        a = 1 / (np.sqrt(b * b + T * T) * np.sqrt((b + 1) ** 2 + T * T))
        ph = np.arctan(T / b) + np.arctan(T / (b + 1))
        for k in range(0, len(T), 25):
            acc -= (2 * a[k:k + 25, None] * np.exp(b * u)[None, :]
                    * np.cos(T[k:k + 25, None] * u[None, :] - ph[k:k + 25, None])).sum(0)
    return acc


def tail_bound(betas, X):  # Σ_{n>300} 2 a_n X^β, avec N(T) ≈ (T/2π) log(T/2πe), a ≈ 1/T²
    Tn = T[-1]
    return sum(2 * X ** b * (math.log(Tn / (2 * math.pi)) / (2 * math.pi * Tn)) for b in betas)


# grille générique (évite les entiers)
X = np.exp(np.linspace(math.log(10.0), math.log(XMAX - 1), 200001)) * (1 + 1e-9 * math.pi)

P("# E153 — audit Landau, canal réel, Li → J/π\n")
P(f"Premiers ≤ {XMAX:.0e}, 300 hauteurs d'Odlyzko, δ = {DELTA}. Script : `e153_landau_audit_real_channel_li.py`.\n")
P("Route compilée : Λ → reste lissé de ψ → θ → β → D. Li n'y figure pas ; il est lu séparément au panneau C.\n")

# ---------- A ----------
P("## A. Canal réel : premiers seuls contre 300 couples conjugués (cosinus réels)\n")
A_Z = S_Z(X) - bg_Z(X)
R_Z = real_channel(X, [0.5])
SW, bgW = world_W(DELTA)
A_W = SW(X) - bgW(X)
R_W = real_channel(X, [0.5 + DELTA, 0.5 - DELTA])
P("| monde | max\\|A\\|/x^{θ_w} | max\\|A − Σ₃₀₀\\|/x^{θ_w} | queue Σ_{n>300} 2a_n (borne) | rapport écart/queue |")
P("|---|---|---|---|---|")
for name, A, R, bet in (("ζ", A_Z, R_Z, [0.5]), (f"W_{DELTA}", A_W, R_W, [0.5 + DELTA, 0.5 - DELTA])):
    tw = max(bet)
    sc = X ** tw
    e = np.max(np.abs(A - R) / sc)
    tb = tail_bound([tw], 1.0) * (len(bet))
    P(f"| {name} | {np.max(np.abs(A) / sc):.4e} | {e:.3e} | {tb:.3e} | {e / tb:.2f} |")
P("\nLe reste lissé, calculé avec les seuls premiers, coïncide avec la somme réelle des 300 couples à la queue près "
  "(rapport ≤ 1) : la forme réelle −2a·x^β·cos(T log x − φ) est le canal exact, dans les deux mondes.\n")

# ---------- B ----------
P("## B. Audit Landau : ce que Λ ≥ 0 donne après soustraction du fond\n")
floor = (A_Z + bg_Z(X)) / X
P(f"* Positivité : (A + fond)/x = somme lissée/x ∈ [{floor.min():.4f}, {floor.max():.4f}] ≥ 0 ; le plancher qu'elle "
  f"donne est A ≥ −fond ≈ −x/2 (exposant 1, compilé : `smoothedRemainder_linear_growth`).")
sg = np.sign(A_Z); nchg = int(np.sum(sg[1:] != sg[:-1]))
P(f"* Après soustraction : A change de signe {nchg} fois sur la grille ; min A/√x = {np.min(A_Z / np.sqrt(X)):+.4f}, "
  f"max A/√x = {np.max(A_Z / np.sqrt(X)):+.4f}. Le reste n'a plus de signe : la positivité de Λ n'y passe pas.")
P(f"* Écart réel au plancher : max|A|/x = {np.max(np.abs(A_Z) / X):.2e} à x ≥ 10³ : "
  f"{np.max(np.abs(A_Z[X > 1e3]) / X[X > 1e3]):.2e} contre 1/2 pour le plancher.\n")
P("Enveloppes par décade, A/x^{1/2} (côté haut, côté bas) :\n")
P("| décade | ζ : sup | ζ : −inf | W : sup | W : −inf |")
P("|---|---|---|---|---|")
for k in range(1, 7):
    m = (X >= 10 ** k) & (X < 10 ** (k + 1))
    z, w = A_Z[m] / np.sqrt(X[m]), A_W[m] / np.sqrt(X[m])
    P(f"| 10^{k}–10^{k + 1} | {z.max():.4f} | {-z.min():.4f} | {w.max():.4f} | {-w.min():.4f} |")


def theta_hat(A):
    lm, lx = [], []
    for k in range(2, 7):
        m = (X >= 10 ** k) & (X < 10 ** (k + 1))
        j = np.argmax(np.abs(A[m])); lm.append(math.log(abs(A[m][j]))); lx.append(math.log(X[m][j]))
    return np.polyfit(lx, lm, 1)[0]


P(f"\nExposant mesuré (pente des maxima par décade, 10²–10⁷) : ζ {theta_hat(A_Z):.4f} ; W_{DELTA} {theta_hat(A_W):.4f}.\n")
P("Balayage des mondes témoins : mêmes premiers, poids positifs ≥ 2Λ(n) (`shiftedWorld_weight_ge`), F(σ) ≠ 0 sur "
  "l'axe réel ]1/2, 1[ hors pôles (hypothèse du théorème de Landau satisfaite), exposant mesuré :\n")
P("| δ | min poids/Λ | min \\|ζ(σ ∓ δ)\\|, σ ∈ ]1/2,1[ (> 0 : aucun zéro réel) | exposant mesuré | 1/2 + δ |")
P("|---|---|---|---|---|")
for d in (0.0, 0.05, 0.1, 0.2, 0.3, 0.4):
    if d == 0.0:
        A, wmin = A_Z, 1.0
        sig = min(abs(float(mp.zeta(sv))) for sv in np.linspace(0.51, 0.99, 25))
    else:
        S, bg = world_W(d)
        A = S(X) - bg(X)
        wmin = float(np.min(EV ** d + EV ** (-d)))
        sig = min(min(abs(float(mp.zeta(sv - d))), abs(float(mp.zeta(sv + d))))
                  for sv in np.linspace(0.5101, 0.9899, 25))
    P(f"| {d} | {wmin:.4f} | {sig:.3f} | {theta_hat(A):.4f} | {0.5 + d:.2f} |")
P("\n(δ = 0 : ζ elle-même, poids Λ ; le monde δ = 0 de la famille est ζ², poids 2Λ.)")
P("\nLecture : à poids positifs, mêmes premiers, axe réel sans zéro, l'exposant parcourt [1/2, 1[ avec δ. "
  "Ni la positivité ni l'hypothèse de Landau ne sélectionnent 1/2 ; le théorème de Landau convertit une borne "
  "d'un seul côté en bande (classique, non compilé), il ne fournit pas l'exposant. Ce qui sépare : la taille exacte "
  "du poids, poids/Λ = 2 ⟺ δ = 0 (`shiftedWorld_weight_eq_iff`).\n")

# ---------- C ----------
P("## C. Li → J/π → reste de comptage (lecture macroscopique, hors route compilée)\n")
P("J(x) = Σ_k π(x^{1/k})/k ; R = fonction de Riemann ; unité u(x) = √x/log x. Monde témoin : "
  "J_W(x) = Σ_{p^k ≤ x} (p^{kδ} + p^{−kδ})/k, fond Li(x^{1+δ}) + Li(x^{1−δ}).\n")
cumJW = np.cumsum((EV ** DELTA + EV ** (-DELTA)) / KK)


def pi_(x): return int(PICUM[int(x)])


def J(x):
    v, k = 0.0, 1
    while x ** (1 / k) >= 2: v += pi_(x ** (1 / k)) / k; k += 1
    return v


P("| x | π − Li | (π − Li)/u | (J − Li)/u | (π − R)/u | (J − Li)/Li | W : (J_W − fond)/u | W : relatif |")
P("|---|---|---|---|---|---|---|---|")
for k in range(3, 8):
    x = 10.0 ** k - 0.5
    li = float(mp.li(x)); u = math.sqrt(x) / math.log(x)
    pi = pi_(x); jj = J(x); R = float(mp.riemannr(x))
    i = np.searchsorted(EV, x, side="right")
    jw = cumJW[i - 1]
    fw = float(mp.li(x ** (1 + DELTA)) + mp.li(x ** (1 - DELTA)))
    P(f"| 10^{k} | {pi - li:+.1f} | {(pi - li) / u:+.3f} | {(jj - li) / u:+.3f} | {(pi - R) / u:+.3f} | "
      f"{(jj - li) / li:+.1e} | {(jw - fw) / u:+.2f} | {(jw - fw) / fw:+.1e} |")
P("\nLecture : en relatif, le fond Li capte tout dans les deux mondes (10⁻⁴ et moins). Rapporté à √x/log x, le reste "
  "de comptage de ζ reste borné (π − Li porte le biais −½ Li(√x) que J retire ; R le retire aussi) ; celui du "
  "témoin est plusieurs fois plus grand à 10⁶–10⁷ ; son enveloppe x^δ n'est pas fixée par cinq points oscillants "
  "(elle l'est au panneau B sur le reste lissé). Le fond donne l'échelle ; le raffinement à l'échelle √x/log x est la même question "
  "d'exposant que le reste lissé, avec des facteurs logarithmiques en plus (non lissé).\n")

P("## Verdict\n")
P("* Canal réel exact : le reste lissé lu sur les premiers est la somme des cosinus réels −2a·x^β·cos(T log x − φ) "
  "à la queue près, dans ζ et dans W_δ.")
P("* Audit Landau : Λ ≥ 0 donne l'exposant 1 et rien de plus (compilé). La soustraction du fond retire le signe. "
  "Les mondes témoins ont la positivité, l'axe réel sans zéro et des exposants 1/2 + δ couvrant [1/2, 1[ : aucune "
  "propriété de signe ne peut porter θ* = 1/2. Seule la taille exacte du poids sépare.")
P("* Li : lecture macroscopique ; le raffinement est la même question d'exposant.\n")
P(f"Durée : {time.time() - t0:.0f} s.")
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(out))
