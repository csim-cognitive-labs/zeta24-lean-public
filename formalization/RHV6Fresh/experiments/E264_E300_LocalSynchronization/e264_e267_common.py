#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Noyau commun E264–E267 : synchronisation locale des 300 zéros sur les écarts premiers (2026-10-14).

Conventions (identiques à E220 / E204 pour le canal J, à la définition Lean `smoothedRemainder` pour le canal ψ) :
  * zéros : experiments/data/odlyzko_zeros1_first5000.txt (Odlyzko, ~9 décimales). Statuts :
      - j = 1..3   : ON démontrés dans Lean (coupures 15 / 22 / 28) ;
      - j = 1..300 : ON et exhaustifs, certifiés HORS Lean (Arb, E174) ;
      - j = 301..5000 : numériques publiés (référence de troncature seulement).
  * canal J : rho = 1/2 + i T, Ei principal Ei(z) = -E1(-z) + i pi sgn(Im z) ; contribution LOCALE à l'écart [p, q] :
      C_{j,n} = -2 Re[Ei(rho log q) - Ei(rho log p)]  (= -2 Re int_p^q x^{rho-1}/log x dx), conjugué regroupé, m = 1.
    cible Delta J0_n = 1 + sum_{q^k in ]p,q[, k>=2} 1/k (milieu des sauts) ; fond Delta li_n ; correctif analytique exact
    des zéros triviaux R_n = -int_p^q dt/(t(t^2-1) log t) (différence de F = li - log 2 + int_x^inf ...).
    reconstruction partielle S_n^(N) = Delta li_n + sum_{j<=N} C_{j,n} + R_n ; E_n^(N) = Delta J0_n - S_n^(N) = reste de
    troncature (zéros omis), ordre des hauteurs croissantes (convergence conditionnelle).
  * canal psi lissé (loi par écart DÉMONTRÉE dans Lean, `prime_gap_synchronization`) :
      Cpsi_{j,n} = 2 Re[ -(1/(rho+1)) (q^rho - p^rho)/rho ] ;
      Rpsi(x) = sum_{n<x} Lambda(n)(1 - n/x) - [x/2 - log 2pi + (zeta'/zeta)(-1)/x - sum_{k>=1} x^{-2k}/(2k(2k-1))]
      (fond = `smoothedZeroBackground` de rhv3_lean : x/2 - logDeriv zeta 0 + logDeriv zeta (-1) / x + termes triviaux ;
       E244 omettait le terme 1,985/x : il est repris ici car la loi Lean le contient).
Aucun fichier Lean touché. Observations numériques ; aucune borne ; aucun zéro synthétique.
"""
import os, json, math, time
import numpy as np
import mpmath as mp
from scipy.special import exp1
from scipy.integrate import quad
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, ".."))
DATA = os.path.join(HERE, "data")
FIG = os.path.join(HERE, "figures")
ZEROS_FILE = os.path.join(ROOT, "data", "odlyzko_zeros1_first5000.txt")
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4"]
GREY = "#777777"
plt.rcParams.update({"font.size": 9, "axes.grid": True, "grid.alpha": 0.25, "grid.linewidth": 0.4,
                     "axes.spines.top": False, "axes.spines.right": False, "legend.frameon": False,
                     "lines.linewidth": 0.9, "savefig.dpi": 200})

TS = np.loadtxt(ZEROS_FILE)
assert len(TS) == 5000
RHO = 0.5 + 1j * TS
NZ_MAT = 300          # zéros de la matrice
NGAP = 5000           # écarts p_1..p_5001
N_LIST = [1, 2, 3, 5, 10, 20, 50, 100, 200, 300]
LOG2PI = math.log(2 * math.pi)
mp.mp.dps = 30
ZP_M1 = float(mp.diff(mp.zeta, -1) / mp.zeta(-1))     # (zeta'/zeta)(-1) = 1.98505...


def savefig(fig, name):
    fig.savefig(os.path.join(FIG, name + ".png"), bbox_inches="tight")
    fig.savefig(os.path.join(FIG, name + ".svg"), bbox_inches="tight")
    plt.close(fig)


def ei(z):
    """Ei principal, Im z != 0 (identique à E204/E220)."""
    return -exp1(-z) + 1j * np.pi * np.sign(np.imag(z))


def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


# ------------------------------------------------------------------ premiers, écarts, cibles
PR = sieve(60000)
P = PR[:NGAP + 1].astype(float)             # p_1 .. p_{5001}
PA, PB = P[:-1], P[1:]
G = PB - PA
LA, LB = np.log(PA), np.log(PB)
XMAX = int(PB[-1]) + 1
# puissances de premiers q^k (k>=2) <= XMAX, poids 1/k
PP = []
for p in PR[PR <= int(XMAX ** 0.5) + 1].tolist():
    q, k = p * p, 2
    while q <= XMAX:
        PP.append((q, 1.0 / k)); q *= p; k += 1
PP.sort()
PPq = np.array([a for a, _ in PP], float); PPw = np.array([w for _, w in PP])
CW = np.concatenate([[0.0], np.cumsum(PPw)])


def J0(x, conv="milieu"):
    """J0(x) = sum_{q^k <= x} 1/k ; conv : 'milieu' (demi-saut), 'gauche' (q^k < x), 'droite' (q^k <= x)."""
    x = np.atleast_1d(np.asarray(x, float))
    i = np.searchsorted(PR, x, side="left"); hitp = (i < len(PR)) & (PR[np.minimum(i, len(PR) - 1)] == x)
    npr = i.astype(float)
    j = np.searchsorted(PPq, x, side="left"); hitq = (j < len(PPq)) & (PPq[np.minimum(j, len(PPq) - 1)] == x)
    v = npr + CW[j]
    jump = np.where(hitp, 1.0, 0.0) + np.where(hitq, PPw[np.minimum(j, len(PPq) - 1)], 0.0)
    f = {"milieu": 0.5, "gauche": 0.0, "droite": 1.0}[conv]
    return v + f * jump


# Delta J0 par écart (milieu des sauts) = 1 + puissances strictement intérieures
def delta_J0():
    out = np.ones(NGAP)
    j0 = np.searchsorted(PPq, PA, side="right"); j1 = np.searchsorted(PPq, PB, side="left")
    out += CW[j1] - CW[j0]
    return out


def li_vec(x):
    return np.array([float(mp.li(v)) for v in np.atleast_1d(x)])


def tail_integrand(t):
    return 1.0 / (t * (t * t - 1.0) * math.log(t))


def R_trivial():
    """R_n = -int_{p}^{q} dt/(t(t^2-1) log t) (correctif exact des zéros triviaux, canal J)."""
    return -np.array([quad(tail_integrand, a, b, epsabs=1e-14, epsrel=1e-13)[0] for a, b in zip(PA, PB)])


def F_point(x):
    """F(x) = li(x) - log 2 + int_x^inf dt/(t(t^2-1) log t)."""
    return np.array([float(mp.li(v) - mp.log(2) + mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [v, mp.inf]))
                     for v in np.atleast_1d(x)])


# ------------------------------------------------------------------ canal J : matrice et sommes
def CJ_block(rho_blk, la=LA, lb=LB):
    """C_{j,n} = -2 Re[Ei(rho log q) - Ei(rho log p)], rho_blk vecteur, la/lb vecteurs."""
    r = rho_blk[:, None]
    return -2.0 * np.real(ei(r * lb[None, :]) - ei(r * la[None, :]))


def CJ_sum_all(nz=5000, la=LA, lb=LB, blk=200):
    out = np.zeros(len(la))
    for k in range(0, nz, blk):
        out += CJ_block(RHO[k:k + blk], la, lb).sum(axis=0)
    return out


def bJ_point(x, nz):
    """sum_{j<=nz} -2 Re Ei(rho_j log x) (valeur ponctuelle, pour le test de convention)."""
    u = np.log(np.atleast_1d(np.asarray(x, float)))
    out = np.zeros(len(u))
    for k in range(0, nz, 250):
        out += -2 * np.real(ei(RHO[k:k + 250][:, None] * u[None, :])).sum(axis=0)
    return out


# ------------------------------------------------------------------ canal psi lissé (convention Lean)
def CPSI_block(rho_blk, la=LA, lb=LB):
    r = rho_blk[:, None]
    gap = (np.exp(r * lb[None, :]) - np.exp(r * la[None, :])) / r
    return 2.0 * np.real(-gap / (r + 1.0))


def CPSI_sum_all(nz=5000, la=LA, lb=LB, blk=500):
    out = np.zeros(len(la))
    for k in range(0, nz, blk):
        out += CPSI_block(RHO[k:k + blk], la, lb).sum(axis=0)
    return out


def R_psi_points(xs):
    """Rpsi(x) aux entiers x : sum_{n<x} Lambda(n)(1-n/x) - fond Lean."""
    N = int(max(xs)) + 1
    Lam = np.zeros(N + 1)
    for p in PR[PR <= N]:
        q = p
        while q <= N:
            Lam[q] = math.log(p); q *= p
    nn = np.arange(N + 1)
    cL, cnL = np.cumsum(Lam), np.cumsum(nn * Lam)
    xs = np.asarray(xs, int)
    psi1 = xs * cL[xs] - cnL[xs]
    x = xs.astype(float); u = 1 / x
    triv = u * np.arctanh(u) + 0.5 * np.log(1 - u * u)      # = sum_{k>=1} x^{-2k}/(2k(2k-1))
    return psi1 / x - (x / 2 - LOG2PI + ZP_M1 / x) + triv


def contacts_in_gap(T, la, lb):
    """Contacts ON C_k = exp((arctan 2T + k pi)/T) strictement dans ]p, q[ : (nombre, k_min, k_max)."""
    a = math.atan(2 * T)
    kmin = np.floor((T * la - a) / math.pi) + 1
    kmax = np.ceil((T * lb - a) / math.pi) - 1
    cnt = np.maximum(0, kmax - kmin + 1).astype(int)
    return cnt, kmin.astype(int), kmax.astype(int)


def envelope_J(T, pa, g):
    """Enveloppe au premier ordre de C_{j,n} : module du terme principal (1/log x gelé en p) :
    env = (2/log p) |q^rho - p^rho| / |rho|, de sorte que C/env ≈ cos(phase) ∈ [-1, 1].
    Deux régimes : T g/p << 1 : env ≈ 2 g p^{-1/2}/log p (indépendant de T) ; T g/p >> 1 : env ≈ 2 p^{1/2}(1+√(q/p))/(|rho| log p)."""
    r = 0.5 + 1j * T
    return 2.0 * np.abs(np.exp(r * np.log(pa + g)) - np.exp(r * np.log(pa))) / (abs(r) * np.log(pa))


def dump_json(obj, path):
    with open(path, "w", encoding="utf-8") as f:
        json.dump(obj, f, ensure_ascii=False, indent=2, default=float)
