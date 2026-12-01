#!/usr/bin/env python3
"""Module commun E330 / E331 : résultante oscillatoire des N premiers zéros et canal de comptage J.

Égalité centrale (démontrée analytiquement, voir README §B, et compilée dans
`RHV6Fresh/Terminal/OscillationResultant.lean`) :

    b_j(x) = -2 Re Ei(rho_j log x),   d/dx Ei(rho log x) = x^(rho-1)/log x,
    rho_j = 1/2 + i T_j  ==>  dS_N/dx = -2/(sqrt(x) log x) * Re Q_N(log x),   Q_N(u) = sum_j exp(i T_j u),
    S_N(x) = S_N(x0) - 2 ∫_{x0}^{x} A_N(log t) cos Phi_N(log t) / (sqrt(t) log t) dt
           = S_N(x0) - 2 ∫_{log x0}^{log x} exp(v/2) Re Q_N(v) / v dv.

Méthode 1 : somme directe des Ei (scipy complexe ; mpmath aux points de contrôle).
Méthode 2 : résultante complexe -> amplitude-phase -> quadrature (Gauss-Legendre composite, plusieurs résolutions ;
mpmath.quad aux points de contrôle). La seule donnée commune aux deux méthodes est la constante S_N(x0), fixée par
les Ei en x0 (jamais ajustée sur la courbe des premiers).

Conventions : F(x) = li(x) - log 2 + sum_k E1(2k log x) ; J0, pi0 au demi-saut ; Möbius comme E205/E329
(termes x^(1/m) >= 2). Hauteurs : mpmath.zetazero (30 chiffres) pour N <= 10 ; Odlyzko pour N > 10.
Aucun zéro fabriqué, aucune normalisation dans les mesures (les amplitudes sont celles des formules exactes).
"""
from pathlib import Path
import json, math, sys
import numpy as np
import mpmath as mp
from scipy.special import expi, exp1

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ODLYZKO = np.array([float(l.split()[0]) for l in (ROOT / "data/odlyzko_zeros1_first5000.txt").read_text().split("\n") if l.strip()])


def zeros(N):
    """Hauteurs des N premiers zéros. N <= 10 : mpmath.zetazero à 30 chiffres (indépendant d'Odlyzko)."""
    if N <= 10:
        mp.mp.dps = 30
        return np.array([float(mp.im(mp.zetazero(n))) for n in range(1, N + 1)])
    return ODLYZKO[:N].copy()


# ------------------------------------------------------------------ arithmétique (premiers seuls)
def sieve(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for p in range(2, math.isqrt(n) + 1):
        if s[p]: s[p * p::p] = False
    return np.flatnonzero(s)


def mobius(n):
    k, d = 0, 2
    while d * d <= n:
        if n % d == 0:
            n //= d; k += 1
            if n % d == 0: return 0
        d += 1
    return -1 if (k + (n > 1)) % 2 else 1


def counts(P, x):
    """pi0(x), J0(x) au demi-saut, depuis la liste des premiers P (crible)."""
    x = np.asarray(x, float); xmax = float(x.max())
    pw, wt = [], []
    for p in P:
        z, k = int(p), 1
        while z <= xmax:
            pw.append(z); wt.append(1.0 / k); z *= int(p); k += 1
    o = np.argsort(pw); pw = np.array(pw, float)[o]; wt = np.array(wt)[o]; cw = np.r_[0, np.cumsum(wt)]
    Pf = np.asarray(P, float)
    lo_p, hi_p = np.searchsorted(Pf, x, "left"), np.searchsorted(Pf, x, "right")
    lo, hi = np.searchsorted(pw, x, "left"), np.searchsorted(pw, x, "right")
    return 0.5 * (lo_p + hi_p), cw[lo] + 0.5 * (cw[hi] - cw[lo])


# ------------------------------------------------------------------ fond et contributions (méthode 1)
def corr_term(u):
    u = np.atleast_1d(u)
    return -np.log(2) + np.sum(exp1(2 * np.arange(1, 60)[:, None] * u[None, :]), axis=0)


def Fbg(x):
    u = np.log(np.atleast_1d(x)); return expi(u) + corr_term(u)


def b_ei(T, x, chunk=400):
    """Méthode 1 : b_j(x) = -2 Re Ei(rho_j log x), tableau (len(T), len(x)). Branche principale, Im(rho log x) > 0."""
    T = np.asarray(T, float); x = np.atleast_1d(np.asarray(x, float)); L = np.log(x)
    out = np.empty((len(T), len(x)))
    for i in range(0, len(T), chunk):
        out[i:i + chunk] = -2 * np.real(expi((0.5 + 1j * T[i:i + chunk])[:, None] * L[None, :]))
    return out


def S_ei(T, x, chunk=400):
    """Somme S_N par la méthode 1, sans stocker la matrice complète."""
    T = np.asarray(T, float); x = np.atleast_1d(np.asarray(x, float)); L = np.log(x); s = np.zeros(len(x))
    for i in range(0, len(T), chunk):
        s += np.sum(-2 * np.real(expi((0.5 + 1j * T[i:i + chunk])[:, None] * L[None, :])), axis=0)
    return s


def b_ei_mp(T, x, dps=30):
    mp.mp.dps = dps
    return [float(-2 * mp.re(mp.ei(mp.mpc(0.5, t) * mp.log(x)))) for t in T]


def mobius_channel(T, x):
    x = np.asarray(x, float); M = int(np.floor(np.log(x.max()) / np.log(2)))
    B = np.zeros_like(x); a = np.zeros(len(x))
    for m in range(1, M + 1):
        c = mobius(m)
        if not c: continue
        msk = x >= 2.0 ** m; y = x[msk] ** (1.0 / m)
        B[msk] += c / m * Fbg(y)
        a[msk] += c / m * S_ei(T, y)
    return B, a


# ------------------------------------------------------------------ résultante (méthode 2)
def Q(T, u):
    """Q_N(u) = sum_j exp(i T_j u)."""
    u = np.atleast_1d(u)
    return np.exp(1j * np.outer(u, T)).sum(1)


def Qprime(T, u):
    u = np.atleast_1d(u)
    return (1j * np.asarray(T)[None, :] * np.exp(1j * np.outer(u, T))).sum(1)


def inst_frequency(T, u):
    """omega(u) = Im(Q'/Q) = Im(Q' conj Q)/|Q|^2 ; indéfinie où Q = 0."""
    q, dq = Q(T, u), Qprime(T, u)
    A2 = np.abs(q) ** 2
    with np.errstate(divide="ignore", invalid="ignore"):
        w = np.imag(dq * np.conj(q)) / A2
    return w, np.sqrt(A2)


def gl_nodes(order):
    xg, wg = np.polynomial.legendre.leggauss(order); return xg, wg


def integrand(T, v):
    """-2 exp(v/2) Re Q_N(v) / v : dS/du, construit depuis la seule résultante (amplitude A cos Phi)."""
    q = Q(T, v)
    return -2 * np.exp(v / 2) * np.abs(q) * np.cos(np.angle(q)) / v


def S_resultant(T, x, x0, S0, order=8, panel=None):
    """Méthode 2 : S_N(x) = S0 - 2 ∫ exp(v/2) Re Q(v)/v dv, Gauss-Legendre composite cumulé ; x trié croissant."""
    T = np.asarray(T, float); x = np.atleast_1d(np.asarray(x, float)); u = np.log(x); u0 = math.log(x0)
    h = panel if panel is not None else min(0.25, math.pi / (6 * T.max()))
    xg, wg = gl_nodes(order)
    edges = np.arange(u0, u.max() + h, h)
    a, b = edges[:-1], edges[1:]
    mid, half = 0.5 * (a + b), 0.5 * (b - a)
    nodes = (mid[:, None] + half[:, None] * xg[None, :]).ravel()
    vals = np.zeros(len(nodes))
    for i in range(0, len(nodes), 200000):
        vals[i:i + 200000] = integrand(T, nodes[i:i + 200000])
    panels = (vals.reshape(len(a), order) * wg[None, :]).sum(1) * half
    cum = np.r_[0.0, np.cumsum(panels)]
    k = np.clip(np.searchsorted(edges, u, "right") - 1, 0, len(a) - 1)
    lo = edges[k]; hh = 0.5 * (u - lo); mm = 0.5 * (u + lo)
    part_nodes = (mm[:, None] + hh[:, None] * xg[None, :]).ravel()
    pv = np.zeros(len(part_nodes))
    for i in range(0, len(part_nodes), 200000):
        pv[i:i + 200000] = integrand(T, part_nodes[i:i + 200000])
    part = (pv.reshape(len(u), order) * wg[None, :]).sum(1) * hh
    return S0 + cum[k] + part


def S_resultant_mp(T, x, x0, S0, dps=30):
    """Méthode 2 en précision étendue (mpmath.quad), intervalles coupés aux demi-périodes de la plus haute fréquence."""
    mp.mp.dps = dps
    Tm = [mp.mpf(t) for t in T]
    f = lambda v: -2 * mp.exp(v / 2) * sum(mp.cos(t * v) for t in Tm) / v
    u0, u1 = mp.log(x0), mp.log(x)
    n = max(2, int((u1 - u0) * max(T) / mp.pi) + 1)
    pts = [u0 + (u1 - u0) * k / n for k in range(n + 1)]
    return float(S0 + mp.quad(f, pts))


def to_json(o):
    if isinstance(o, dict): return {str(k): to_json(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [to_json(v) for v in o]
    if isinstance(o, (np.floating,)): return float(o)
    if isinstance(o, (np.integer,)): return int(o)
    if isinstance(o, np.ndarray): return to_json(o.tolist())
    if isinstance(o, float) and not math.isfinite(o): return None
    return o
