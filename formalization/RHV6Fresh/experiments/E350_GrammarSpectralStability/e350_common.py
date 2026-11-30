#!/usr/bin/env python3
"""E350 — socle commun (premiers seuls). Aucun zéro publié n'est lu ici.

Canal lissé compilé en Lean : R(x) = Σ_{n<x} Λ(n)(1 − n/x) − x/2 + log 2π − ζ'(−1)/ζ(−1)/x − termes triviaux
(exact pour tout x > 1). Monde témoin ζ(s−δ)ζ(s+δ) : poids Λ(n)(n^δ + n^{−δ}), fond adapté, δ = 0,1.

Normalisation analytique explicite (jamais une modification du signal) : g(u) = R(e^u)·e^{−u/2}.
Pour un mode ρ = β + iT du canal lissé, −2 Re(x^ρ/(ρ(ρ+1)))·x^{−1/2} = (2/|ρ(ρ+1)|) e^{(β−1/2)u} cos(Tu − φ_s),
φ_s = arg ρ(ρ+1) + π.  La projection P_T(U,L) = ∫_U^{U+L} g(u) e^{−iTu} du, discrétisée aux extrémités des écarts
premiers (quadrature des trapèzes en u, Δu = log(p_{k+1}/p_k)).
"""
import math, time
import numpy as np
import mpmath as mp

LD = np.longdouble
DELTA = 0.1


def sieve(xmax):
    sv = np.ones(xmax + 1, dtype=bool); sv[:2] = False
    for i in range(2, int(xmax ** 0.5) + 1):
        if sv[i]:
            sv[i * i::i] = False
    return np.nonzero(sv)[0]


class Channels:
    """Reste lissé exact de zêta et du témoin, pour tout x ≤ PMAX + 1."""
    def __init__(self, ngaps):
        xmax = max(80000, int(ngaps * 14))
        primes_all = sieve(xmax)
        assert len(primes_all) > ngaps + 2, (len(primes_all), ngaps)
        self.primes = primes_all[: ngaps + 1]
        PMAX = int(self.primes[-1]); self.pmax = PMAX
        lam = np.zeros(PMAX + 2)
        pa = primes_all[primes_all <= PMAX + 1]
        lam[pa] = np.log(pa)
        for p in primes_all[primes_all <= int((PMAX + 1) ** 0.5)]:
            q = int(p) * int(p)
            while q <= PMAX + 1:
                lam[q] = math.log(p); q *= int(p)
        self.lam = lam
        mm = np.arange(PMAX + 2, dtype=np.float64)
        mp.mp.dps = 20
        c_zm1 = float(mp.zeta(-1, derivative=1) / mp.zeta(-1))
        d = DELTA
        F0 = float(-mp.zeta(-d, derivative=1) / mp.zeta(-d) - mp.zeta(d, derivative=1) / mp.zeta(d))
        Fm1 = float(-mp.zeta(-1 - d, derivative=1) / mp.zeta(-1 - d) - mp.zeta(-1 + d, derivative=1) / mp.zeta(-1 + d))

        def bg_zeta(x):
            triv = sum(-x ** (-2.0 * k) / (2 * k * (2 * k - 1)) for k in range(1, 4))
            return x / 2 - math.log(2 * math.pi) + c_zm1 / x + triv

        def bg_wit(x):
            return x ** (1 + d) / ((1 + d) * (2 + d)) + x ** (1 - d) / ((1 - d) * (2 - d)) + F0 - Fm1 / x

        wW = lam * (mm ** d + np.where(mm > 0, mm, 1) ** (-d)); wW[0] = 0
        self.ch = {"zeta": _Chan(lam, mm, bg_zeta), "witness": _Chan(wW, mm, bg_wit)}

    def samples(self, channel, ngaps):
        """Extrémités des `ngaps` premiers écarts consécutifs (premiers p_2 … p_{ngaps+1}), u, Δu (trapèzes), R, g."""
        P = self.primes[1: ngaps + 1].astype(np.float64)
        u = np.log(P)
        du_gap = np.diff(np.log(self.primes[: ngaps + 1].astype(np.float64)))      # Δu de chaque écart (longueur ngaps)
        R = self.ch[channel](P)
        g = R * np.exp(-u / 2)
        return P, u, du_gap, R, g


class _Chan:
    def __init__(self, w, mm, bg):
        self.c0 = np.concatenate([[0], np.cumsum(w.astype(LD))])
        self.c1 = np.concatenate([[0], np.cumsum((w * mm).astype(LD))])
        self.bg = bg
    def __call__(self, x):
        x = np.asarray(x, dtype=np.float64)
        n = np.ceil(x).astype(np.int64) - 1
        return (self.c0[n] - self.c1[n] / x.astype(LD) - self.bg(x.astype(LD))).astype(np.float64)


def mode_normalized(T, b, u):
    """(2/|ρ(ρ+1)|) e^{(β−1/2)u} cos(Tu − φ_s) = −2 Re(e^{ρu}/(ρ(ρ+1))) e^{−u/2}."""
    rho = b + 1j * T
    return -2.0 * np.real(np.exp((rho - 0.5) * u) / (rho * (rho + 1)))


def mode_smoothed(T, b, u):
    rho = b + 1j * T
    return -2.0 * np.real(np.exp(rho * u) / (rho * (rho + 1)))


def trap_weights(u, lo, hi, taper="rect"):
    """Poids de quadrature (trapèzes) des échantillons u ∈ [lo, hi], avec fenêtre rectangulaire, de Hann ou de Tukey."""
    m = (u >= lo) & (u <= hi)
    idx = np.nonzero(m)[0]
    if len(idx) < 3:
        return np.zeros(0, dtype=int), np.zeros(0)
    uu = u[idx]
    w = np.zeros(len(uu)); w[1:-1] = (uu[2:] - uu[:-2]) / 2; w[0] = (uu[1] - uu[0]) / 2; w[-1] = (uu[-1] - uu[-2]) / 2
    if taper == "hann":
        w = w * (0.5 - 0.5 * np.cos(2 * math.pi * (uu - lo) / (hi - lo)))
    elif taper == "tukey":
        a = 0.25; t = (uu - lo) / (hi - lo); tw = np.ones_like(t)
        l = t < a / 2; tw[l] = 0.5 * (1 + np.cos(2 * math.pi / a * (t[l] - a / 2)))
        r = t > 1 - a / 2; tw[r] = 0.5 * (1 + np.cos(2 * math.pi / a * (t[r] - 1 + a / 2)))
        w = w * tw
    return idx, w


def projection(g, u, T, lo, hi, taper="rect"):
    idx, w = trap_weights(u, lo, hi, taper)
    if len(idx) == 0:
        return 0j
    return complex(np.sum(w * g[idx] * np.exp(-1j * T * u[idx])))


def projection_scan(g, u, Tgrid, lo, hi, taper="rect"):
    idx, w = trap_weights(u, lo, hi, taper)
    uu = u[idx]; gg = g[idx] * w
    out = np.zeros(len(Tgrid), dtype=complex)
    for a in range(0, len(Tgrid), 512):
        Tc = Tgrid[a:a + 512]
        out[a:a + 512] = (gg[None, :] * np.exp(-1j * np.outer(Tc, uu))).sum(1)
    return out


def refine_peak(g, u, T0, lo, hi, taper="rect", step=0.005):
    """Raffinement parabolique du maximum de |P_T| autour de T0 (pas final 1e-4)."""
    T = T0
    for st in (step, step / 5, step / 25, step / 125):
        Ts = T + st * np.arange(-4, 5)
        v = np.abs(projection_scan(g, u, Ts, lo, hi, taper))
        i = int(np.argmax(v))
        if 0 < i < len(Ts) - 1:
            y0, y1, y2 = v[i - 1], v[i], v[i + 1]
            den = (y0 - 2 * y1 + y2)
            T = Ts[i] + (0.5 * (y0 - y2) / den * st if den != 0 else 0.0)
        else:
            T = Ts[i]
    return float(T)


def beta_from_translation(g, u, T, U, L, H, taper="rect"):
    """β̂ = 1/2 + (1/H) log |P_T(U+H, L)| / |P_T(U, L)|  (identité exacte pour un mode isolé)."""
    P0 = projection(g, u, T, U, U + L, taper); P1 = projection(g, u, T, U + H, U + H + L, taper)
    if abs(P0) == 0 or abs(P1) == 0:
        return float("nan"), P0, P1
    return 0.5 + math.log(abs(P1) / abs(P0)) / H, P0, P1


def beta_from_envelope_fit(g, u, T, lo, hi, taper="rect", nwin=8):
    """β̂ par régression de log|P_T| sur nwin fenêtres glissantes couvrant [lo, hi] (pente = β − 1/2)."""
    L = (hi - lo) / 2
    Us = np.linspace(lo, hi - L, nwin)
    vals = [abs(projection(g, u, T, U, U + L, taper)) for U in Us]
    cen = Us + L / 2
    ok = np.array(vals) > 0
    if ok.sum() < 3:
        return float("nan")
    s = np.polyfit(cen[ok], np.log(np.array(vals)[ok]), 1)[0]
    return 0.5 + s


def dense(ch, channel, lo, hi, step=1e-3):
    """Grille dense en u (le canal lissé est exact pour tout x > 1) : (u, g = R(e^u) e^{−u/2})."""
    ud = np.arange(lo, hi, step)
    gd = ch.ch[channel](np.exp(ud)) * np.exp(-ud / 2)
    return ud, gd
