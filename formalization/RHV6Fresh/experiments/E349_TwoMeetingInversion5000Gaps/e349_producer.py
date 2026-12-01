#!/usr/bin/env python3
"""E349 — inversion exacte à deux rencontres depuis 5000 écarts premiers consécutifs (PRODUCTEUR, premiers seuls).

Plan de l'auteur (2026-10-20) : premiers → signal collectif → (T, β) → contacts ; remplacer l'ajustement de fenêtre par
l'inversion exacte à deux rencontres consécutives de la contribution imposée ; isoler le seul terme inconnu (l'avenir sur
un demi-tour) ; mesurer la marge sur 5000 écarts premiers.

Canal : reste lissé compilé R(x) = Σ_{n<x} Λ(n)(1 − n/x) − x/2 + log 2π − ζ'(−1)/ζ(−1)/x − termes triviaux.
Modèle d'un signal : c(x ; T, β) = −2 Re(x^ρ/(ρ(ρ+1))), ρ = β + iT, AUCUNE amplitude libre (règles E343).
Données : R aux 5000 premiers extrémités des 5000 premiers écarts consécutifs (un écart = un nombre) ; poids des résidus
sqrt(Δu)·log p/√p (le modèle reste non normalisé) ; balayage de T non sous-échantillonné (pas 0,005) ; aucun comptage, aucune
coupure, aucune bande ni aucun zéro publié transmis au producteur.
Inversion à deux rencontres : aux contacts propres u_k = (arg ρ(ρ+1) + kπ)/T de la contribution imposée
ĉ_n = R − Σ_{j≠n} ĉ_j, β̂_k = T·log(|ĉ_n(u_{k+1})|/|ĉ_n(u_k)|)/π ; marge = dispersion de β̂_k sur l'horizon.
Monde témoin : poids Λ(n)(n^δ + n^{−δ}), δ = 0,1, même pipeline (contrôle : deux signaux par fréquence, dérive du rapport).
"""
import os, math, time, json, sys
import numpy as np
import mpmath as mp
from scipy.optimize import minimize

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
NGAPS = int(os.environ.get("E349_GAPS", "5000"))
K = int(os.environ.get("E349_K", "12"))
KW = int(os.environ.get("E349_KW", "8"))
STOP = float(os.environ.get("E349_STOP", "0"))   # arrêt si la réduction relative du coût par le nouveau mode est < STOP (0 = jamais)
DELTA = 0.1
TMIN, TMAX, TSTEP = 10.0, 80.0, 0.005
BETA_SCAN = [0.35, 0.45, 0.50, 0.55, 0.65]
LD = np.longdouble
LOG = []


def say(s):
    LOG.append(s); print(s, flush=True)


# ------------------------------------------------------------------ crible : les NGAPS + 1 premiers premiers
XMAX = 70000
sv = np.ones(XMAX + 1, dtype=bool); sv[:2] = False
for i in range(2, int(XMAX ** 0.5) + 1):
    if sv[i]:
        sv[i * i::i] = False
primes_all = np.nonzero(sv)[0]
assert len(primes_all) > NGAPS + 1
primes = primes_all[: NGAPS + 1]
PMAX = int(primes[-1])
lam = np.zeros(PMAX + 2)
lam[primes_all[primes_all <= PMAX + 1]] = np.log(primes_all[primes_all <= PMAX + 1])
for p in primes_all[primes_all <= int((PMAX + 1) ** 0.5)]:
    q = int(p) * int(p)
    while q <= PMAX + 1:
        lam[q] = math.log(p); q *= int(p)
mm = np.arange(PMAX + 2, dtype=np.float64)
mp.mp.dps = 20
c_zm1 = float(mp.zeta(-1, derivative=1) / mp.zeta(-1))
F0 = float(-mp.zeta(-DELTA, derivative=1) / mp.zeta(-DELTA) - mp.zeta(DELTA, derivative=1) / mp.zeta(DELTA))
Fm1 = float(-mp.zeta(-1 - DELTA, derivative=1) / mp.zeta(-1 - DELTA) - mp.zeta(-1 + DELTA, derivative=1) / mp.zeta(-1 + DELTA))


class Channel:
    """R(x) exact pour tout x > 1 (somme n < x) ; zêta ou témoin."""
    def __init__(self, weights, background):
        self.c0 = np.concatenate([[0], np.cumsum(weights.astype(LD))])        # c0[n] = Σ_{m≤n} w
        self.c1 = np.concatenate([[0], np.cumsum((weights * mm).astype(LD))])
        self.bg = background
    def __call__(self, x):
        x = np.asarray(x, dtype=np.float64)
        n = np.ceil(x).astype(np.int64) - 1                                    # m < x  ⟺  m ≤ ceil(x) − 1
        return (self.c0[n] - self.c1[n] / x.astype(LD) - self.bg(x.astype(LD))).astype(np.float64)


def bg_zeta(x):
    triv = sum(-x ** (-2.0 * k) / (2 * k * (2 * k - 1)) for k in range(1, 4))
    return x / 2 - math.log(2 * math.pi) + c_zm1 / x + triv


def bg_wit(x):
    d = DELTA
    return x ** (1 + d) / ((1 + d) * (2 + d)) + x ** (1 - d) / ((1 - d) * (2 - d)) + F0 - Fm1 / x


wW = lam * (mm ** DELTA + np.where(mm > 0, mm, 1) ** (-DELTA)); wW[0] = 0
CH = {"zeta": Channel(lam, bg_zeta), "witness": Channel(wW, bg_wit)}
say(f"crible : {NGAPS} écarts consécutifs, premiers 2 … {PMAX} (u ≤ {math.log(PMAX):.3f}) ; {time.time() - T0:.1f}s")


def mode(T, b, u):
    rho = b + 1j * T
    return -2.0 * np.real(np.exp(rho * u) / (rho * (rho + 1)))


# ------------------------------------------------------------------ extraction aveugle successive, (T, β) libres
def extract(R, u, w, Kmodes, tag):
    """Retourne la liste [(T̂, β̂)] par balayage complet de T × grille de β, raffinement local libre, puis
    deux tours de raffinement coordonnée par coordonnée (chaque mode contre R − autres)."""
    Tg = np.arange(TMIN, TMAX + TSTEP / 2, TSTEP)
    w2 = w * w
    modes = []
    def fit_one(resid, start=None):
        if start is None:
            best = (np.inf, None, None)
            for b in BETA_SCAN:
                for a in range(0, len(Tg), 400):
                    Tc = Tg[a:a + 400]
                    rho = b + 1j * Tc
                    c = -2.0 * np.real(np.exp(np.outer(rho, u)) / (rho * (rho + 1))[:, None])   # (nT, nu)
                    J = (w2[None, :] * (resid[None, :] - c) ** 2).sum(1)
                    i = int(np.argmin(J))
                    if J[i] < best[0]:
                        best = (J[i], Tc[i], b)
            start = (best[1], best[2])
        f = lambda p: float((w2 * (resid - mode(p[0], min(max(p[1], 0.02), 0.98), u)) ** 2).sum())
        r = minimize(f, x0=np.array(start), method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-12, maxiter=4000))
        return float(r.x[0]), float(min(max(r.x[1], 0.02), 0.98))
    resid = R.copy()
    for k in range(Kmodes):
        T, b = fit_one(resid)
        J0 = float((w2 * resid ** 2).sum()); J1 = float((w2 * (resid - mode(T, b, u)) ** 2).sum())
        red = 1 - J1 / J0
        say(f"  [{tag}] mode {k + 1:2d} : T̂ = {T:.4f}, β̂ = {b:.4f}, réduction du coût {red:.4f}   ({time.time() - T0:.0f}s)")
        if STOP > 0 and red < STOP:
            say(f"  [{tag}] arrêt : réduction {red:.4f} < {STOP} (critère lu sur les données, aucun comptage imposé) ; {k} modes retenus")
            break
        modes.append((T, b)); resid = resid - mode(T, b, u)
    Kmodes = len(modes)
    for rnd in range(2):
        for k in range(Kmodes):
            others = sum(mode(T, b, u) for j, (T, b) in enumerate(modes) if j != k)
            modes[k] = fit_one(R - others, start=modes[k])
        say(f"  [{tag}] raffinement {rnd + 1} : " + ", ".join(f"({T:.4f}, {b:.4f})" for T, b in modes))
    return modes


# ------------------------------------------------------------------ inversion exacte à deux rencontres
def two_meeting(Rfun, modes, n, umin, umax):
    T, b = modes[n]
    rho = b + 1j * T
    phi = np.angle(rho * (rho + 1))
    ks = np.arange(math.ceil((umin * T - phi) / math.pi), math.floor((umax * T - phi) / math.pi) + 1)
    uk = (phi + ks * math.pi) / T
    xk = np.exp(uk)
    others = sum(mode(Tj, bj, uk) for j, (Tj, bj) in enumerate(modes) if j != n)
    imposed = Rfun(xk) - others                       # contribution imposée du signal n : R − part des autres signaux extraits
    own = mode(T, b, uk)
    res = imposed - own                               # ce qui n'est pas extrait : signaux non extraits + queue (« avenir »)
    ratio = np.abs(imposed[1:]) / np.abs(imposed[:-1])
    beta_k = T * np.log(ratio) / math.pi
    signs_ok = float(np.mean(np.sign(imposed[1:]) * np.sign(imposed[:-1]) < 0))
    dres = np.abs(res[1:] - res[:-1])                 # différence de l'avenir sur UN demi-tour
    pred_scatter = T / math.pi * dres / np.abs(own[:-1])
    return dict(T=T, beta=b, n_halfturns=int(len(beta_k)), u_range=[float(uk[0]), float(uk[-1])],
                beta_k_median=float(np.median(beta_k)), beta_k_q10=float(np.quantile(beta_k, 0.1)),
                beta_k_q90=float(np.quantile(beta_k, 0.9)), beta_k_min=float(beta_k.min()), beta_k_max=float(beta_k.max()),
                margin_median=float(np.median(np.abs(beta_k - 0.5))), margin_q90=float(np.quantile(np.abs(beta_k - 0.5), 0.9)),
                margin_max=float(np.abs(beta_k - 0.5).max()), alternating_fraction=signs_ok,
                rel_future_halfturn_median=float(np.median(dres / np.abs(own[:-1]))),
                pred_scatter_median=float(np.median(pred_scatter)),
                slope_beta_k_vs_u=float(np.polyfit(uk[:-1], beta_k, 1)[0]) if len(beta_k) > 3 else float("nan"),
                beta_k=[float(v) for v in beta_k], u_k=[float(v) for v in uk[:-1]])


def run(channel, ngaps, Kmodes, tag):
    P = primes[1: ngaps + 1].astype(np.float64)
    u = np.log(P)
    du = np.diff(np.log(primes[: ngaps + 1].astype(np.float64)))
    w = np.sqrt(du) * u / np.sqrt(P)
    R = CH[channel](P)
    modes = extract(R, u, w, Kmodes, tag)
    umin, umax = math.log(50.0), math.log(float(P[-1]))
    inv = [two_meeting(CH[channel], modes, n, umin, umax) for n in range(len(modes))]
    return dict(channel=channel, ngaps=ngaps, pmax=float(P[-1]), modes=[(float(T), float(b)) for T, b in modes], inversion=inv)


OUT = {}
say(f"=== zêta, {NGAPS} écarts, K = {K}")
OUT["zeta_5000"] = run("zeta", NGAPS, K, "ζ 5000")
for n, r in enumerate(OUT["zeta_5000"]["inversion"]):
    say(f"  ζ mode {n + 1:2d}  T̂={r['T']:.4f} β̂(ajust)={r['beta']:.4f} | deux rencontres : médiane {r['beta_k_median']:.4f}, "
        f"q10–q90 [{r['beta_k_q10']:.4f}, {r['beta_k_q90']:.4f}], marge médiane {r['margin_median']:.4f}, q90 {r['margin_q90']:.4f}, "
        f"max {r['margin_max']:.4f} sur {r['n_halfturns']} demi-tours ; avenir/propre par demi-tour {r['rel_future_halfturn_median']:.3f} ; "
        f"pente de β̂_k en u {r['slope_beta_k_vs_u']:+.4f}")
say("=== convergence avec le nombre d'écarts (K = 6)")
OUT["convergence"] = []
for ng in [128, 500, 1000, 2000]:
    r = run("zeta", ng, 6, f"ζ {ng}")
    OUT["convergence"].append(r)
    say("  " + f"{ng:5d} écarts : " + " ; ".join(f"m{n + 1} T̂={v['T']:.3f} marge méd {v['margin_median']:.4f} q90 {v['margin_q90']:.4f}" for n, v in enumerate(r["inversion"][:5])))
say(f"=== monde témoin ζ(s−δ)ζ(s+δ), δ = 0,1, 5000 écarts, K = {KW}")
OUT["witness_5000"] = run("witness", NGAPS, KW, "W 5000")
for n, r in enumerate(OUT["witness_5000"]["inversion"]):
    say(f"  W mode {n + 1:2d}  T̂={r['T']:.4f} β̂(ajust)={r['beta']:.4f} | deux rencontres : médiane {r['beta_k_median']:.4f}, "
        f"q10–q90 [{r['beta_k_q10']:.4f}, {r['beta_k_q90']:.4f}] ; pente de β̂_k en u {r['slope_beta_k_vs_u']:+.4f} ; avenir/propre {r['rel_future_halfturn_median']:.3f}")
OUT["elapsed_s"] = time.time() - T0
json.dump(OUT, open(os.path.join(HERE, "e349_results.json"), "w"), indent=1)
open(os.path.join(HERE, "e349_producer_log.md"), "w").write("\n".join(LOG) + "\n")
say(f"terminé en {time.time() - T0:.0f}s")
