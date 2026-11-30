#!/usr/bin/env python3
"""E343 PRODUCTEUR — chemin inverse depuis des échantillons d'écarts premiers, dans le plan du comptage autour de li.

Entrées autorisées : le crible, les puissances premières (poids 1/k du comptage J0), le fond analytique de la formule
explicite (li(x) − log 2 + ∫_x^∞ dt/(t(t²−1) log t)). AUCUNE hauteur, AUCUN β, AUCUNE table de zéros, AUCUN comptage
N(T), AUCUNE coupure, AUCUNE bande de fréquences (contrôlé par noncircularity_check.py).

Objet : la courbe des écarts R(x) = J0(x) − F(x). Sur un écart premier ]p_n, p_{n+1}[ sans puissance première, J0 est
constante et R(x) = J0 − F(x) est connue exactement depuis les seuls premiers ; sa forme intérieure est celle de −F,
donc un écart apporte UN nombre (son niveau). Les composantes cherchées sont les courbes −2 Re Ei(ρ log x) de la formule
explicite : elles contribuent toutes à chaque écart et leur somme partielle n'est pas R ; le reste (toutes les autres
composantes) est laissé libre, il est seulement mesuré.

Modèle : M_θ(x) = Σ_{j=1}^K −2 Re Ei((β_j + i T_j) log x), (T_j, β_j) LIBRES, β_j ∈ ]0, 1[. Aucune amplitude libre :
l'amplitude d'une courbe est fixée par (T, β) seuls, 2 x^β / (|ρ| log x) (multiplicité 1). Jacobien analytique :
∂/∂T = 2 Im(x^ρ/ρ), ∂/∂β = −2 Re(x^ρ/ρ) (le terme de Tour x^ρ/ρ est la dérivée de la courbe de comptage).

Protocole :
  1. échantillons : G écarts CONSÉCUTIFS sans puissance première à partir du premier 11 (G = 36, 108, 360, puis tous
     les écarts sous 10⁴ et 10⁵) ; fenêtres de 36 écarts à d'autres départs ; contrôle : 36 écarts dispersés
     log-uniformément sur [10, 10⁶] (repliement attendu : 36 nombres pour ≈ 45 composantes significatives) ;
  2. première fréquence : balayage aveugle (T, β) à un seul mode, réduction de l'erreur quadratique ; les pics de
     réduction sont les fréquences candidates engendrées par les premiers ;
  3. ajustement conjoint à K = 3 modes, (T_j, β_j) libres, multi-départs en β ;
  4. prolongement : K = 4, …, K_max, nouveau mode initialisé sur le résidu, tous les couples réajustés ensemble ;
     la stabilité des trois premiers couples quand K croît est la mesure de l'arrondi de la méthode.
Usage : python3 inverse_gaps.py [Kmax]
"""
import json
import math
import sys
from pathlib import Path

import numpy as np
import scipy.special as sp
from scipy.integrate import quad
from scipy.optimize import least_squares

OUT = Path(__file__).resolve().parent.parent / "producer_out"
K_MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
X_MAX = 100_000
START = 11
SIZES = (36, 108, 360, "lt_1e4", "lt_1e5")
WINDOWS_36 = (11, 29, 53, 101, 211)
M_PER_GAP = 3
T_GRID = np.arange(2.0, 70.0, 0.04)
B_GRID = np.array([0.3, 0.5, 0.7])
SCAN_MAX_POINTS = 10 ** 9   # aucun sous-échantillonnage : il repliait les fréquences (diagnostic 2026-10-18)


def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0] = b[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return np.nonzero(np.frombuffer(bytes(b), dtype=np.uint8))[0].astype(np.int64)


def prime_power_atoms(xmax):
    out = []
    for p in sieve(xmax):
        p = int(p)
        q, k = p, 1
        while q <= xmax:
            out.append((q, k))
            q *= p
            k += 1
    out.sort()
    return np.array(out, dtype=float)


def F_background(x):
    """Fond de la formule explicite : li(x) − log 2 + ∫_x^∞ dt / (t (t² − 1) log t) (variable t = x e^s)."""
    tail = quad(lambda s: 1.0 / ((x * x * math.exp(2 * s) - 1.0) * (math.log(x) + s)), 0.0, 60.0, epsabs=1e-14,
                limit=200)[0]
    return float(sp.expi(math.log(x))) - math.log(2.0) + tail


def mode(T, beta, logx):
    """Courbe d'une composante : −2 Re Ei(ρ log x), ρ = β + iT (Re Ei(z) = −Re E1(−z))."""
    return 2.0 * sp.exp1(-(complex(beta, T) * logx)).real


def model(theta, logx):
    out = np.zeros_like(logx)
    for j in range(len(theta) // 2):
        out += mode(theta[2 * j], theta[2 * j + 1], logx)
    return out


def jacobian(theta, logx):
    J = np.empty((len(logx), len(theta)))
    for j in range(len(theta) // 2):
        rho = complex(theta[2 * j + 1], theta[2 * j])
        tower = np.exp(rho * logx) / rho
        J[:, 2 * j] = 2.0 * tower.imag
        J[:, 2 * j + 1] = -2.0 * tower.real
    return J


class Primes:
    def __init__(self, xmax):
        self.primes = sieve(xmax + 2000)
        self.atoms = prime_power_atoms(xmax + 2000)
        self.pp = set(int(a[0]) for a in self.atoms if a[1] > 1)
        self.cum = np.cumsum(1.0 / self.atoms[:, 1])          # J0 juste après chaque atome

    def J0_in_gap(self, x):
        i = int(np.searchsorted(self.atoms[:, 0], x)) - 1
        return float(self.cum[i])

    def gap_free(self, a, b):
        return not any(q in self.pp for q in range(a + 1, b))

    def consecutive(self, start, g=None, xmax=None):
        n = int(np.searchsorted(self.primes, start))
        out = []
        while True:
            a, b = int(self.primes[n]), int(self.primes[n + 1])
            n += 1
            if xmax is not None and b > xmax:
                break
            if self.gap_free(a, b):
                out.append((a, b))
            if g is not None and len(out) == g:
                break
        return out

    def scattered(self, rng, g, xlo, xhi):
        chosen, seen = [], set()
        for u in rng.uniform(math.log(xlo), math.log(xhi), size=6 * g):
            n = int(np.searchsorted(self.primes, math.exp(u))) - 1
            if n < 0 or n in seen:
                continue
            a, b = int(self.primes[n]), int(self.primes[n + 1])
            if not self.gap_free(a, b):
                continue
            seen.add(n)
            chosen.append((a, b))
            if len(chosen) == g:
                break
        return sorted(chosen)

    def data(self, gaps):
        """Points dans les écarts, niveau R = J0 − F, et mesure de quadrature de chaque point : la longueur de son écart
        en u = log x divisée par le nombre de points (les écarts consécutifs sont de plus en plus denses en u ; sans cette
        mesure la fenêtre effective se concentre sur la dernière décade et les fréquences ne se séparent plus)."""
        xs, ys, du = [], [], []
        for a, b in gaps:
            j0 = self.J0_in_gap(0.5 * (a + b))
            for t in np.linspace(0.1, 0.9, M_PER_GAP):
                x = a + t * (b - a)
                xs.append(x)
                ys.append(j0 - F_background(x))
                du.append(math.log(b / a) / M_PER_GAP)
        return np.array(xs), np.array(ys), np.array(du)


def weights(logx, du):
    """Poids des moindres carrés : racine de la mesure de quadrature × inverse de l'échelle commune du reste (log x/√x).
    Chaque unité de log x et chaque écart comptent autant, quelle que soit la position ; le MODÈLE n'est pas normalisé
    (son amplitude garde x^β), β reste libre."""
    return np.sqrt(du) * logx * np.exp(-0.5 * logx)


def single_mode_scan(resid, logx, w):
    """Réduction de l'erreur quadratique pondérée par un seul mode (T, β) sur grille ; pics de réduction en T."""
    if len(logx) > SCAN_MAX_POINTS:
        idx = np.linspace(0, len(logx) - 1, SCAN_MAX_POINTS).astype(int)
        resid, logx, w = resid[idx], logx[idx], w[idx] * math.sqrt(len(w) / SCAN_MAX_POINTS)
    base = float(np.sum((w * resid) ** 2))
    red = np.empty((len(B_GRID), len(T_GRID)))
    for ib, b in enumerate(B_GRID):
        for it, T in enumerate(T_GRID):
            red[ib, it] = base - float(np.sum((w * (resid - mode(T, b, logx))) ** 2))
    best = red.max(axis=0)
    peaks = [i for i in range(1, len(T_GRID) - 1) if best[i] > best[i - 1] and best[i] >= best[i + 1] and best[i] > 0]
    peaks.sort(key=lambda i: -best[i])
    return best, [(float(T_GRID[i]), float(B_GRID[int(np.argmax(red[:, i]))]), float(best[i] / base)) for i in peaks]


def fit(theta0, logx, y, w):
    k = len(theta0) // 2
    r = least_squares(lambda th: w * (model(th, logx) - y), theta0, jac=lambda th: w[:, None] * jacobian(th, logx),
                      bounds=([1.0, 0.02] * k, [90.0, 0.98] * k), xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=3000)
    return r.x, float(np.sum(r.fun ** 2) / np.sum(w ** 2) * len(w))


def joint_fit_multistart(peaks, k, logx, y, w, rng):
    Ts = [p[0] for p in peaks[:k]]
    cands = [np.array(sum(([T, b0] for T in Ts), [])) for b0 in (0.2, 0.5, 0.8)]
    cands += [np.array(sum(([T + rng.normal(0, 0.2), rng.uniform(0.1, 0.9)] for T in Ts), [])) for _ in range(5)]
    best = None
    for th0 in cands:
        th, cost = fit(th0, logx, y, w)
        if best is None or cost < best[1]:
            best = (th, cost)
    return best


def ordered(theta):
    return [dict(T=float(T), beta=float(b)) for T, b in sorted((theta[2 * j], theta[2 * j + 1]) for j in range(len(theta) // 2))]


def invert(gaps, P, label, rng, k_max=K_MAX):
    xs, ys, du = P.data(gaps)
    logx = np.log(xs)
    w = weights(logx, du)
    best1, peaks = single_mode_scan(ys, logx, w)
    theta, cost = joint_fit_multistart(peaks, 3, logx, ys, w, rng)
    stages = [dict(K=3, couples=ordered(theta), rms_resid=math.sqrt(cost / len(ys)))]
    for K in range(4, k_max + 1):
        _, pk = single_mode_scan(ys - model(theta, logx), logx, w)
        new = next((p for p in pk if all(abs(p[0] - theta[2 * j]) > 0.8 for j in range(len(theta) // 2))), None)
        if new is None:
            break
        theta, cost = fit(np.concatenate([theta, [new[0], new[1]]]), logx, ys, w)
        for b0 in (0.2, 0.8):
            alt = theta.copy(); alt[-1] = b0
            th2, c2 = fit(alt, logx, ys, w)
            if c2 < cost:
                theta, cost = th2, c2
        stages.append(dict(K=K, couples=ordered(theta), rms_resid=math.sqrt(cost / len(ys)),
                           new_mode_init=dict(T=new[0], beta=new[1], relative_reduction=new[2])))
    out = dict(label=label, n_gaps=len(gaps), x_range=[gaps[0][0], gaps[-1][1]],
               log_span=math.log(gaps[-1][1] / gaps[0][0]), n_points=len(ys),
               rms_data=float(np.sqrt(np.mean(ys ** 2))),
               first_peaks=[dict(T=p[0], beta=p[1], relative_reduction=p[2]) for p in peaks[:8]], stages=stages)
    if label in ("consecutive_36_from_11", "lt_1e5"):
        out["scan_T"] = T_GRID.tolist(); out["scan_best_relative"] = (best1 / best1.max()).tolist()
    s3, sl = stages[0], stages[-1]
    print(f"[{label}] {len(gaps)} écarts x∈[{gaps[0][0]},{gaps[-1][1]}] L={out['log_span']:.2f} ; pics "
          + ", ".join(f"{p[0]:.2f}" for p in peaks[:5]) + " ; K=3 "
          + ", ".join(f"({c['T']:.4f}, {c['beta']:.4f})" for c in s3["couples"]) + f" rms {s3['rms_resid']:.4f} ; "
          f"K={sl['K']} " + ", ".join(f"({c['T']:.4f}, {c['beta']:.4f})" for c in sl["couples"][:3]) + f" rms {sl['rms_resid']:.4f}",
          flush=True)
    return out


def main():
    OUT.mkdir(exist_ok=True)
    P = Primes(1_000_000)
    rng = np.random.default_rng(0)
    results = []
    for size in SIZES:
        if size == "lt_1e4":
            gaps, label = P.consecutive(START, xmax=10_000), "lt_1e4"
        elif size == "lt_1e5":
            gaps, label = P.consecutive(START, xmax=100_000), "lt_1e5"
        else:
            gaps, label = P.consecutive(START, g=size), f"consecutive_{size}_from_{START}"
        results.append(invert(gaps, P, label, rng))
    for st in WINDOWS_36[1:]:
        results.append(invert(P.consecutive(st, g=36), P, f"consecutive_36_from_{st}", rng, k_max=5))
    results.append(invert(P.scattered(rng, 36, 10.0, 1e6), P, "scattered_36_log_uniform_1e1_1e6", rng, k_max=5))
    (OUT / "inverse_gaps.json").write_text(json.dumps(dict(K_MAX=K_MAX, START=START, M_PER_GAP=M_PER_GAP,
                                                           T_grid=[2.0, 70.0, 0.04], beta_grid=B_GRID.tolist(),
                                                           results=results), indent=1))


if __name__ == "__main__":
    main()
