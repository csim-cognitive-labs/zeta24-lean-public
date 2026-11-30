"""E335 - outils communs.

Copie textuelle des outils de E334 (experiments/E334_InversePrimeSpectralReconstruction/common.py,
non modifie), suivie des routines d'ajustement de E334 (find_peaks, global_fit) et des ajouts E335.
Entree unique : les nombres premiers et leurs puissances (crible). Aucun fichier de donnees lu.
"""
import hashlib
import numpy as np
from scipy.special import expi, exp1, wofz

# ---------------------------------------------------------------------------
# Crible et atomes  (u_n = log n, poids Lambda(n), w(n) = Lambda(n)/log n)
# ---------------------------------------------------------------------------

def sieve_primes(X):
    """Premiers <= X (crible d'Eratosthene sur les impairs)."""
    X = int(X)
    if X < 2:
        return np.zeros(0, dtype=np.int64)
    n = (X - 1) // 2  # indices i -> 2i+1, i>=1
    s = np.ones(n + 1, dtype=bool)
    s[0] = False
    r = int(X ** 0.5)
    for i in range(1, (r - 1) // 2 + 1):
        if s[i]:
            p = 2 * i + 1
            s[(p * p - 1) // 2::p] = False
    odd = 2 * np.nonzero(s)[0] + 1
    return np.concatenate(([2], odd)).astype(np.int64)


def prime_power_atoms(X, primes=None):
    """Atomes de la mesure dpsi : n = p^k <= X, Lambda(n) = log p, k.

    Retour trie par n : (n, logp, k)."""
    if primes is None:
        primes = sieve_primes(X)
    ns = [primes.astype(np.float64)]
    lp = [np.log(primes.astype(np.float64))]
    ks = [np.ones(len(primes))]
    k = 2
    while True:
        small = primes[primes.astype(np.float64) ** k <= X]
        if len(small) == 0:
            break
        ns.append(small.astype(np.float64) ** k)
        lp.append(np.log(small.astype(np.float64)))
        ks.append(np.full(len(small), float(k)))
        k += 1
    n = np.concatenate(ns)
    o = np.argsort(n, kind="stable")
    return n[o], np.concatenate(lp)[o], np.concatenate(ks)[o]


def input_hash(primes):
    h = hashlib.sha256()
    h.update(np.ascontiguousarray(primes.astype(np.int64)).tobytes())
    return h.hexdigest()

# ---------------------------------------------------------------------------
# Fond F(x) = li(x) - log 2 + int_x^inf dt/(t(t^2-1)log t), en u = log x :
#   dF = (e^u/u - 1/((e^{2u}-1) u)) du ;  u*dF*e^{-u/2} = b(u) du
# ---------------------------------------------------------------------------

def background_b(u):
    """b(u) = e^{u/2} - e^{-u/2}/(e^{2u}-1)  (fond de A apres normalisation)."""
    return np.exp(u / 2) - np.exp(-u / 2) / np.expm1(2 * u)


def dF_du(u):
    return (np.exp(u) - 1.0 / np.expm1(2 * u)) / u


_GLX, _GLW = np.polynomial.legendre.leggauss(16)


def gl_nodes(a, b, q=16):
    """Noeuds/poids de Gauss-Legendre (q) sur chaque [a_i, b_i] (vectorise)."""
    x, w = np.polynomial.legendre.leggauss(q)
    a = np.atleast_1d(a)[:, None]
    b = np.atleast_1d(b)[:, None]
    half = (b - a) / 2
    return (a + half * (x[None, :] + 1)), half * w[None, :]


def F_increment(a, b, q=8):
    """F(b) - F(a) par quadrature en u (a, b en x)."""
    ua, ub = np.log(a), np.log(b)
    nodes, wts = gl_nodes(ua, ub, q)
    return (dF_du(nodes) * wts).sum(axis=1)


def F_value(x):
    """F(x) = li(x) - log 2 + int_x^inf dt/(t(t^2-1)log t)  (x > 1)."""
    x = np.atleast_1d(np.asarray(x, dtype=float))
    li = expi(np.log(x))
    # queue : int_u^inf du'/((e^{2u'}-1)u'), quadrature sur [u, u+40]
    u = np.log(x)
    nodes, wts = gl_nodes(u, u + 40.0, 64)
    corr = (wts / (np.expm1(2 * nodes) * nodes)).sum(axis=1)
    return li - np.log(2.0) + corr

# ---------------------------------------------------------------------------
# Champ de comptage J0 (demi-saut) et C = J0 - F
# ---------------------------------------------------------------------------

def J0_at(xq, n_atoms, w_atoms):
    """J0(x) = sum_{n<x} w(n) + 1/2 w(x)."""
    cw = np.concatenate(([0.0], np.cumsum(w_atoms)))
    xq = np.asarray(xq, dtype=float)
    lo = np.searchsorted(n_atoms, xq, side="left")
    hi = np.searchsorted(n_atoms, xq, side="right")
    return cw[lo] + 0.5 * (cw[hi] - cw[lo])

# ---------------------------------------------------------------------------
# Transformee exacte par blocs de Taylor :  F(tau) = sum_i w_i e^{-i tau u_i}
# (aucune approximation autre que l'arrondi : reste de Taylor < 1e-17)
# ---------------------------------------------------------------------------

def taylor_transform(u, w, taus, umin=None, umax=None, M=26, chunk=1024):
    u = np.asarray(u, dtype=float)
    w = np.asarray(w, dtype=complex)
    taus = np.atleast_1d(np.asarray(taus, dtype=float))
    taumax = max(np.max(np.abs(taus)), 1.0)
    delta = 2.4 / taumax
    if umin is None:
        umin = u.min() - 1e-9
    if umax is None:
        umax = u.max() + 1e-9
    nb = int(np.ceil((umax - umin) / delta)) + 1
    idx = np.clip(((u - umin) / delta).astype(np.int64), 0, nb - 1)
    ub = umin + (np.arange(nb) + 0.5) * delta
    t = (u - ub[idx]) / (delta / 2)
    mom = np.zeros((M, nb), dtype=complex)
    tm = np.ones_like(t)
    wr, wi = w.real, w.imag
    for m in range(M):
        mom[m] = np.bincount(idx, wr * tm, nb) + 1j * np.bincount(idx, wi * tm, nb)
        tm = tm * t
    fact = np.cumprod(np.concatenate(([1.0], np.arange(1, M, dtype=float))))
    out = np.empty(len(taus), dtype=complex)
    for s0 in range(0, len(taus), chunk):
        tc = taus[s0:s0 + chunk]
        z = (-1j * tc * delta / 2)[:, None]
        P = z ** np.arange(M)[None, :] / fact[None, :]
        Q = P @ mom
        E = np.exp(-1j * np.outer(tc, ub))
        out[s0:s0 + chunk] = (Q * E).sum(axis=1)
    return out


def direct_transform(u, w, taus):
    return np.array([np.sum(w * np.exp(-1j * t * u)) for t in np.atleast_1d(taus)])

# ---------------------------------------------------------------------------
# Fenetres
# ---------------------------------------------------------------------------

class GaussWindow:
    """Gaussienne centree c, ecart s, tronquee a [c - k s, c + k s]."""

    def __init__(self, c, s, k=5.0):
        self.c, self.s, self.k = float(c), float(s), float(k)
        self.a, self.b = c - k * s, c + k * s

    @classmethod
    def on_interval(cls, a, b, k=5.0):
        return cls((a + b) / 2, (b - a) / (2 * k), k)

    def __call__(self, u):
        u = np.asarray(u, dtype=float)
        v = np.exp(-((u - self.c) ** 2) / (2 * self.s ** 2))
        return np.where((u >= self.a) & (u <= self.b), v, 0.0)

    def norm(self):
        return np.sqrt(2 * np.pi) * self.s

    def Gt(self, z):
        """int_a^b phi(u) e^{z u} du, forme stable (Faddeeva)."""
        z = np.asarray(z, dtype=complex)
        c, s, a, b = self.c, self.s, self.a, self.b
        r2s = np.sqrt(2) * s
        B = (b - c - z * s ** 2) / r2s
        mA = -(a - c - z * s ** 2) / r2s
        main = 2 * np.exp(z * c + z ** 2 * s ** 2 / 2)
        eb = np.exp(z * b - (b - c) ** 2 / (2 * s ** 2)) * wofz(1j * B)
        ea = np.exp(z * a - (a - c) ** 2 / (2 * s ** 2)) * wofz(1j * mA)
        return np.sqrt(np.pi / 2) * s * (main - eb - ea)


class HannWindow:
    def __init__(self, a, b):
        self.a, self.b = float(a), float(b)
        self.c = (a + b) / 2

    def __call__(self, u):
        u = np.asarray(u, dtype=float)
        v = np.sin(np.pi * (u - self.a) / (self.b - self.a)) ** 2
        return np.where((u >= self.a) & (u <= self.b), v, 0.0)

    def norm(self):
        return (self.b - self.a) / 2


def background_atoms(window, a, b, q=16, delta=0.01, fun=background_b):
    """Pseudo-atomes de Gauss-Legendre pour int fun(u) phi(u) e^{-i tau u} du."""
    nb = int(np.ceil((b - a) / delta))
    edges = np.linspace(a, b, nb + 1)
    nodes, wts = gl_nodes(edges[:-1], edges[1:], q)
    nodes, wts = nodes.ravel(), wts.ravel()
    return nodes, fun(nodes) * window(nodes) * wts

# ---------------------------------------------------------------------------
# Ei complexe (branche principale) : li(x^rho) := Ei(rho log x)
# ---------------------------------------------------------------------------

def Ei_complex(z):
    z = np.asarray(z, dtype=complex)
    return -exp1(-z) + 1j * np.pi * np.sign(z.imag)

# ---------------------------------------------------------------------------
# Ajustement (copie de E334/reconstruct.py) et ajouts E335
# ---------------------------------------------------------------------------
from scipy.optimize import least_squares  # noqa: E402
from scipy.special import expi as _expi  # noqa: E402


def find_peaks(taus, N, thr):
    a = np.abs(N)
    i = np.nonzero((a[1:-1] > a[:-2]) & (a[1:-1] >= a[2:]) & (a[1:-1] > thr))[0] + 1
    pk = []
    for j in i:
        y0, y1, y2 = np.log(a[j - 1:j + 2])
        den = y0 - 2 * y1 + y2
        off = 0.5 * (y0 - y2) / den if den != 0 else 0.0
        pk.append(taus[j] + off * (taus[1] - taus[0]))
    return np.array(pk)


def global_fit(window, tt, NN, comps, sig, span=6.0, max_nfev=80):
    """Ajustement conjoint (T, d, log m, psi) de pics gaussiens exacts (E334)."""
    from scipy.sparse import lil_matrix
    K = len(comps)
    if K == 0:
        return [], np.zeros(len(tt), dtype=complex)
    x0 = np.array([v for p in comps for v in p], dtype=float)
    idx = [np.nonzero(np.abs(tt - p[0]) < span * sig)[0] for p in comps]
    n = len(tt)

    def model(x):
        M = np.zeros(n, dtype=complex)
        for j in range(K):
            T, d, lm, ps = x[4 * j:4 * j + 4]
            sl = idx[j]
            M[sl] += np.exp(lm + 1j * ps) * window.Gt(d + 1j * (T - tt[sl])) / window.norm()
        return M

    def res(x):
        r = NN - model(x)
        return np.concatenate((r.real, r.imag))

    S = lil_matrix((2 * n, 4 * K), dtype=int)
    for j in range(K):
        for q in range(4):
            S[idx[j], 4 * j + q] = 1
            S[idx[j] + n, 4 * j + q] = 1
    sol = least_squares(res, x0, method="trf", jac_sparsity=S, x_scale="jac", max_nfev=max_nfev,
                        xtol=1e-14, ftol=1e-14, gtol=1e-14)
    x = sol.x
    return [tuple(x[4 * j:4 * j + 4]) for j in range(K)], model(x)


def li_inverse(n):
    """x tel que li(x) = n (li(x) = Ei(log x)), Newton vectorise ; n >= 1."""
    n = np.asarray(n, dtype=float)
    x = np.maximum(n * np.log(np.maximum(n, 2.0)), 2.0)
    for _ in range(30):
        f = _expi(np.log(x)) - n
        xn = x - f * np.log(x)
        xn = np.maximum(xn, 1.5)
        if np.max(np.abs(xn - x) / x) < 1e-13:
            x = xn
            break
        x = xn
    return x


def b_mode(rho, x):
    """Contribution d'un membre et de son conjugue au champ de comptage :
    b(x) = -2 Re Ei(rho log x)  (branche Ei(rho log x), jamais une puissance principale)."""
    return -2.0 * np.real(Ei_complex(rho * np.log(np.asarray(x, dtype=float))))


def d_mode_quad(rho, a, b, q=64, nsub=200):
    """-2 int_a^b x^{beta-1} cos(T log x)/log x dx, quadrature en u = log x."""
    beta, T = rho.real, rho.imag
    ua, ub = np.log(a), np.log(b)
    edges = np.linspace(ua, ub, nsub + 1)
    nodes, wts = gl_nodes(edges[:-1], edges[1:], q)
    f = -2.0 * np.exp(beta * nodes) * np.cos(T * nodes) / nodes
    return float((f * wts).sum())
