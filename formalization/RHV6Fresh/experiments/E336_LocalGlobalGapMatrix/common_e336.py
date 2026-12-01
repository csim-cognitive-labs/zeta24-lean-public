"""E336 - outils communs.

Deux jeux de modes seulement :
  (a) E334 : modes reconstruits depuis les seuls premiers (recovered.npz), beta = 1/2 + d ;
  (b) reference : zeros publies (Odlyzko), beta = 1/2, toujours etiquetes « reference ».
Aucun zero fabrique, deplace, insere ou remplace ; aucun beta != 1/2 injecte comme zero.

Les outils numeriques d'E334 (crible, J0, F, fenetres, transformee de Taylor) sont
importes en lecture seule depuis le repertoire d'E334 ; aucun fichier d'E334 n'est modifie.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.special import exp1

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
FIG = os.path.join(HERE, "figures")
E334 = os.path.join(HERE, "..", "E334_InversePrimeSpectralReconstruction")
DATA = os.path.join(HERE, "..", "data", "odlyzko_zeros1_first5000.txt")
os.makedirs(RES, exist_ok=True)
os.makedirs(FIG, exist_ok=True)

sys.dont_write_bytecode = True  # aucun __pycache__ ecrit dans le repertoire d'E334
sys.path.insert(0, E334)
import common as c334  # noqa: E402  (lecture seule)

sieve_primes = c334.sieve_primes
prime_power_atoms = c334.prime_power_atoms
F_value = c334.F_value
F_increment = c334.F_increment
J0_at = c334.J0_at
background_b = c334.background_b
GaussWindow = c334.GaussWindow
taylor_transform = c334.taylor_transform
background_atoms = c334.background_atoms
gl_nodes = c334.gl_nodes

T0 = time.time()
_LOGF = None


def log(msg):
    line = f"[{time.time() - T0:8.1f}s] {msg}"
    print(line, flush=True)


CHECKS = []


def check(cid, ok, detail, apost=False):
    status = "PASS" if ok else "FAIL"
    if apost:
        detail = "[a posteriori] " + detail
    CHECKS.append({"id": cid, "status": status, "detail": detail})
    print(f"[{cid}] {status} : {detail}", flush=True)


def save_checks(name):
    with open(os.path.join(RES, name), "w") as f:
        json.dump(CHECKS, f, indent=1, ensure_ascii=False)


def save_csv(name, header, rows):
    with open(os.path.join(RES, name), "w") as f:
        f.write(",".join(header) + "\n")
        for r in rows:
            f.write(",".join(_fmt(v) for v in r) + "\n")


def _fmt(v):
    if isinstance(v, (float, np.floating)):
        return f"{float(v):.12g}"
    return str(v)


def save_json(name, obj):
    with open(os.path.join(RES, name), "w") as f:
        json.dump(obj, f, indent=1, ensure_ascii=False, default=float)

# ---------------------------------------------------------------------------
# Jeux de modes
# ---------------------------------------------------------------------------


def reference_modes(N=5000):
    """REFERENCE : hauteurs publiees, beta = 1/2, m = 1, psi = 0."""
    T = np.loadtxt(DATA)[:N]
    return {"label": "reference", "T": T, "beta": np.full(len(T), 0.5),
            "m": np.ones(len(T)), "psi": np.zeros(len(T))}


def e334_modes():
    """Modes reconstruits par E334 depuis les seuls premiers, tries par hauteur."""
    d = np.load(os.path.join(E334, "results", "recovered.npz"))
    o = np.argsort(d["tau"])
    return {"label": "E334", "T": d["tau"][o], "beta": 0.5 + d["d"][o],
            "m": d["m"][o], "psi": d["psi"][o]}


def sub(modes, N):
    return {k: (v[:N] if isinstance(v, np.ndarray) else v) for k, v in modes.items()}

# ---------------------------------------------------------------------------
# Contributions brutes (aucune normalisation)
#   b_j(x) = -2 Re( m e^{i psi} Ei(rho_j log x) ),  branche Ei(rho log x)
#   b_j'(x) = -2 Re( m e^{i psi} x^{rho-1} ) / log x
# ---------------------------------------------------------------------------


def Ei_c(z):
    z = np.asarray(z, dtype=complex)
    return -exp1(-z) + 1j * np.pi * np.sign(z.imag)


def b_matrix(modes, x, chunk=200):
    """Matrice (n_modes, n_x) des contributions brutes b_j(x)."""
    x = np.atleast_1d(np.asarray(x, dtype=float))
    L = np.log(x)
    rho = modes["beta"] + 1j * modes["T"]
    coef = modes["m"] * np.exp(1j * modes["psi"])
    out = np.empty((len(rho), len(x)))
    for s in range(0, len(rho), chunk):
        z = np.outer(rho[s:s + chunk], L)
        out[s:s + chunk] = -2 * (coef[s:s + chunk, None] * Ei_c(z)).real
    return out


def density_u(modes_row, u):
    """Densite brute en u d'un mode : d/du b = -2 Re(m e^{i psi} e^{rho u})/u."""
    beta, T, m, psi = modes_row
    return -2 * (m * np.exp(1j * psi) * np.exp((beta + 1j * T) * u)).real / u

# ---------------------------------------------------------------------------
# Champ de comptage C = J0 - F
# ---------------------------------------------------------------------------

_ATOMS = {}


def atoms(X):
    X = float(X)
    if X not in _ATOMS:
        pr = sieve_primes(X)
        n, lp, k = prime_power_atoms(X, pr)
        _ATOMS[X] = (pr, n, lp, k)
    return _ATOMS[X]


def C_field(x, X=1e7):
    """C(x) = J0(x) - F(x), J0 au demi-saut, w(n) = Lambda(n)/log n."""
    _, n, lp, _ = atoms(X)
    w = lp / np.log(n)
    return J0_at(x, n, w) - F_value(x)


def J0_right(x, X=1e7):
    """Convention continue a droite : sum_{n<=x} w(n)."""
    _, n, lp, _ = atoms(X)
    w = lp / np.log(n)
    cw = np.concatenate(([0.0], np.cumsum(w)))
    return cw[np.searchsorted(n, np.asarray(x, dtype=float), side="right")]

# ---------------------------------------------------------------------------
# Transformee locale des atomes exacts (P3, P4)
#   N(tau) = -[ sum Lambda(n) n^{-1/2} phi(log n) e^{-i tau log n} - int b phi e^{-i tau u} du ] / int phi
#   mode Re(c e^{(d+iT)u}) -> c Gt(d+i(T-tau))/norm + conj(c) Gt(d-i(T+tau))/norm
# ---------------------------------------------------------------------------
from scipy.optimize import least_squares  # noqa: E402


def local_transform(W, taus):
    _, nA, lpA, _ = atoms(1e7)
    uA = np.log(nA)
    sel = (uA >= W.a) & (uA <= W.b)
    wa = lpA[sel] / np.sqrt(nA[sel]) * W(uA[sel])
    bu, bw = background_atoms(W, W.a, W.b, delta=0.005)
    uu = np.concatenate((uA[sel], bu))
    ww = np.concatenate((wa, -bw)).astype(complex)
    return -taylor_transform(uu, ww, taus) / W.norm()


def mode_model(W, taus, x):
    out = np.zeros(len(taus), dtype=complex)
    for k in range(len(x) // 4):
        T, d, lm, ps = x[4 * k:4 * k + 4]
        c = np.exp(lm + 1j * ps)
        out += c * W.Gt(d + 1j * (T - taus)) + np.conj(c) * W.Gt(d - 1j * (T + taus))
    return out / W.norm()


def find_peaks(taus, N, thr):
    a = np.abs(N)
    i = np.nonzero((a[1:-1] > a[:-2]) & (a[1:-1] >= a[2:]) & (a[1:-1] > thr))[0] + 1
    out = []
    for j in i:
        y0, y1, y2 = np.log(a[j - 1:j + 2])
        den = y0 - 2 * y1 + y2
        out.append(taus[j] + (0.5 * (y0 - y2) / den if den != 0 else 0) * (taus[1] - taus[0]))
    return np.array(out)


def fit_modes(W, taus, N, T0, x0=None, Tbox=None):
    """Tbox : chaque T reste a +- Tbox de sa detection (correction apres le premier passage de P4,
    ou deux modes de bord partaient vers T ~ 1e5 ; voir results/P4_run1_T_non_borne.log)."""
    if x0 is None:
        x0 = np.concatenate([[T, 0.0, 0.0, 0.0] for T in T0])
    if len(x0) == 0:
        return x0

    def res(x):
        r = N - mode_model(W, taus, x)
        return np.concatenate((r.real, r.imag))
    lo = np.tile([-np.inf, -0.5, -5.0, -np.inf], len(x0) // 4)
    hi = np.tile([np.inf, 0.5, 5.0, np.inf], len(x0) // 4)
    if Tbox is not None:
        T0 = np.asarray(T0, dtype=float)
        lo[0::4] = T0 - Tbox
        hi[0::4] = T0 + Tbox
    x0 = np.clip(x0, lo + 1e-9, hi - 1e-9)
    return least_squares(res, x0, bounds=(lo, hi), x_scale="jac", max_nfev=400).x


