#!/usr/bin/env python3
"""Reconstruction E345/E346 — module commun : trois objets distincts par zéro, données premières, contrôles obligatoires.

Pour chaque zéro ρ = β + iT (paramètres intrinsèques CONSTANTS) et u = log x :
  A. mode harmonique intrinsèque   H(u) = A cos(T u + φ),  A = 2/|ρ|,  φ = π − arg ρ  (constants)
  B. Tour complexe normalisée      Q(u) = exp(i (T u + φ_Q)),  φ_Q = −arg ρ,  |Q| = 1,  d/du arg Q = T
  C. contribution exacte au comptage  S(x) = −2 Re Ei(ρ log x),  d_j = S(p_{j+1}) − S(p_j)
Conversions démontrées (ExactSignalArchitecture, StableTowerSignals) :
  x^ρ/ρ = (e^{βu}/|ρ|) · Q(u)                                   (forme polaire)
  −2 Re(x^ρ/ρ) / √x = e^{(β−1/2)u} · H(u)  ; sur la ligne = H(u)  (enveloppe séparée)
  dS/du = −2 Re(e^{ρu})/u = −(2 e^{βu}/u) cos(T u)              (densité de comptage : fréquence T, phase 0, enveloppe e^{βu}/u)
Contacts (Im(x^ρ/ρ) = 0 ⟺ Q réel) : C_k = exp((arctan(T/β) + kπ)/T),  log C_{k+1} − log C_k = π/T.
Règle : aucun théorème sur S n'est transféré à Q ou H sans l'une de ces conversions.
"""
import math
from pathlib import Path

import numpy as np
import scipy.special as sp
from scipy.integrate import quad

HERE = Path(__file__).resolve().parent
EXP = HERE.parent
E345_DIR = EXP / "E345_HarmonicCollaborationFiveZeros"
E346_DIR = EXP / "E346_BilateralHarmonicRaccord"
DATA = EXP / "data" / "odlyzko_zeros1_first5000.txt"
FIG = HERE / "figures"
FIG.mkdir(exist_ok=True)
N_GAPS, N_ZEROS = 128, 5
CAT = ["#1f5fa8", "#d1742a", "#3f8f5a", "#8e4fb4", "#b5333d"]
T_CERT = [14.1347251417, 21.0220396388, 25.0108575801, 30.4248761259, 32.9350615877]


class Log:
    def __init__(self):
        self.rows = []

    def check(self, name, status, detail, depends=""):
        """depends ∈ {exact, mode, contacts, graphic} : de quoi dépend le résultat (mission §5)."""
        self.rows.append(dict(test=name, status=status, detail=detail, depends=depends))
        print(f"{status:16s} [{depends:8s}] {name} — {detail}")

    def counts(self):
        c = {}
        for r in self.rows:
            c[r["status"]] = c.get(r["status"], 0) + 1
        return c


# ----------------------------------------------------------------------------------------------------- arithmétique
def sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0] = b[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return [i for i in range(n + 1) if b[i]]


PRIMES = sieve(5000)
P = np.array(PRIMES[: N_GAPS + 1], dtype=float)
XMAX = float(P[-1])
GAPS = np.diff(P)
MID = np.sqrt(P[:-1] * P[1:])
ATOMS = sorted((q, k) for p in PRIMES if p <= 2 * XMAX for k in range(1, 20) for q in [p ** k] if q <= 2 * XMAX)
ATOM_X = np.array([a[0] for a in ATOMS], dtype=float)
ATOM_W = np.array([1.0 / a[1] for a in ATOMS])
ATOM_CUM = np.cumsum(ATOM_W)


def J0(x):
    """Escalier Σ_{p^k ≤ x} 1/k, valeur moyenne au saut."""
    x = np.asarray(x, dtype=float)
    below = np.searchsorted(ATOM_X, x, side="left")
    at = np.searchsorted(ATOM_X, x, side="right") - below
    val = np.where(below > 0, ATOM_CUM[np.maximum(below - 1, 0)], 0.0)
    half = np.where(at > 0, 0.5 * ATOM_W[np.minimum(below, len(ATOM_W) - 1)], 0.0)
    return val + half


def li(x):
    return sp.expi(np.log(np.asarray(x, dtype=float)))


def background_tail(x):
    lx = math.log(x)
    return quad(lambda s: 1.0 / ((x * x * math.exp(2 * s) - 1.0) * (lx + s)), 0.0, 60.0, epsabs=1e-14, limit=200)[0]


def F_background(x):
    x = np.atleast_1d(np.asarray(x, dtype=float))
    return li(x) - math.log(2.0) + np.array([background_tail(float(v)) for v in x])


# ----------------------------------------------------------------------------------------------- C. contribution exacte
def S(rho, x):
    """−2 Re Ei(ρ log x) = 2 Re E1(−ρ log x) (conjugué compris, compté une fois)."""
    return 2.0 * sp.exp1(-(rho * np.log(np.asarray(x, dtype=float)))).real


def S_density_u(rho, u):
    """dS/du = −2 e^{βu} cos(T u)/u (fréquence T, phase nulle, enveloppe e^{βu}/u)."""
    u = np.asarray(u, dtype=float)
    return -2.0 * np.exp(rho.real * u) * np.cos(rho.imag * u) / u


def tower(rho, x):
    """Terme exact x^ρ/ρ (ExactZeroSignal)."""
    return np.exp(rho * np.log(np.asarray(x, dtype=float))) / rho


# ----------------------------------------------------------------------------------------------- A/B. mode et Tour
def mode_params(rho):
    """(A, φ_H, φ_Q) : A = 2/|ρ|, φ_H = π − arg ρ, φ_Q = −arg ρ ; constants."""
    arg = math.atan2(rho.imag, rho.real)
    return 2.0 / abs(rho), math.pi - arg, -arg


def H_mode(rho, u):
    """Mode harmonique intrinsèque H(u) = A cos(T u + φ_H) ; = −2 Re(x^ρ/ρ)/√x sur la ligne."""
    A, phH, _ = mode_params(rho)
    return A * np.cos(rho.imag * np.asarray(u, dtype=float) + phH)


def Q_mode(rho, u):
    """Tour normalisée Q(u) = exp(i(T u + φ_Q)), |Q| = 1."""
    _, _, phQ = mode_params(rho)
    return np.exp(1j * (rho.imag * np.asarray(u, dtype=float) + phQ))


def envelope_u(rho, u):
    """Enveloppe du terme exact : e^{βu}/|ρ| (séparée du mode)."""
    return np.exp(rho.real * np.asarray(u, dtype=float)) / abs(rho)


def log_contact(beta, T, k):
    return (math.atan2(T, beta) + k * math.pi) / T


def contacts(beta, T, kmin, kmax):
    return {k: math.exp(log_contact(beta, T, k)) for k in range(kmin, kmax + 1)}


def density_zeros(T, kmin, kmax):
    """Extrema de S : cos(T u) = 0, u = (π/2 + kπ)/T (hauteur seule)."""
    return {k: math.exp((math.pi / 2 + k * math.pi) / T) for k in range(kmin, kmax + 1)}


# ----------------------------------------------------------------------------------------------- contrôles §7
def mandatory_controls(rho, u, log, tag):
    """|Q| = 1 ; d/du arg Q = T (phase déroulée) ; log C_{k+1} − log C_k = π/T ; A, T, β invariants en u ;
    conversions exact ↔ mode ↔ comptage."""
    Q = Q_mode(rho, u)
    e1 = float(np.max(np.abs(np.abs(Q) - 1.0)))
    ph = np.unwrap(np.angle(Q))
    dph = np.gradient(ph, u)
    e2 = float(np.max(np.abs(dph - rho.imag)))
    ks = range(-5, 60)
    steps = [log_contact(rho.real, rho.imag, k + 1) - log_contact(rho.real, rho.imag, k) for k in ks]
    e3 = float(max(abs(s - math.pi / rho.imag) for s in steps))
    # conversion : x^ρ/ρ = enveloppe · Q
    x = np.exp(u)
    e4 = float(np.max(np.abs(tower(rho, x) - envelope_u(rho, u) * Q)))
    # conversion : −2 Re(x^ρ/ρ)/√x = e^{(β−1/2)u} H(u)
    e5 = float(np.max(np.abs(-2.0 * tower(rho, x).real / np.sqrt(x) - np.exp((rho.real - 0.5) * u) * H_mode(rho, u))))
    # conversion : dS/du = −2 Re(e^{ρu})/u (différence finie sur S)
    uu = u[(u > 1.0)]
    h = 1e-5
    fd = (S(rho, np.exp(uu + h)) - S(rho, np.exp(uu - h))) / (2 * h)
    e6 = float(np.max(np.abs(fd - S_density_u(rho, uu))))
    # contacts = points où Q est réel : Im Q(log C_k) = 0
    e7 = float(max(abs(Q_mode(rho, log_contact(rho.real, rho.imag, k)).imag) for k in ks))
    ok = e1 < 1e-12 and e2 < 1e-6 and e3 < 1e-12 and e4 < 1e-9 and e5 < 1e-9 and e6 < 1e-6 and e7 < 1e-9
    log.check(f"controls_{tag}", "PASS" if ok else "FAIL",
              f"|Q|−1 max {e1:.1e} ; |d arg Q/du − T| max {e2:.1e} ; |Δlog C_k − π/T| max {e3:.1e} ; "
              f"|x^ρ/ρ − env·Q| {e4:.1e} ; |−2Re(x^ρ/ρ)/√x − e^((β−1/2)u)H| {e5:.1e} ; |S' − densité| {e6:.1e} ; |Im Q(C_k)| {e7:.1e}",
              depends="mode")
    return ok


ZEROS_ALL = np.loadtxt(DATA)
RHO_ALL = 0.5 + 1j * ZEROS_ALL
RHO = RHO_ALL[:N_ZEROS]
assert all(abs(ZEROS_ALL[i] - T_CERT[i]) < 1e-9 for i in range(5)), "hauteurs certifiées"


def write_csv(path, header, rows):
    Path(path).write_text(header + "\n" + "\n".join(rows) + "\n")
