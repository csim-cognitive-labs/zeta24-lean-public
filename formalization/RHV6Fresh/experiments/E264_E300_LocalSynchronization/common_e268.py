#!/usr/bin/env python3
"""Module commun E268–E288 (campagne « synchronisation locale des 300 zéros », C126, 2026-10-14).

Conventions (identiques à E220 / E204 / E243) :
  * zéros : experiments/data/odlyzko_zeros1_first5000.txt ; 1–300 certifiés ON et exhaustifs HORS Lean (Arb, E174) ; 1–3
    démontrés ON dans Lean ; 301–5000 numériques publiés. Toute paire 1/2 ± d + iT est une PERTURBATION HYPOTHÉTIQUE,
    jamais un zéro de zêta.
  * canal de comptage J : C_{rho,n} = −2 Re[Ei(rho log p_{n+1}) − Ei(rho log p_n)], Ei(z) = −E1(−z) + i pi sgn(Im z) ;
    cible locale Delta J0_n = 1 + sum_{q^k in ]p_n,p_{n+1}[, k>=2} 1/k ; fond Delta li_n ; correctif
    R_n = −∫ dt/(t(t²−1) log t).
  * canal lissé psi (loi démontrée en Lean) : Cpsi_{rho,n} = 2 Re[−(q^rho − p^rho)/(rho (rho+1))].
  * canal psi brut (ψ − x) : Craw_{rho,n} = −2 Re[(q^rho − p^rho)/rho] (= −∂_β C_J, voir E274).
  * contacts de phase : C_k = exp((arctan(T/β) + kπ)/T) ; lambda = exp((arctan(T/β) − arctan 2T)/T).
"""
import os, math, time, json
import numpy as np
import mpmath as mp
from scipy.special import exp1
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
EXP = os.path.dirname(HERE)
FIG = os.path.join(HERE, "figures_E268_E288")
os.makedirs(FIG, exist_ok=True)
TS = np.loadtxt(os.path.join(EXP, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4"]
BLEU, ORANGE, VERT, JAUNE, ROSE = PAL
GRIS = "#777777"
plt.rcParams.update({"font.size": 9, "axes.grid": True, "grid.alpha": 0.3, "figure.dpi": 100})
AVERTISSEMENT = ("Les paires 1/2 ± d + iT sont des PERTURBATIONS HYPOTHÉTIQUES, jamais des zéros de zêta. "
                 "Zéros 1–300 : certifiés ON et exhaustifs hors Lean (Arb, E174) ; 1–3 : démontrés ON dans Lean ; "
                 "301–5000 : numériques publiés.")


def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


PR = sieve(10000)
NGAPS = 1000
P = PR[:NGAPS].astype(float)          # p_n
Q = PR[1:NGAPS + 1].astype(float)     # p_{n+1}
G = Q - P
A = np.log(P); B = np.log(Q)
M = np.sqrt(P * Q)                    # milieu géométrique

# puissances de premiers strictement dans ]p_n, p_{n+1}[, poids 1/k
PP = []
for p in PR:
    if p * p > Q[-1]:
        break
    q, k = p * p, 2
    while q < Q[-1]:
        PP.append((q, 1.0 / k)); q *= p; k += 1
PPq = np.array([a for a, _ in PP], float); PPw = np.array([w for _, w in PP])
DJ0 = np.ones(NGAPS)
NPOW = np.zeros(NGAPS, int)
for q, w in PP:
    i = np.searchsorted(P, q, side="right") - 1
    if 0 <= i < NGAPS and P[i] < q < Q[i]:
        DJ0[i] += w; NPOW[i] += 1


def li(x):
    return np.array([float(mp.li(v)) for v in np.atleast_1d(x)])


def corrR(p, q):
    return np.array([-float(mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [a, b])) for a, b in zip(np.atleast_1d(p), np.atleast_1d(q))])


_cache = os.path.join(HERE, "_fond_1000.npz")
if os.path.exists(_cache):
    _z = np.load(_cache); DLI = _z["DLI"]; RCOR = _z["RCOR"]
else:
    LIP = li(P); LIQ = li(Q); DLI = LIQ - LIP; RCOR = corrR(P, Q)
    np.savez(_cache, DLI=DLI, RCOR=RCOR)
TARGET_J = DJ0 - DLI - RCOR            # cible locale du canal J : sum_rho C_{rho,n}


def ei(z):
    z = np.asarray(z, dtype=complex)
    return -exp1(-z) + 1j * np.pi * np.sign(np.imag(z))


def rho_of(beta, T):
    return np.asarray(beta, float) + 1j * np.asarray(T, float)


def CJ(beta, T, a=A, b=B):
    """Contributions canal J ; beta, T scalaires ou vecteurs (zéros) ; retourne [zéros, écarts] ou [écarts]."""
    r = np.atleast_1d(rho_of(beta, T))[:, None]
    out = -2 * np.real(ei(r * b[None, :]) - ei(r * a[None, :]))
    return out[0] if np.ndim(beta) == 0 and np.ndim(T) == 0 else out


def CRAW(beta, T, a=A, b=B):
    r = np.atleast_1d(rho_of(beta, T))[:, None]
    out = -2 * np.real((np.exp(r * b[None, :]) - np.exp(r * a[None, :])) / r)
    return out[0] if np.ndim(beta) == 0 and np.ndim(T) == 0 else out


def CPSI(beta, T, a=A, b=B):
    r = np.atleast_1d(rho_of(beta, T))[:, None]
    out = 2 * np.real(-(np.exp(r * b[None, :]) - np.exp(r * a[None, :])) / (r * (r + 1)))
    return out[0] if np.ndim(beta) == 0 and np.ndim(T) == 0 else out


def CJ_matrix(N, beta=0.5, block=250):
    """Matrice [N zéros, 1000 écarts] du canal J, zéros ON de référence."""
    out = np.zeros((N, NGAPS))
    for k in range(0, N, block):
        Tb = TS[k:min(N, k + block)]
        out[k:k + len(Tb)] = CJ(np.full(len(Tb), beta), Tb)
    return out


def envelope_J(beta, a=A, b=B):
    """Enveloppe exacte 2 ∫_a^b e^{beta t}/t dt du canal J (|C| ≤ enveloppe)."""
    r = np.asarray(beta, float)
    return 2 * np.real(ei(r * b + 0j) - ei(r * a + 0j)) if False else 2 * (np.array([float(mp.ei(r * bb)) for bb in b]) - np.array([float(mp.ei(r * aa)) for aa in a]))


def contacts(beta, T, xmin=2.0, xmax=None):
    xmax = xmax or Q[-1]
    phi = math.atan(T / beta)
    kmin = math.ceil((T * math.log(xmin) - phi) / math.pi)
    kmax = math.floor((T * math.log(xmax) - phi) / math.pi)
    k = np.arange(kmin, kmax + 1)
    return k, np.exp((phi + k * math.pi) / T)


def lam(beta, T):
    return math.exp((math.atan(T / beta) - math.atan(2 * T)) / T)


def savefig(fig, name):
    fig.savefig(os.path.join(FIG, name + ".png"), dpi=200, bbox_inches="tight")
    fig.savefig(os.path.join(FIG, name + ".svg"), bbox_inches="tight")
    plt.close(fig)


def dumpjson(path, obj):
    def conv(o):
        if isinstance(o, (np.floating, np.integer)):
            return o.item()
        if isinstance(o, np.ndarray):
            return o.tolist()
        if isinstance(o, dict):
            return {str(k): conv(v) for k, v in o.items()}
        if isinstance(o, (list, tuple)):
            return [conv(v) for v in o]
        return o
    with open(path, "w") as f:
        json.dump(conv(obj), f, indent=1, ensure_ascii=False)


class Log:
    def __init__(self, path):
        self.path = path; self.lines = []; self.t0 = time.time()
    def __call__(self, *a):
        s = " ".join(str(x) for x in a); print(s); self.lines.append(s)
    def check(self, label, cond, detail=""):
        self(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
        return bool(cond)
    def close(self):
        self(f"\nTemps : {time.time() - self.t0:.1f} s")
        with open(self.path, "w") as f:
            f.write("\n".join(self.lines) + "\n")
