#!/usr/bin/env python3
"""Vérification indépendante d'E328 (mpmath, 30 chiffres) : branche de Ei, canaux J et pi, complément avec 3 et 5000 zéros."""
import mpmath as mp, numpy as np, json
from pathlib import Path
from scipy.special import expi
mp.mp.dps = 30
ROOT = Path(__file__).resolve().parents[1]
Z = [mp.mpf(l.split()[0]) for l in (ROOT/"data/odlyzko_zeros1_first5000.txt").read_text().split("\n") if l.strip()]
def corr(y):   # -log 2 + ∫_y^∞ dt/(t(t²-1)log t) = -log2 + Σ E1(2k log y)
    return -mp.log(2) + mp.quad(lambda t: 1/(t*(t*t-1)*mp.log(t)), [y, mp.inf])
def F(y): return mp.li(y) + corr(y)
def b(T, y): return -2*mp.re(mp.ei(mp.mpc(0.5, T)*mp.log(y)))
def Jexact(y):
    s = mp.mpf(0)
    for p in range(2, int(y)+1):
        if all(p % d for d in range(2, int(p**0.5)+1)):
            q, k = p, 1
            while q <= y:
                s += (mp.mpf(1)/2 if q == y else 1)/k
                q *= p; k += 1
    return s
out = {}
x0 = mp.mpf("10.25")
b3 = [b(T, x0) for T in Z[:3]]
out["b_x0_mpmath"] = [float(v) for v in b3]
out["b_x0_scipy"] = [float(-2*np.real(expi((0.5+1j*float(T))*np.log(10.25)))) for T in Z[:3]]
J0 = Jexact(x0); Fx = F(x0)
out["J0_x0"] = float(J0); out["F_x0"] = float(Fx)
out["complement_3"] = float(J0 - Fx - sum(b3))
# convergence du complément avec N zéros (scipy, vectorisé)
Tn = np.array([float(t) for t in Z]); u = float(mp.log(x0))
bn = -2*np.real(expi((0.5+1j*Tn)*u))
out["complement_N"] = {N: float(J0 - Fx) - float(bn[:N].sum()) for N in (3, 10, 100, 1000, 5000)}
print(json.dumps(out, indent=1))
(Path(__file__).parent/"e328_verification.json").write_text(json.dumps(out, indent=1))
