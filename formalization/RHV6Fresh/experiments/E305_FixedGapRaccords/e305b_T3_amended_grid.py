"""E305b — amendement DÉCLARÉ du test T3 d'E305 (2026-10-15).
Défaut constaté : la grille de départ T ∈ [1, 200] fixée avant exécution ne couvre pas la hauteur de ζ n°100 (236,52) ;
T3 a donc échoué sur ce seul point (dβ = 0,17, dT = 200). Le résultat initial est conservé dans e305_metrics.json.
Amendement, fixé avant cette seconde exécution : grille T ∈ [1, 400], pas 0,02 ; tous les autres paramètres inchangés
(graine 305, rang n0 = 24, 600 écarts tirés, grille β ∈ {0,05, …, 0,95} sans la valeur vraie, critère < 1e-6).
Points testés : les mêmes que T3 + ζ n°300 (T ≈ 541,85 > 400, déclaré HORS couverture : son échec attendu est un
contrôle négatif du protocole, non compté dans le verdict)."""
import json, os
import numpy as np
from scipy import optimize
HERE = os.path.dirname(os.path.abspath(__file__))
M = json.load(open(os.path.join(HERE, "e305_metrics.json")))
T_zeta = np.loadtxt(os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt"))[:5000]
def primes_upto(N):
    s = np.ones(N + 1, bool); s[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]
U = np.log(primes_upto(100000).astype(float)); A, B = U[:-1], U[1:]; NG = len(A)
rng = np.random.default_rng(305)
rng.choice(NG, 200, replace=False)                      # même tirage que T1 (consommé pour reproduire `sub`)
sub = np.sort(rng.choice(np.arange(24, NG), 600, replace=False))
a3, b3 = A[sub], B[sub]
contrib = lambda rho, a, b: (np.exp(rho * b) - np.exp(rho * a)) / rho
Tgrid = np.arange(1.0, 400.0, 0.02); bgrid = np.arange(0.05, 0.96, 0.05)
def recover(y):
    best = (np.inf, None, None)
    for beta in bgrid:
        r_ = []
        for c in range(0, len(Tgrid), 2000):
            rh = beta + 1j * Tgrid[c:c + 2000, None]
            r_.append(np.linalg.norm(contrib(rh, a3[None], b3[None]) - y[None], axis=1))
        r_ = np.concatenate(r_) / np.linalg.norm(y); k = int(np.argmin(r_))
        if r_[k] < best[0]: best = (r_[k], beta, Tgrid[k])
    f = lambda v: np.linalg.norm(contrib(v[0] + 1j * v[1], a3, b3) - y) / np.linalg.norm(y)
    res = optimize.minimize(f, [best[1], best[2]], method="Nelder-Mead", options=dict(xatol=1e-12, fatol=1e-16, maxiter=20000))
    return res.x, res.fun
tests = {f"zeta_{k+1}": 0.5 + 1j * T_zeta[k] for k in (0, 1, 2, 9, 99)}
tests.update({f"DH_off_{i+1}": complex(*z) for i, z in enumerate(M["DH_off_zeros"])})
tests.update({k: complex(v["beta_true"], v["T_true"]) for k, v in M["T3"].items() if k.startswith("DH_on")})
tests["zeta_300_HORS_COUVERTURE"] = 0.5 + 1j * T_zeta[299]
out = {}; ok = True
for name, rho in tests.items():
    (bh, Th), fun = recover(contrib(rho, a3, b3))
    db, dT = abs(bh - rho.real), abs(Th - rho.imag)
    out[name] = dict(beta_true=rho.real, T_true=rho.imag, beta_hat=bh, T_hat=Th, dbeta=db, dT=dT, resid=fun)
    if "HORS" not in name: ok &= (db < 1e-6 and dT < 1e-6)
    print(name, f"dβ={db:.2e} dT={dT:.2e}")
M["T3b_amended_grid_1_400"] = out; M["T3b_verdict"] = "PASS" if ok else "FAIL"
json.dump(M, open(os.path.join(HERE, "e305_metrics.json"), "w"), indent=1, default=float)
print("T3b", M["T3b_verdict"])
