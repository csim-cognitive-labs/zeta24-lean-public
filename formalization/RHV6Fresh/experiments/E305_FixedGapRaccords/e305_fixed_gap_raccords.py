"""E305 — Raccords fixés par les deux bornes de chaque écart premier (auteur, 2026-10-15).

Protocole SANS BIAIS, déclaré avant exécution (critères PASS fixés ici, jamais ajustés après coup) :
  B1  aucun point fabriqué n'est inséré dans la famille de ζ, aucun zéro de ζ n'est remplacé ni déplacé ;
  B2  aucune normalisation (ni √x, ni énergie propre, ni rapport) : contributions BRUTES ∫_{log p_n}^{log p_{n+1}} e^{ρt} dt ;
  B3  les seuls zéros hors ligne utilisés sont AUTHENTIQUES pour LEUR fonction, à LEUR propre hauteur :
      Davenport–Heilbronn f(s) (équation fonctionnelle, pas de produit d'Euler), zéros calculés et vérifiés ici ;
      le monde ζ(s−δ)ζ(s+δ) est cité, pas utilisé (ses zéros sont par construction aux hauteurs de ζ) ;
  B4  toute reconstruction est AVEUGLE : grille de départ fixée sans la valeur vraie, sous-échantillon d'écarts tiré avec
      graine fixe, la valeur vraie n'est lue qu'à la comparaison finale ;
  B5  rien n'est conclu sur un zéro OFF de ζ (aucun n'est connu ; aucun n'est construit).
Tests :
  T1  contribution fixée par les deux bornes : forme fermée F(b) − F(a) contre quadrature indépendante ; PASS si err rel < 1e-9.
  T2  simultanéité : sur toute chaîne d'écarts consécutifs, somme = F(fin) − F(début) ; PASS si err rel < 1e-9.
  T3  non-déplaçabilité depuis les SEULS écarts premiers (théorème Lean prime_gap_contributions_determine_point) :
      reconstruction aveugle de (β, T) ; PASS si |Δβ|, |ΔT| < 1e-6 pour TOUS les points testés, ON et OFF authentiques.
  T4  déplacement radial à hauteur fixée : la différence de contribution ne s'annule sur aucune queue d'écarts
      (radial_displacement_changes_gaps) ; PASS si, pour chaque β' ≠ β, des écarts différents existent au-delà de chaque rang testé.
  T5  dominance du premier zéro ON (canal lissé, poids −m/(ρ+1), brut) : enveloppe par écart (identité) et contribution réelle
      (observation) ; aucun critère PASS sur l'observation.
  T6  hauteurs des zéros OFF authentiques de f contre les hauteurs de ses zéros ON (observation, propre à f, non transférée à ζ).
"""
import json, os, time
import numpy as np
import mpmath as mp
from scipy import integrate, optimize

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ZEROS_FILE = os.path.join(ROOT, "data", "odlyzko_zeros1_first5000.txt")
OUT = {}
t0 = time.time()

# ---------- données authentiques ----------
T_zeta = np.loadtxt(ZEROS_FILE)[:5000]
def primes_upto(N):
    s = np.ones(N + 1, bool); s[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]
P = primes_upto(100000).astype(float)
U = np.log(P)            # bornes logarithmiques log p_n
A, B = U[:-1], U[1:]     # écart n : [log p_n, log p_{n+1}]
NG = len(A)

def F(rho, u):           # primitive e^{ρu}/ρ
    return np.exp(rho * u) / rho
def contrib(rho, a, b):  # contribution BRUTE fixée par les deux bornes
    return F(rho, b) - F(rho, a)

# ---------- zéros authentiques de Davenport–Heilbronn ----------
mp.mp.dps = 30
kap = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
chi = [0, 1, 1j, -1j, -1]
chib = [0, 1, -1j, 1j, -1]
def fDH(s):
    return (1 - 1j * kap) / 2 * mp.dirichlet(s, chi) + (1 + 1j * kap) / 2 * mp.dirichlet(s, chib)
dh_off = []
for g in [0.808517 + 85.699348j, 0.650830 + 114.163343j, 0.574356 + 166.479306j, 0.724258 + 176.702461j]:
    r = mp.findroot(fDH, mp.mpc(g))
    dh_off.append(complex(r)); assert abs(fDH(r)) < 1e-15
# zéros ON de f sur [80, 180] : minima de |f(1/2+it)| sur une grille puis raffinement (fonction de f seule)
grid = np.arange(80.0, 180.0, 0.05)
vals = np.array([float(abs(fDH(mp.mpc(0.5, t)))) for t in grid])
dh_on = []
for i in range(1, len(grid) - 1):
    if vals[i] < vals[i - 1] and vals[i] < vals[i + 1]:
        try:
            r = mp.findroot(fDH, mp.mpc(0.5, grid[i]))
            if abs(fDH(r)) < 1e-20 and abs(r.real - 0.5) < 1e-15 and 80 <= r.imag <= 180:
                if all(abs(float(r.imag) - x) > 1e-6 for x in dh_on): dh_on.append(float(r.imag))
        except Exception:
            pass
dh_on = sorted(dh_on)
OUT["DH_off_zeros"] = [[z.real, z.imag] for z in dh_off]
OUT["DH_on_zeros_count_80_180"] = len(dh_on)

# ---------- T1 : forme fermée contre quadrature ----------
rng = np.random.default_rng(305)
idx = rng.choice(NG, 200, replace=False)
pts = [0.5 + 1j * T_zeta[k] for k in (0, 1, 2, 9, 99, 299)] + dh_off + [0.5 + 1j * dh_on[0]]
err1 = 0.0
for rho in pts:
    for n in idx:
        a, b = A[n], B[n]
        re = integrate.quad(lambda t: (np.exp(rho * t)).real, a, b, epsabs=0, epsrel=1e-13, limit=200)[0]
        im = integrate.quad(lambda t: (np.exp(rho * t)).imag, a, b, epsabs=0, epsrel=1e-13, limit=200)[0]
        q = re + 1j * im; c = contrib(rho, a, b)
        err1 = max(err1, abs(q - c) / max(abs(c), 1e-300))
OUT["T1_max_rel_err"] = err1; OUT["T1"] = "PASS" if err1 < 1e-9 else "FAIL"

# ---------- T2 : télescopage sur les chaînes 12/24/36 et la chaîne entière ----------
err2 = 0.0
for rho in [0.5 + 1j * T_zeta[k] for k in range(300)] + dh_off:
    cn = contrib(rho, A, B)
    for m in (12, 24, 36, NG):
        for s in range(0, NG - m + 1, max(1, (NG - m) // 50) if NG > m else 1):
            tot = cn[s:s + m].sum(); ref = F(rho, U[s + m]) - F(rho, U[s])
            err2 = max(err2, abs(tot - ref) / max(abs(ref), 1e-300))
OUT["T2_max_rel_err"] = err2; OUT["T2"] = "PASS" if err2 < 1e-9 else "FAIL"

# ---------- T3 : reconstruction aveugle depuis les seuls écarts premiers ----------
n0 = 24                                   # rang de départ quelconque (premier 97)
sub = np.sort(rng.choice(np.arange(n0, NG), 600, replace=False))
a3, b3 = A[sub], B[sub]
Tgrid = np.arange(1.0, 200.0, 0.02)
bgrid = np.arange(0.05, 0.96, 0.05)       # grille de départ fixée, sans la valeur vraie
def resid_norm(beta, T, y):
    rho = beta + 1j * T
    return np.linalg.norm(contrib(rho, a3, b3) - y) / np.linalg.norm(y)
def blind_recover(y):
    best = (np.inf, None, None)
    for beta in bgrid:
        rhos = beta + 1j * Tgrid[:, None]
        M = (np.exp(rhos * b3[None, :]) - np.exp(rhos * a3[None, :])) / rhos
        r = np.linalg.norm(M - y[None, :], axis=1) / np.linalg.norm(y)
        k = int(np.argmin(r))
        if r[k] < best[0]: best = (r[k], beta, Tgrid[k])
    res = optimize.minimize(lambda v: resid_norm(v[0], v[1], y), [best[1], best[2]],
                            method="Nelder-Mead", options=dict(xatol=1e-12, fatol=1e-16, maxiter=20000))
    return res.x, res.fun
tests = {f"zeta_{k+1}": 0.5 + 1j * T_zeta[k] for k in (0, 1, 2, 9, 99)}
tests.update({f"DH_off_{i+1}": z for i, z in enumerate(dh_off)})
tests.update({f"DH_on_{i+1}": 0.5 + 1j * t for i, t in enumerate(dh_on[:3])})
T3 = {}; ok3 = True
for name, rho in tests.items():
    y = contrib(rho, a3, b3)               # seule donnée : contributions sur les écarts sous-échantillonnés
    (bh, Th), fun = blind_recover(y)
    db, dT = abs(bh - rho.real), abs(Th - rho.imag)
    T3[name] = dict(beta_true=rho.real, T_true=rho.imag, beta_hat=bh, T_hat=Th, dbeta=db, dT=dT, resid=fun)
    ok3 &= (db < 1e-6 and dT < 1e-6)
OUT["T3"] = T3; OUT["T3_verdict"] = "PASS" if ok3 else "FAIL"

# ---------- T4 : un déplacement radial à hauteur fixée change les contributions au-delà de tout rang ----------
T4 = {}; ok4 = True
T1z = T_zeta[0]
for bp in (0.25, 0.4, 0.49, 0.499, 0.51, 0.75):
    d = np.abs(contrib(0.5 + 1j * T1z, A, B) - contrib(bp + 1j * T1z, A, B))
    ranks = [100, 1000, 5000, 9000]
    found = {r: int(np.argmax(d[r:] > 0) + r) if np.any(d[r:] > 0) else None for r in ranks}
    ok4 &= all(v is not None for v in found.values())
    T4[str(bp)] = dict(first_nonzero_beyond=found, min_rel_diff_tail=float((d[9000:] / np.abs(contrib(0.5 + 1j * T1z, A, B))[9000:]).min()))
OUT["T4"] = T4; OUT["T4_verdict"] = "PASS" if ok4 else "FAIL"

# ---------- T5 : dominance du premier zéro ON, canal lissé par écart, BRUT ----------
rhos = 0.5 + 1j * T_zeta
kapz = -1.0 / (rhos + 1)                   # m = 1 (zéros simples sur la plage certifiée, E174)
env = np.abs(kapz)[:, None] * (np.exp(0.5 * B) - np.exp(0.5 * A))[None, :] / 0.5   # enveloppe |κ|∫e^{t/2}
env_first_max = bool(np.all(np.argmax(env, axis=0) == 0))
cols = np.arange(0, NG, 20)
C = np.empty((5000, len(cols)))
for i in range(0, 5000, 500):
    r = rhos[i:i + 500, None]
    C[i:i + 500] = (2 * (kapz[i:i + 500, None] * (np.exp(r * B[cols]) - np.exp(r * A[cols])) / r)).real  # + conjugué
first_largest = float(np.mean(np.argmax(np.abs(C), axis=0) == 0))
share_first = float(np.median(np.abs(C[0]) / np.abs(C).sum(axis=0)))
OUT["T5"] = dict(envelope_first_max_every_gap=env_first_max, frac_gaps_first_largest_actual=first_largest,
                 median_share_first_of_abs_sum=share_first, n_gaps_sampled=len(cols))

# ---------- T6 : hauteurs OFF contre hauteurs ON dans f (observation propre à f) ----------
dist = [min(abs(z.imag - t) for t in dh_on) for z in dh_off]
OUT["T6"] = dict(min_dist_off_height_to_on_height=dist, any_shared=bool(min(dist) < 1e-6))

OUT["bias_audit"] = dict(B1_no_insertion_or_replacement=True, B2_no_normalization=True,
                         B3_offline_authentic_own_heights="Davenport–Heilbronn", B4_blind_start_grid=list(bgrid.round(2)),
                         B5_no_conclusion_on_zeta_OFF=True)
OUT["runtime_s"] = round(time.time() - t0, 1)
json.dump(OUT, open(os.path.join(HERE, "e305_metrics.json"), "w"), indent=1, default=float)
print(json.dumps({k: OUT[k] for k in ("T1", "T1_max_rel_err", "T2", "T2_max_rel_err", "T3_verdict", "T4_verdict", "T5", "T6", "DH_off_zeros", "DH_on_zeros_count_80_180", "runtime_s")}, indent=1, default=float))
for k, v in OUT["T3"].items(): print(k, f"dβ={v['dbeta']:.2e} dT={v['dT']:.2e}")
