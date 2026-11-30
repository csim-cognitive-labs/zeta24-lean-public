"""E308 — inversion depuis les seuls premiers (protocole déclaré avant exécution).

P1  Entrées : crible d'Ératosthène seul. Aucune hauteur de zéro, aucune partie réelle connue n'entre dans la détection
    ni dans l'ajustement. Les zéros connus (mpmath.zetazero) ne servent QU'APRÈS estimation, en contrôle.
P2  Canaux : g(u) = ψ(e^u) − e^u + log 2π + ½ log(1 − e^{−2u})   (u = log x)  et  r(u) = π(e^u) − li(e^u) (contrôle).
P3  Détection : spectre de Σ Λ(n) n^{−σ} w(log n / log X) e^{−iT log n} moins le terme du pôle, pour σ ∈ {0,3; 0,5; 0,7; 0,9} ;
    une fréquence est retenue si elle est un pic pour les quatre σ (indépendance vis-à-vis de la pondération).
P4  Ajustement par moindres carrés de g(u)/e^u (échelle de Chebyshev démontrée, exposant 1 : aucune échelle √x imposée)
    sur u ∈ [log 10, log X_train], modes c_j e^{(β_j + iT_j)u} + conjugué, amplitudes complexes libres.
      A : (β_j, T_j) libres, départs β ∈ {0,25 ; 0,75} (jamais 1/2) ;  B : β commun libre, mêmes départs ;  C : β = 1/2 imposé.
P5  Hors échantillon : prédiction sur [X_train, X] avec X_train = X/10 ; erreurs relatives à e^u.
P6  Horizons X = 1e5, 1e6, 1e7, 1e8 ; K = 1, 3, 6 modes.
"""
import json, math, sys, time
import numpy as np
from scipy.optimize import least_squares
from scipy.signal import find_peaks
from scipy.special import expi
import mpmath as mp

OUT = sys.argv[1] if len(sys.argv) > 1 else "."
XMAX = 10**8
t0 = time.time()
sieve = np.ones(XMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XMAX**0.5) + 1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]; del sieve
# puissances de premiers et Λ
pp, lam = [primes.astype(np.float64)], [np.log(primes)]
for p in primes[primes <= int(XMAX**0.5)]:
    q = p * p
    while q <= XMAX:
        pp.append(np.array([q], float)); lam.append(np.array([math.log(p)])); q *= p
pp = np.concatenate(pp); lam = np.concatenate(lam)
o = np.argsort(pp); pp, lam = pp[o], lam[o]
cumL = np.cumsum(lam)
print(f"crible {len(primes)} premiers, {len(pp)} puissances, {time.time()-t0:.1f}s", flush=True)

def psi(x):
    k = np.searchsorted(pp, x, side="right"); return np.where(k > 0, cumL[np.maximum(k-1, 0)], 0.0)
def pi_(x):
    return np.searchsorted(primes, x, side="right").astype(float)

# écarts et résidus aux événements premiers (contrôle de construction)
gaps = np.diff(primes)
ev = primes[:200000]
res_ev = psi(ev.astype(float)) - ev
np.savetxt(f"{OUT}/e308_prime_events.csv", np.column_stack([ev[:-1], gaps[:199999], res_ev[:-1], np.diff(res_ev)]),
           delimiter=",", header="p_n,gap,psi_minus_x_at_p,variation_to_next", comments="", fmt="%.6f")

def gsig(u):
    x = np.exp(u); return psi(x) - x + math.log(2*math.pi) + 0.5*np.log1p(-np.exp(-2*u))
def rsig(u):
    x = np.exp(u); return pi_(x) - np.real(expi(u))

# ---------- P3 détection
def spectrum(X, sigma, Tgrid):
    m = pp <= X; n = pp[m]; L = lam[m]; ln = np.log(n); U = math.log(X)
    w = 0.5 * (1 - np.cos(2*math.pi*ln/U))      # fenêtre de Hann en log n
    a = L * n**(-sigma) * w
    S = np.zeros(len(Tgrid), complex)
    for i in range(0, len(Tgrid), 25):
        S[i:i+25] = (np.exp(-1j*np.outer(Tgrid[i:i+25], ln)) @ a)
    # terme du pôle : ∫_1^X t^{-σ} w(log t/U) t^{-iT} dt = ∫_0^U e^{(1-σ-iT)v} w(v/U) dv (quadrature)
    v = np.linspace(0, U, 20001); wv = 0.5*(1-np.cos(2*math.pi*v/U))
    P = np.array([np.trapezoid(np.exp((1-sigma-1j*T)*v)*wv, v) for T in Tgrid])
    return np.abs(S - P)

Tgrid = np.arange(5.0, 60.0, 0.01)
det = {}; SPEC = {}
for X in [10**5, 10**6, 10**7]:
    pk = {}
    for s in [0.3, 0.5, 0.7, 0.9]:
        A = spectrum(X, s, Tgrid); SPEC[(X, s)] = A
        idx, _ = find_peaks(A, prominence=0.15*A.max())
        pk[s] = Tgrid[idx]
    common = [t for t in pk[0.5] if all(np.min(np.abs(pk[s]-t)) < 0.15 for s in pk)]
    det[X] = {"common": [float(t) for t in common], **{f"sigma_{s}": [float(t) for t in pk[s]] for s in pk}}
    print("détection", X, np.round(common, 3), flush=True)

# ---------- P4 ajustement
def model(u, beta, T, c):
    out = np.zeros_like(u)
    for b, t, cc in zip(beta, T, c):
        out += 2*np.real(cc*np.exp((b+1j*t)*u))
    return out

def fit(u, y, T0, mode, beta_start):
    K = len(T0); eu = np.exp(-u)
    def unpack(p):
        if mode == "A": beta = p[:K]; T = p[K:2*K]; c = p[2*K:4*K:2] + 1j*p[2*K+1:4*K:2]
        elif mode == "B": beta = np.full(K, p[0]); T = p[1:K+1]; c = p[K+1::2] + 1j*p[K+2::2]
        else: beta = np.full(K, 0.5); T = p[:K]; c = p[K::2] + 1j*p[K+1::2]
        return beta, T, c
    def resid(p):
        b, T, c = unpack(p); return (y - model(u, b, T, c))*eu
    cinit = np.zeros(2*K); cinit[0::2] = -1.0/np.asarray(T0)*0  # amplitudes nulles au départ
    cinit[1::2] = 0.0
    if mode == "A": p0 = np.r_[np.full(K, beta_start), T0, cinit]
    elif mode == "B": p0 = np.r_[beta_start, T0, cinit]
    else: p0 = np.r_[T0, cinit]
    # amplitudes initiales par moindres carrés linéaires à exposant de départ
    b0 = 0.5 if mode == "C" else beta_start
    M = np.column_stack(sum([[np.exp(b0*u)*np.cos(t*u)*eu*2, -np.exp(b0*u)*np.sin(t*u)*eu*2] for t in T0], []))
    lin = np.linalg.lstsq(M, y*eu, rcond=None)[0]
    off = {"A": 2*K, "B": K+1, "C": K}[mode]; p0[off:] = lin
    lo = np.full_like(p0, -np.inf); hi = np.full_like(p0, np.inf)
    if mode == "A": lo[:K] = 0.0; hi[:K] = 1.0
    if mode == "B": lo[0] = 0.0; hi[0] = 1.0
    r = least_squares(resid, p0, bounds=(lo, hi), x_scale="jac", max_nfev=4000)
    b, T, c = unpack(r.x)
    # incertitude : covariance (J^T J)^-1 σ²
    J = r.jac; dof = max(1, len(u)-len(r.x)); s2 = np.sum(r.fun**2)/dof
    try: cov = np.linalg.pinv(J.T @ J)*s2; sd = np.sqrt(np.abs(np.diag(cov)))
    except Exception: sd = np.full(len(r.x), np.nan)
    sdb = sd[:K] if mode == "A" else (np.full(K, sd[0]) if mode == "B" else np.zeros(K))
    sdT = sd[K:2*K] if mode == "A" else (sd[1:K+1] if mode == "B" else sd[:K])
    return dict(beta=b.tolist(), T=T.tolist(), c=[[z.real, z.imag] for z in c], sd_beta=sdb.tolist(), sd_T=sdT.tolist(),
                rms_in=float(np.sqrt(np.mean(r.fun**2))), cost=float(r.cost), nparams=len(r.x))

ZK = [float(mp.zetazero(k).imag) for k in range(1, 11)]   # CONTRÔLE seulement, après estimation
rows = []; results = {"detection": det, "control_zeros_T": ZK}
for X in [10**5, 10**6, 10**7, 10**8]:
    U = math.log(X); Ut = math.log(X/10)
    u_in = np.arange(math.log(10), Ut, 2e-4); u_out = np.arange(Ut, U, 2e-4)
    y_in, y_out = gsig(u_in), gsig(u_out)
    Tdet = det[min(X, 10**7)]["common"]
    for K in [1, 3, 6]:
        if len(Tdet) < K: continue
        T0 = np.array(Tdet[:K])
        for mode in ["A", "B", "C"]:
            best = None
            for bs in ([0.25, 0.75] if mode != "C" else [None]):
                f = fit(u_in, y_in, T0, mode, bs if bs is not None else 0.5)
                if best is None or f["cost"] < best["cost"]: best = f; best["beta_start"] = bs
            b, T = np.array(best["beta"]), np.array(best["T"]); c = np.array([complex(*z) for z in best["c"]])
            pred = model(u_out, b, T, c)
            rms_out = float(np.sqrt(np.mean(((y_out - pred)*np.exp(-u_out))**2)))
            rms_out_null = float(np.sqrt(np.mean((y_out*np.exp(-u_out))**2)))
            best.update(X=X, K=K, mode=mode, rms_out=rms_out, rms_out_null=rms_out_null)
            rows.append(best)
            print(f"X={X:.0e} K={K} {mode}: β={np.round(b,4)} T={np.round(T,4)} rms_in={best['rms_in']:.3e} "
                  f"rms_out={rms_out:.3e} (nul {rms_out_null:.3e})", flush=True)
results["fits"] = rows
# contrôle du canal de comptage : mêmes pics ?
results["runtime_s"] = time.time()-t0
json.dump(results, open(f"{OUT}/e308_results.json", "w"), indent=1)
import csv
with open(f"{OUT}/e308_fits.csv", "w", newline="") as fh:
    wr = csv.writer(fh); wr.writerow(["X", "K", "mode", "j", "beta", "sd_beta", "T", "sd_T", "T_control", "beta_control",
                                      "rms_in", "rms_out", "rms_out_null", "beta_start"])
    for r in rows:
        for j in range(r["K"]):
            wr.writerow([r["X"], r["K"], r["mode"], j+1, r["beta"][j], r["sd_beta"][j], r["T"][j], r["sd_T"][j], ZK[j], 0.5,
                         r["rms_in"], r["rms_out"], r["rms_out_null"], r["beta_start"]])

# figures
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
fig, ax = plt.subplots(figsize=(10, 4))
for s, col in zip([0.3, 0.5, 0.7, 0.9], ["#1f77b4", "#2ca02c", "#ff7f0e", "#d62728"]):
    Aa = SPEC[(10**7, s)]; ax.plot(Tgrid, Aa/Aa.max(), color=col, lw=1, label=f"σ = {s}")
for t in det[10**7]["common"]: ax.axvline(t, color="0.6", lw=0.6, ls=":")
ax.set_xlabel("T"); ax.set_ylabel("|spectre premier − pôle| (normalisé au max)")
ax.set_title("E308 — détection depuis les premiers seuls (X = 1e7) ; pointillés : pics communs aux quatre σ")
ax.legend(); fig.tight_layout(); fig.savefig(f"{OUT}/e308_fig1_prime_spectrum.png", dpi=130)
fig, ax = plt.subplots(1, 2, figsize=(11, 4))
for mode, mk in zip("ABC", "osd"):
    xs = [r["X"] for r in rows if r["mode"] == mode and r["K"] == 3]
    ax[0].loglog(xs, [r["rms_out"] for r in rows if r["mode"] == mode and r["K"] == 3], mk+"-", label=mode)
    ax[1].semilogx([r["X"] for r in rows if r["mode"] == mode and r["K"] == 1],
                   [r["beta"][0] for r in rows if r["mode"] == mode and r["K"] == 1], mk+"-", label=mode)
ax[0].loglog(xs, [r["rms_out_null"] for r in rows if r["mode"] == "C" and r["K"] == 3], "k:", label="modèle nul")
ax[0].set_xlabel("horizon X"); ax[0].set_ylabel("erreur hors échantillon / x"); ax[0].legend(); ax[0].set_title("K = 3")
ax[1].axhline(0.5, color="0.6", ls=":"); ax[1].set_xlabel("horizon X"); ax[1].set_ylabel("β estimé, mode 1"); ax[1].legend()
ax[1].set_title("K = 1"); fig.tight_layout(); fig.savefig(f"{OUT}/e308_fig2_ABC_horizons.png", dpi=130)
print("fin", time.time()-t0)
