"""E308b — amendement DÉCLARÉ après lecture de E308 : l'ajustement de E308 pondère par e^{−u} (échelle de Chebyshev) et se
trouve dominé par les petites abscisses ; les estimations ne dépendent alors presque plus de l'horizon. E308b fait varier la
pondération x^{−θ}, θ ∈ {1/2, 3/4, 1}, ajuste sur une FENÊTRE [X/1000, X/10] et prédit sur [X/10, X], avec K = 6 et K = 13
modes (toutes les fréquences détectées par E308, aucune hauteur connue). Les choix de θ sont tous présentés : θ = 1/2 n'est
pas privilégié (le présenter seul serait un biais vers la ligne). Zéros connus : contrôle après estimation seulement."""
import json, math, sys
import numpy as np
from scipy.optimize import least_squares
import mpmath as mp
exec(open("e308_prime_only_inversion.py").read().split("# ---------- P3 détection")[0].split("# écarts et résidus")[0])
det = json.load(open("e308_results.json"))["detection"]["10000000"]["common"]
ZK = [float(mp.zetazero(k).imag) for k in range(1, 14)]
def gsig(u):
    x = np.exp(u); return psi(x) - x + math.log(2*math.pi) + 0.5*np.log1p(-np.exp(-2*u))
def model(u, beta, T, c):
    out = np.zeros_like(u)
    for b, t, cc in zip(beta, T, c): out += 2*np.real(cc*np.exp((b+1j*t)*u))
    return out
def fit(u, y, T0, mode, bs, theta):
    K = len(T0); w = np.exp(-theta*u)
    def unpack(p):
        if mode == "A": return p[:K], p[K:2*K], p[2*K::2]+1j*p[2*K+1::2]
        if mode == "B": return np.full(K, p[0]), p[1:K+1], p[K+1::2]+1j*p[K+2::2]
        return np.full(K, 0.5), p[:K], p[K::2]+1j*p[K+1::2]
    b0 = 0.5 if mode == "C" else bs
    M = np.column_stack(sum([[2*np.exp(b0*u)*np.cos(t*u)*w, -2*np.exp(b0*u)*np.sin(t*u)*w] for t in T0], []))
    lin = np.linalg.lstsq(M, y*w, rcond=None)[0]
    p0 = {"A": np.r_[np.full(K, bs), T0, lin], "B": np.r_[bs, T0, lin], "C": np.r_[T0, lin]}[mode]
    lo = np.full_like(p0, -np.inf); hi = np.full_like(p0, np.inf)
    if mode == "A": lo[:K], hi[:K] = 0, 1
    if mode == "B": lo[0], hi[0] = 0, 1
    r = least_squares(lambda p: (y - model(u, *unpack(p)))*w, p0, bounds=(lo, hi), x_scale="jac", max_nfev=3000)
    J = r.jac; s2 = np.sum(r.fun**2)/max(1, len(u)-len(r.x))
    sd = np.sqrt(np.abs(np.diag(np.linalg.pinv(J.T@J)*s2)))
    b, T, c = unpack(r.x)
    sdb = sd[:K] if mode == "A" else (np.full(K, sd[0]) if mode == "B" else np.zeros(K))
    return b, T, c, sdb, r.cost
rows = []
for X in [10**6, 10**7, 10**8]:
    uin = np.arange(math.log(X/1000), math.log(X/10), 1e-4); uout = np.arange(math.log(X/10), math.log(X), 1e-4)
    yin, yout = gsig(uin), gsig(uout)
    for theta in [0.5, 0.75, 1.0]:
        wout = np.exp(-theta*uout); null = math.sqrt(np.mean((yout*wout)**2))
        for K in [6, 13]:
            T0 = np.array(det[:K])
            for mode in "ABC":
                best = None
                for bs in ([0.25, 0.75] if mode != "C" else [0.5]):
                    f = fit(uin, yin, T0, mode, bs, theta)
                    if best is None or f[4] < best[4]: best = f
                b, T, c, sdb, cost = best
                out = math.sqrt(np.mean(((yout - model(uout, b, T, c))*wout)**2))
                # coefficient comparé à −1/ρ (contrôle a posteriori : le coefficient explicite vaut −1/ρ par membre)
                cref = np.array([-1/complex(0.5, z) for z in ZK[:K]])
                rows.append(dict(X=X, theta=theta, K=K, mode=mode, beta=b.tolist(), sd_beta=sdb.tolist(), T=T.tolist(),
                                 dT=(np.array(T)-np.array(ZK[:K])).tolist(), coef_rel_err=(np.abs(c-cref)/np.abs(cref)).tolist(),
                                 rms_out=out, rms_null=null, gain=1-out/null))
                print(f"X={X:.0e} θ={theta} K={K} {mode}: β1={b[0]:.4f}±{sdb[0]:.4f} β med={np.median(b):.4f} "
                      f"β min/max={b.min():.3f}/{b.max():.3f} |ΔT|max={np.max(np.abs(np.array(T)-ZK[:K])):.4f} "
                      f"gain hors éch.={1-out/null:+.3f}", flush=True)
json.dump(rows, open("e308b_results.json", "w"), indent=1)
import csv
with open("e308b_fits.csv", "w", newline="") as fh:
    wr = csv.writer(fh); wr.writerow(["X", "theta", "K", "mode", "j", "beta", "sd_beta", "T", "T_minus_control", "coef_rel_err_vs_minus_inv_rho", "rms_out", "rms_null", "gain"])
    for r in rows:
        for j in range(r["K"]):
            wr.writerow([r["X"], r["theta"], r["K"], r["mode"], j+1, r["beta"][j], r["sd_beta"][j], r["T"][j], r["dT"][j],
                         r["coef_rel_err"][j], r["rms_out"], r["rms_null"], r["gain"]])
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
fig, axs = plt.subplots(1, 3, figsize=(14, 4), sharey=True)
for ax, th in zip(axs, [0.5, 0.75, 1.0]):
    for X, mk in zip([10**6, 10**7, 10**8], "osd"):
        r = [q for q in rows if q["X"] == X and q["theta"] == th and q["K"] == 13 and q["mode"] == "A"][0]
        ax.errorbar(np.arange(1, 14)+0.1*math.log10(X)-0.7, r["beta"], yerr=r["sd_beta"], fmt=mk, ms=4, label=f"X = 1e{int(math.log10(X))}")
    ax.axhline(0.5, color="0.6", ls=":"); ax.set_title(f"mode A, K = 13, pondération x^(−{th})"); ax.set_xlabel("rang du mode")
axs[0].set_ylabel("β estimé (± écart-type d'ajustement)"); axs[0].legend(); fig.tight_layout(); fig.savefig("e308_fig3_beta_by_mode_weighting.png", dpi=130)
