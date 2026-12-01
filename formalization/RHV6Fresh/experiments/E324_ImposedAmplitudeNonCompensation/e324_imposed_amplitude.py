#!/usr/bin/env python3
"""E324 — amplitude IMPOSÉE par les écarts premiers au zéro k (non-compensation), lue sans calibration.

Objet mesuré : la contribution PROPRE du vrai zéro k (paire conjuguée comptée une fois) au reste lissé des premiers
R(x) = Σ_{n<x} Λ(n)(1 − n/x) − fond, sur chaque écart premier [p_n, p_{n+1}] (définition de `smoothedRemainder`).
Ce n'est pas une rencontre collective.

Série imposée : I_k(n) = ΔR(n) − Σ_{j≠k} Δc_j(n), c_j(x) = −2 Re(x^ρ_j /(ρ_j(ρ_j+1))) (terme lissé exact, m = 1, conjugué compté une fois),
j parcourant les 5000 zéros publiés (Odlyzko) ; aucun zéro fabriqué ni remplacé ; aucune normalisation par √x ; aucune calibration
sur un contrôle ON dans la lecture de β. Lecture : I_k seule, base x^{1/2+iT_k} (choix de base, pas une calibration), amplitude complexe libre,
exposant libre (projection variable) et amplitudes par demi-tours (fenêtres de largeur π/T_k en log x).
Le monde témoin ζ(s−δ)ζ(s+δ) n'est qu'un filtre de la procédure.
"""
import json, math, os, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt")
XMAX = int(float(os.environ.get("E324_X", "1e6")))
XMIN = 1000
KM = 20
DELTA = 0.1
LOG = []
RES = {"PASS": 0, "FAIL": 0}
LD = np.longdouble


def check(label, cond, detail=""):
    RES["PASS" if cond else "FAIL"] += 1
    s = f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}"; LOG.append(s); print(s, flush=True)


def note(label, detail):
    s = f"- {label} : MESURE — {detail}"; LOG.append(s); print(s, flush=True)


TS = np.loadtxt(DATA)
NZ = len(TS)
# ---------------- crible, Λ
sv = np.ones(XMAX + 1, dtype=bool); sv[:2] = False
for i in range(2, int(XMAX ** 0.5) + 1):
    if sv[i]:
        sv[i * i::i] = False
primes = np.nonzero(sv)[0]
lam = np.zeros(XMAX + 1)
lam[primes] = np.log(primes)
for p in primes[primes <= int(XMAX ** 0.5)]:
    q = int(p) * int(p)
    while q <= XMAX:
        lam[q] = math.log(p); q *= int(p)
mm = np.arange(XMAX + 1, dtype=np.float64)
P = primes[(primes >= XMIN)].astype(np.float64)
Pi = P.astype(np.int64)
U = np.log(P)
gap = np.diff(P)
print(f"crible {len(primes)} premiers ; {len(P)} premiers retenus ; {time.time() - T0:.1f}s", flush=True)


def smoothed_sum(weights):
    """Σ_{n<p} w(n)(1 − n/p) aux premiers p retenus (longdouble)."""
    c0 = np.cumsum(weights.astype(LD)); c1 = np.cumsum((weights * mm).astype(LD))
    return c0[Pi - 1] - c1[Pi - 1] / P.astype(LD)


mp.mp.dps = 20
c_zeta0 = -float(mp.zeta(0, derivative=1) / mp.zeta(0))
c_zm1 = float(mp.zeta(-1, derivative=1) / mp.zeta(-1))


def background_zeta(x):
    triv = sum(-x ** (-2.0 * k) / (2 * k * (2 * k - 1)) for k in range(1, 4))
    return x / 2 + c_zeta0 + c_zm1 / x + triv


Rz = smoothed_sum(lam).astype(np.float64) if False else None
S_z = smoothed_sum(lam)
R_zeta = (S_z - LD(0)).astype(LD) - background_zeta(P.astype(LD))
# monde témoin : poids Λ(n)(n^δ + n^{−δ}) ; pôles en 1 ± δ, constantes F(0), F(−1)
wW = lam * (mm ** DELTA + np.where(mm > 0, mm, 1) ** (-DELTA)); wW[0] = 0
S_w = smoothed_sum(wW)
F0 = float(-mp.zeta(-DELTA, derivative=1) / mp.zeta(-DELTA) - mp.zeta(DELTA, derivative=1) / mp.zeta(DELTA))
Fm1 = float(-mp.zeta(-1 - DELTA, derivative=1) / mp.zeta(-1 - DELTA) - mp.zeta(-1 + DELTA, derivative=1) / mp.zeta(-1 + DELTA))


def background_W(x):
    d = DELTA
    return x ** (1 + d) / ((1 + d) * (2 + d)) + x ** (1 - d) / ((1 - d) * (2 - d)) + F0 - Fm1 / x


R_wit = S_w - background_W(P.astype(LD))

# ---------------- contributions des zéros publiés, aux premiers retenus
def contrib(rho, uu):
    """c(x) = −2 Re(x^ρ/(ρ(ρ+1))) pour un ou plusieurs ρ (tableau), x = exp(uu)."""
    return -2.0 * np.real(np.exp(np.outer(rho, uu)) / (rho * (rho + 1))[:, None])


def zero_sum(shifts, kmax):
    tot = np.zeros(len(U)); keep = {}
    CH = 100
    for a in range(0, NZ, CH):
        T = TS[a:a + CH]
        for sh in shifts:
            c = contrib(0.5 + sh + 1j * T, U)
            tot += c.sum(0)
            for j in range(a, min(a + CH, kmax)):
                keep.setdefault(sh, {})[j] = c[j - a].copy()
    return tot, keep


tot_z, keep_z = zero_sum([0.0], KM)
print(f"somme ζ des {NZ} zéros : {time.time() - T0:.1f}s", flush=True)
tot_w_raw = None
tw = np.zeros(len(U)); keep_w = {j: np.zeros(len(U)) for j in range(KM)}
for sh in (+DELTA, -DELTA):
    t, kp = zero_sum([sh], KM)
    tw += t
    for j in range(KM):
        keep_w[j] += kp[sh][j]
print(f"somme témoin : {time.time() - T0:.1f}s", flush=True)

# ---------------- test 0 : formule explicite (reste lissé des premiers = somme des zéros, à la queue près)
dz = R_zeta.astype(np.float64) - tot_z
dw = R_wit.astype(np.float64) - tw
rms = lambda v: float(np.sqrt(np.mean(np.asarray(v) ** 2)))
check("E0 formule explicite lue : R(p) − Σ_{5000 zéros} c_j(p), ζ (écart quadratique, queue au-delà de T = 5448 incluse)",
      rms(dz) < 0.05, f"rms {rms(dz):.3e} pour rms(R) = {rms(R_zeta.astype(np.float64)):.3e}")
check("E0' même identité, témoin ζ(s−δ)ζ(s+δ), δ = 0,1 (zéros 1/2 ± δ + iT_j)", rms(dw) < 0.1 * rms(R_wit.astype(np.float64)),
      f"rms {rms(dw):.3e} pour rms(R_W) = {rms(R_wit.astype(np.float64)):.3e}")

# ---------------- séries imposées
dR_z = np.diff(R_zeta.astype(np.float64) - tot_z) + np.diff(tot_z)    # = ΔR exact (stabilité : ΔR = Δ(R − Σ) + ΔΣ)
dR_z = np.diff(R_zeta.astype(LD)).astype(np.float64)
dR_w = np.diff(R_wit.astype(LD)).astype(np.float64)
dTot_z = np.diff(tot_z); dTot_w = np.diff(tw)
Xg = P[:-1]; Ug = U[:-1]


def imposed(dR, dTot, ck):
    return dR - (dTot - np.diff(ck))        # ΔR − Σ_{j≠k} Δc_j


# ---------------- lecture de l'exposant
def design(beta, T):
    E = np.exp((beta + 1j * T) * U)
    d = np.diff(E)
    return d.real, -d.imag


W_FIT = np.sqrt(Xg) / gap       # poids déclarés : √x / g (colonnes et bruit de queue ∝ g x^{-1/2})


def lsq(y, c1, c2, w, mask=None):
    if mask is not None:
        y, c1, c2, w = y[mask], c1[mask], c2[mask], w[mask]
    a11 = np.sum((w * c1) ** 2); a22 = np.sum((w * c2) ** 2); a12 = np.sum(w * w * c1 * c2)
    b1 = np.sum(w * w * y * c1); b2 = np.sum(w * w * y * c2)
    det = a11 * a22 - a12 ** 2
    p1 = (b1 * a22 - b2 * a12) / det; p2 = (a11 * b2 - a12 * b1) / det
    res = np.sum((w * (y - p1 * c1 - p2 * c2)) ** 2)
    return p1, p2, res


def global_beta(y, T, mask=None, grid=np.arange(0.40, 0.6001, 0.005)):
    r = []
    for b in grid:
        c1, c2 = design(b, T); r.append(lsq(y, c1, c2, W_FIT, mask)[2])
    r = np.array(r); i = int(np.argmin(r))
    g2 = np.arange(grid[max(i - 1, 0)], grid[min(i + 1, len(grid) - 1)] + 1e-12, 0.0005)
    r2 = []
    for b in g2:
        c1, c2 = design(b, T); r2.append(lsq(y, c1, c2, W_FIT, mask)[2])
    r2 = np.array(r2); j = int(np.argmin(r2))
    if 0 < j < len(g2) - 1:                     # raffinement parabolique
        y0, y1, y2 = r2[j - 1], r2[j], r2[j + 1]
        den = y0 - 2 * y1 + y2
        return float(g2[j] + 0.5 * (y0 - y2) / den * 0.0005) if den > 0 else float(g2[j])
    return float(g2[j])


def window_amps(y, T, width):
    """amplitudes |α_w| par demi-tours (fenêtres de largeur π/T en log x), base x^{1/2+iT}."""
    c1, c2 = design(0.5, T)
    edges = np.arange(Ug.min(), Ug.max(), width)
    cen, amp = [], []
    for a in edges[:-1]:
        m = (Ug >= a) & (Ug < a + width)
        if m.sum() < 30:
            continue
        p1, p2, _ = lsq(y, c1, c2, W_FIT, m)
        cen.append(a + width / 2); amp.append(math.hypot(p1, p2))
    return np.array(cen), np.array(amp)


def slope_ols(cen, amp):
    ly = np.log(amp); A = np.vstack([cen, np.ones_like(cen)]).T
    sol, res, *_ = np.linalg.lstsq(A, ly, rcond=None)
    r = ly - A @ sol
    s2 = np.sum(r ** 2) / max(len(cen) - 2, 1)
    cov = s2 * np.linalg.inv(A.T @ A)
    return float(sol[0]), float(math.sqrt(cov[0, 0])), float(math.sqrt(s2))


def read_all(ys, label):
    out = []
    for k in range(KM):
        T = TS[k]; y = ys[k]
        width = math.pi / T
        cen, amp = window_amps(y, T, width)
        d, ed, sd = slope_ols(cen, amp)                 # d = β − 1/2 (pente de ln|α| contre ln x)
        # jackknife par blocs de fenêtres consécutives pour l'incertitude du β global
        bg = global_beta(y, T)
        edges = np.linspace(Ug.min(), Ug.max(), 6)
        jk = []
        for b in range(5):
            m = ~((Ug >= edges[b]) & (Ug < edges[b + 1] + (1e-9 if b == 4 else 0)))
            jk.append(global_beta(y, T, m))
        jk = np.array(jk); ej = math.sqrt(4 / 5 * np.sum((jk - jk.mean()) ** 2))
        lr = np.diff(np.log(amp))                       # log-rapports entre demi-tours consécutifs
        out.append(dict(k=k + 1, T=float(T), beta_glob=bg, err_glob=ej, d_win=d, err_win=ed, scatter=sd,
                        lr_mean=float(lr.mean()), lr_sem=float(lr.std(ddof=1) / math.sqrt(len(lr))),
                        ratio_med=float(np.exp(np.median(lr))), ratio_pred_win=float(math.exp(d * math.pi / T)),
                        nwin=int(len(amp)), cen=cen.tolist(), amp=amp.tolist()))
        print(f"  {label} k={k+1:2d} T={T:8.3f} β_glob={bg:.5f}±{ej:.5f}  β_fen={0.5+d:.5f}±{ed:.5f}  rapport médian {out[-1]['ratio_med']:.4f}", flush=True)
    return out


I_z = [imposed(dR_z, dTot_z, keep_z[0.0][k]) for k in range(KM)]
dc_z = [np.diff(keep_z[0.0][k]) for k in range(KM)]
I_w = [imposed(dR_w, dTot_w, keep_w[k]) for k in range(KM)]
dc_w = [np.diff(keep_w[k]) for k in range(KM)]

# ---------------- mesure 1 : non-compensation (série imposée contre contribution exacte)
rel, corr, relL = [], [], []
for k in range(KM):
    r = math.sqrt(np.sum((I_z[k] - dc_z[k]) ** 2) / np.sum(dc_z[k] ** 2))
    cc = float(np.corrcoef(I_z[k], dc_z[k])[0, 1]); rel.append(r); corr.append(cc)
    Lc = np.cumsum(dc_z[k]); LI = np.cumsum(I_z[k])          # niveaux reconstruits c_k(p) − c_k(p_0) : la queue haute fréquence s'y moyenne
    relL.append(float(rms(LI - Lc) / rms(Lc - Lc.mean())))
note("M1 résidu relatif PAR ÉCART (rms(I_k − Δc_k)/rms(Δc_k))", f"k=1 : {rel[0]:.2e} ; max sur k=1..20 : {max(rel):.2e} ; médiane {np.median(rel):.2e} (la queue au-delà de T = 5448 est amplifiée par la fréquence dans un incrément)")
note("M1 résidu relatif au NIVEAU (cumul des écarts : c_k imposé − c_k exact)", f"k=1 : {relL[0]:.2e} ; max : {max(relL):.2e} ; médiane {np.median(relL):.2e}")
check("M1 la série imposée I_k reconstruit le niveau de la contribution exacte du vrai zéro k, résidu < 5 % pour tout k (queue de 5000 zéros)",
      max(relL) < 0.05, f"max {max(relL):.3e}")
note("M1' corrélation par écart I_k / Δc_k (seuil non fixé a priori ; la queue haute fréquence est amplifiée dans un incrément)", f"min {min(corr):.4f} ; médiane {np.median(corr):.4f}")

# ---------------- mesures 2 et 3 : lecture sur I_k seule
print("lecture ζ …", flush=True)
rz = read_all(I_z, "ζ")
print("lecture témoin …", flush=True)
rw = read_all(I_w, "W")
# biais de méthode : même lecture avec l'entrée Δc_k exacte du vrai zéro (pas une calibration, non soustraite)
bias = []
for k in (0, 1, 4, 9, 19):
    T = TS[k]; bias.append((k + 1, global_beta(dc_z[k], T)))
note("biais de méthode (entrée = Δc_k exact du vrai zéro, β_glob lu ; non soustrait)", ", ".join(f"k={a} : {b:.5f}" for a, b in bias))

# ---------------- tests de lecture
sig = np.array([max(r["err_glob"], r["err_win"]) for r in rz])
dev = np.array([r["beta_glob"] - 0.5 for r in rz])
check("M2 résolution : incertitude de β̂_k (max jackknife / OLS) < 0,01 pour tout k", float(sig.max()) < 0.01, f"max {sig.max():.5f}, médiane {np.median(sig):.5f}")
check("M2 aucun β̂_k ne s'écarte de 1/2 de plus de 5 incertitudes (lecture, pas calibration)", bool(np.all(np.abs(dev) < 5 * np.maximum(sig, 1e-4))),
      f"max |β̂−1/2| = {np.abs(dev).max():.5f} ; écart normalisé max {np.max(np.abs(dev) / np.maximum(sig, 1e-4)):.2f}")
lrz = np.array([r["lr_mean"] / (math.pi / r["T"]) for r in rz]); lre = np.array([r["lr_sem"] / (math.pi / r["T"]) for r in rz])
check("M3 besoin constant : pente de ln(rapport des amplitudes consécutives)/(π/T) compatible avec 0 à 4 sem pour tout k",
      bool(np.all(np.abs(lrz) < 4 * np.maximum(lre, 1e-4))), f"max |pente| = {np.abs(lrz).max():.5f} ; z max = {np.max(np.abs(lrz) / np.maximum(lre, 1e-4)):.2f}")
# témoin : exposant attendu = pente de la paire : d(ln|x^δ ρ1-terme + x^{−δ} ρ2-terme|)/du, moyennée sur la plage
kw = rw[0]; Tk = TS[0]
cen = np.array(kw["cen"])
def pair_amp(u, d=DELTA):
    r1 = complex(0.5 + d, Tk); r2 = complex(0.5 - d, Tk)
    v = np.exp(r1 * u) / (r1 * (r1 + 1)) + np.exp(r2 * u) / (r2 * (r2 + 1))
    return v
# lecture des mêmes demi-tours sur le modèle exact de la paire
c1, c2 = design(0.5, Tk)
pm = -2.0 * np.real(np.diff(pair_amp(U)))
pc, pa = window_amps_pred = None, None
cen_p, amp_p = window_amps(pm, Tk, math.pi / Tk)
dp, edp, _ = slope_ols(cen_p, amp_p)
wd = np.array([r["d_win"] for r in rw]); wde = np.array([r["err_win"] for r in rw])
wb = np.array([r["beta_glob"] - 0.5 for r in rw])
check("T1 témoin : la procédure lit un exposant > 1/2 (pente de fenêtre moyenne > 0,03 sur k=1..20)", float(wd.mean()) > 0.03, f"moyenne {wd.mean():.4f} (δ = {DELTA})")
check("T2 témoin : la pente lue au rang 1 égale la pente de la paire exacte (δ⟨tanh δu⟩) à 3 sem", abs(wd[0] - dp) < 3 * max(wde[0], 1e-4) + 0.005,
      f"lue {wd[0]:.4f}±{wde[0]:.4f} ; paire exacte lue par la même procédure {dp:.4f} ; asymptote δ = {DELTA}")
check("T3 le même pipeline sépare ζ et témoin : min_k pente témoin − max_k pente ζ > 0", float(wd.min()) > max(r["d_win"] for r in rz),
      f"min témoin {wd.min():.4f} ; max ζ {max(r['d_win'] for r in rz):.4f}")

# ---------------- sorties
tab = []
for a, b, r, c, rl in zip(rz, rw, rel, corr, relL):
    tab.append(dict(k=a["k"], T=a["T"], residu_relatif=r, residu_niveau=rl, correlation=c, beta_glob=a["beta_glob"], err_glob=a["err_glob"],
                    beta_fen=0.5 + a["d_win"], err_fen=a["err_win"], ratio_besoin_median=a["ratio_med"], ratio_pred=a["ratio_pred_win"],
                    pente_ratio=float(a["lr_mean"] / (math.pi / a["T"])), pente_ratio_sem=float(a["lr_sem"] / (math.pi / a["T"])),
                    nfen=a["nwin"], temoin_beta_fen=0.5 + b["d_win"], temoin_err=b["err_win"], temoin_beta_glob=b["beta_glob"]))
tt = time.time() - T0
out = dict(xmax=XMAX, n_gaps=int(len(gap)), delta=DELTA, rms_tail_zeta=rms(dz), rms_tail_witness=rms(dw), table=tab,
           biais_methode=bias, pente_paire_exacte=dp, pass_=RES["PASS"], fail=RES["FAIL"], temps_s=tt)
json.dump(out, open(os.path.join(HERE, "results.json"), "w"), indent=1)

# figures
fig, ax = plt.subplots(2, 1, figsize=(9, 6), sharex=True)
s = slice(0, 400)
ax[0].plot(np.arange(400), dc_z[0][s], label="Δc_1 exact (vrai zéro)"); ax[0].plot(np.arange(400), I_z[0][s], "--", label="I_1 imposée (ΔR − Σ_{j≠1} Δc_j)")
ax[0].set_ylabel("incrément sur l'écart"); ax[0].legend(); ax[0].set_title("Premiers écarts retenus (x ≥ 10³), k = 1")
ax[1].plot(np.arange(400), (I_z[0] - dc_z[0])[s]); ax[1].set_xlabel("indice de l'écart premier n"); ax[1].set_ylabel("I_1 − Δc_1")
fig.tight_layout(); fig.savefig(os.path.join(HERE, "e324_imposed_vs_exact.png"), dpi=130); plt.close(fig)

fig, ax = plt.subplots(figsize=(9, 5))
ks = [r["k"] for r in rz]
ax.errorbar(ks, [r["beta_glob"] for r in rz], yerr=[r["err_glob"] for r in rz], fmt="o", label="ζ : β̂ global (jackknife)")
ax.errorbar(np.array(ks) + 0.2, [0.5 + r["d_win"] for r in rz], yerr=[r["err_win"] for r in rz], fmt="s", label="ζ : β̂ par demi-tours (OLS)")
ax.errorbar(np.array(ks) + 0.4, [0.5 + r["d_win"] for r in rw], yerr=[r["err_win"] for r in rw], fmt="^", label=f"témoin δ = {DELTA} : pente de paire")
ax.axhline(0.5, color="k", lw=0.6); ax.axhline(0.5 + DELTA, color="gray", lw=0.6, ls=":")
ax.set_xlabel("rang k du zéro"); ax.set_ylabel("exposant lu β̂_k (sur I_k seule)"); ax.legend(); ax.set_title("Exposant d'amplitude de la contribution imposée")
fig.tight_layout(); fig.savefig(os.path.join(HERE, "e324_beta_read.png"), dpi=130); plt.close(fig)

fig, ax = plt.subplots(figsize=(9, 5))
for r, c in zip((rz[0], rz[1], rz[4]), ("C0", "C1", "C2")):
    cen = np.array(r["cen"]); ax.plot(cen, np.log(r["amp"]), ".", color=c, label=f"ζ k={r['k']}")
    ax.plot(cen, np.log(r["amp"])[0] + r["d_win"] * (cen - cen[0]), "-", color=c, lw=0.8)
cw = np.array(rw[0]["cen"]); ax.plot(cw, np.log(rw[0]["amp"]), "x", color="C3", label="témoin k=1")
ax.set_xlabel("log x (centre du demi-tour)"); ax.set_ylabel("ln |α_w| (amplitude imposée, brute)"); ax.legend()
ax.set_title("Amplitude par demi-tours : rapport consécutif e^{(β−1/2)π/T}")
fig.tight_layout(); fig.savefig(os.path.join(HERE, "e324_amplitude_halfturns.png"), dpi=130); plt.close(fig)

print(f"PASS {RES['PASS']} FAIL {RES['FAIL']} ; {tt:.1f}s", flush=True)
open(os.path.join(HERE, "e324_output.md"), "w").write("\n".join(LOG) + f"\n\nPASS {RES['PASS']} / FAIL {RES['FAIL']} ; {tt:.1f}s\n")
