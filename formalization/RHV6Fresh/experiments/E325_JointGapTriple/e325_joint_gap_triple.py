#!/usr/bin/env python3
"""E325 — triple (fréquence F, rencontre lissée C, amplitude A) lu ENSEMBLE sur les écarts premiers, canal LISSÉ.

R(x) = Σ_{n<x} Λ(n)(1 − n/x) − fond ; zéro ρ=β+iT : S_ρ(x) = Re[a e^{ρ log x}], a = −2/(ρ(ρ+1)) (paire conjuguée comptée une fois),
  forme polaire : −2 x^β/(|ρ||ρ+1|) cos(T log x − θ_s), θ_s = arctan(T/β)+arctan(T/(β+1)).
Lecture principale : premiers seuls (ΔR par écart premier). Zéros publiés (Odlyzko) = contrôle/comparaison seulement.
Aucun zéro fabriqué, aucune normalisation de la lecture radiale (modèle brut x^β ; les poids des moindres carrés ne changent pas le modèle).
"""
import json, math, os, time
import numpy as np
import mpmath as mp
from scipy.optimize import least_squares, brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data", "odlyzko_zeros1_first5000.txt")
XMAX = int(float(os.environ.get("E325_X", "1e6")))
XMIN = 1000
KM = 20
LD = np.longdouble
LOG = []; RES = {"PASS": 0, "FAIL": 0}; OUT = {}

def check(label, cond, detail=""):
    RES["PASS" if cond else "FAIL"] += 1
    s = f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}"; LOG.append(s); print(s, flush=True)
def note(label, detail):
    s = f"- {label} : MESURE — {detail}"; LOG.append(s); print(s, flush=True)

TS = np.loadtxt(DATA); NZ = len(TS)
sv = np.ones(XMAX + 1, dtype=bool); sv[:2] = False
for i in range(2, int(XMAX ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = False
primes = np.nonzero(sv)[0]
lam = np.zeros(XMAX + 1); lam[primes] = np.log(primes)
for p in primes[primes <= int(XMAX ** 0.5)]:
    q = int(p) * int(p)
    while q <= XMAX: lam[q] = math.log(p); q *= int(p)
mm = np.arange(XMAX + 1, dtype=np.float64)
P = primes[primes >= XMIN].astype(np.float64); Pi = P.astype(np.int64); U = np.log(P)
c0 = np.cumsum(lam.astype(LD)); c1 = np.cumsum((lam * mm).astype(LD))
S = c0[Pi - 1] - c1[Pi - 1] / P.astype(LD)
mp.mp.dps = 20
cz0 = -float(mp.zeta(0, derivative=1) / mp.zeta(0)); czm1 = float(mp.zeta(-1, derivative=1) / mp.zeta(-1))
Pl = P.astype(LD)
bg = Pl / 2 + cz0 + czm1 / Pl + sum(-Pl ** (-2 * k) / (2 * k * (2 * k - 1)) for k in range(1, 4))
R = (S - bg).astype(np.float64)
dR = np.diff(R)                       # ΔR par écart [p_n, p_{n+1}]
Ua, Ub = U[:-1], U[1:]; L = Ub - Ua
xa = P[:-1]; NG = len(dR)
print(f"{len(P)} premiers, {NG} écarts, {time.time()-T0:.1f}s", flush=True)

def gapmat(rho):  # e^{ρu_{n+1}} − e^{ρu_n}
    return np.exp(np.outer(Ub, rho)) - np.exp(np.outer(Ua, rho))

# ---------------- T1 : identité écart par écart
tot = np.zeros(NG); CH = 250
for a in range(0, NZ, CH):
    rho = 0.5 + 1j * TS[a:a + CH]
    tot += np.real(gapmat(rho) * (-2.0 / (rho * (rho + 1)))[None, :]).sum(1)
res = dR - tot
print(f"somme des {NZ} zéros {time.time()-T0:.1f}s", flush=True)
def winstat(v, w):
    n = len(v) // w
    return v[:n * w].reshape(n, w).sum(1)
t1 = {}
for w in (1, 12, 24, 36):
    a_, b_ = winstat(dR, w), winstat(res, w)
    t1[w] = dict(rms_res=float(np.sqrt(np.mean(b_**2))), rms_dR=float(np.sqrt(np.mean(a_**2))),
                 rel=float(np.sqrt(np.mean(b_**2) / np.mean(a_**2))),
                 q99_abs_res=float(np.quantile(np.abs(b_), .99)))
OUT["T1"] = t1
check("T1 identité ΔR(écart) = Σ_{5000 zéros} Δc_j + queue, par écart et fenêtres 12/24/36",
      t1[1]["rel"] < 0.1 and t1[36]["rel"] < 0.1,
      "; ".join(f"fenêtre {w}: rms résidu/rms ΔR = {t1[w]['rel']:.3e}" for w in t1))

# ---------------- T2 : lecture depuis les PREMIERS SEULS
# (a) fréquences : poursuite gloutonne sur ΔR (premiers seuls). Base x^{1/2+iT} (choix de base pour repérer T, pas une lecture de β).
wgt = 1.0 / np.sqrt(xa)
Tgrid = np.arange(10.0, 82.0, 0.04)
def colmat(Ts, b=0.5):
    rho = b + 1j * np.asarray(Ts)
    G = gapmat(rho) * wgt[:, None]
    return np.hstack([np.real(G), -np.imag(G)])
def lin_res(Ts):
    A = colmat(Ts); y = dR * wgt
    co, *_ = np.linalg.lstsq(A, y, rcond=None)
    return y - A @ co
sel_T = []
resid = dR * wgt
for step in range(KM):
    best, bestT = -1, None
    for a0 in range(0, len(Tgrid), 200):
        Tc = Tgrid[a0:a0 + 200]
        C = colmat(Tc)
        n = len(Tc)
        r_ = C[:, :n].T @ resid; i_ = C[:, n:].T @ resid
        rr = (C[:, :n]**2).sum(0); ii = (C[:, n:]**2).sum(0); ri = (C[:, :n] * C[:, n:]).sum(0)
        det = rr * ii - ri**2
        sc = (ii * r_**2 - 2 * ri * r_ * i_ + rr * i_**2) / det
        k = int(np.argmax(sc))
        if sc[k] > best: best, bestT = sc[k], Tc[k]
    loc = np.linspace(bestT - 0.04, bestT + 0.04, 17)
    scl = [np.sum(lin_res(sel_T + [t])**2) for t in loc]
    bestT = loc[int(np.argmin(scl))]
    sel_T.append(float(bestT)); resid = lin_res(sel_T)
    print(f"  mode {step+1}: T = {bestT:.3f} ({time.time()-T0:.0f}s)", flush=True)
Tpk = np.array(sorted(sel_T))
print("pics:", np.round(Tpk, 3), flush=True)
dpk = np.abs(Tpk[:, None] - TS[None, :KM]).min(1)
same = len(set(np.argmin(np.abs(Tpk[:, None] - TS[None, :KM]), 1)))
note("T2a fréquences lues par poursuite gloutonne depuis les premiers seuls vs 20 premières hauteurs publiées (comparaison seule)",
     f"{KM} fréquences, écart max au zéro publié le plus proche {dpk.max():.3f}, médian {np.median(dpk):.4f}, zéros publiés distincts atteints: {same}/{KM}")
def solve(T, beta, rows=slice(None), fixed=None):
    """amplitudes complexes libres, T,beta donnés ; retourne coeffs et résidu pondéré."""
    rho = np.asarray(beta) + 1j * np.asarray(T)
    G = gapmat(rho)[rows]
    w = wgt[rows][:, None]
    A = np.hstack([np.real(G), -np.imag(G)]) * w          # Re[a G] = a_r Re G − a_i Im G
    y = dR[rows] * wgt[rows]
    if fixed is not None: y = y - fixed[rows] * wgt[rows]
    co, *_ = np.linalg.lstsq(A, y, rcond=None)
    r = A @ co - y
    k = len(rho)
    return co[:k] + 1j * co[k:], r

# 2 paramètres (β, phase) ; T fixé = pic lu, raffiné d'abord par la fréquence seule sous β=1/2 (modèle de ligne)
def fit_beta(T, beta0):
    f_ = lambda b: solve(T, b)[1]
    s = least_squares(f_, beta0, method="trf", x_scale=0.05, max_nfev=40)
    return s.x, s
b0 = np.full(KM, 0.5)
a_line, r_line = solve(Tpk, b0)
chi_line = float(np.sum(r_line**2))
bfit, sol = fit_beta(Tpk, b0)
a2, r2 = solve(Tpk, bfit)
print(f"2 params {time.time()-T0:.1f}s chi {chi_line:.4e}->{np.sum(r2**2):.4e}", flush=True)
# 3 paramètres (T, β, phase)
def f3(p):
    return solve(p[:KM], p[KM:])[1]
s3 = least_squares(f3, np.concatenate([Tpk, bfit]), method="trf",
                   x_scale=np.concatenate([np.full(KM, 0.01), np.full(KM, 0.05)]), max_nfev=8)
T3, b3 = s3.x[:KM], s3.x[KM:]
a3, r3 = solve(T3, b3)
print(f"3 params {time.time()-T0:.1f}s chi {np.sum(r3**2):.4e}", flush=True)
chi_ref = float(np.sum(r_line**2))
# erreurs (Jacobien), 2 paramètres
def sig(s, n):
    J = s.jac; dof = max(len(s.fun) - 2 * KM * 2, 1)
    s2 = np.sum(s.fun**2) / dof
    try: cov = np.linalg.inv(J.T @ J) * s2
    except Exception: cov = np.full((J.shape[1],) * 2, np.nan)
    return np.sqrt(np.abs(np.diag(cov)))
sb2 = sig(sol, KM)
sb3 = sig(s3, KM)[KM:]; sT3 = sig(s3, KM)[:KM]

def theta_s(b, T): return np.arctan2(T, b) + np.arctan2(T, b + 1.0)
def beta_from_phase(ph, T):
    """phase lue = −arg(−a)... a = −2 e^{−iθ_s}/(|ρ||ρ+1|) ⇒ θ_s = arg(−a)·(−1) mod 2π ; β le plus proche de la ligne."""
    th = (-np.angle(-ph)) % (2 * np.pi)
    th_line = theta_s(0.5, T)
    th = th + 2 * np.pi * np.round((th_line - th) / (2 * np.pi))
    g = lambda b: theta_s(b, T) - th
    try: return brentq(g, -0.9, 1.9)
    except ValueError: return float("nan")

rows = []
for j in range(KM):
    jp = int(np.argmin(np.abs(TS[:KM] - T3[j])))
    bC = beta_from_phase(a3[j], T3[j])
    bC_pub = beta_from_phase(solve(TS[:KM][jp:jp+1].repeat(1), b3[j:j+1])[0][0], TS[jp]) if False else float("nan")
    # phase lue avec T publié (contrôle de la sensibilité au couplage T–phase), amplitudes recalées sur les autres modes lus
    Tcmp = T3.copy(); Tcmp[j] = TS[jp]
    aT, _ = solve(Tcmp, b3)
    bC_pub = beta_from_phase(aT[j], TS[jp])
    # modèle de ligne (β=1/2) à même T : décalage de rencontre et phase
    aL, _ = solve(T3, b0)
    th_read = (-np.angle(-a3[j])) % (2*np.pi); th_line_fit = (-np.angle(-aL[j])) % (2*np.pi)
    th_theory_line = theta_s(0.5, T3[j]) % (2*np.pi)
    shift_meet = ((th_read - th_theory_line + np.pi) % (2*np.pi) - np.pi) / T3[j]   # décalage de rencontre en log x
    rows.append(dict(j=j+1, T_pic=float(Tpk[j]), T_lu=float(T3[j]), sT=float(sT3[j] if False else sT3[j]), T_pub=float(TS[jp]),
                     beta_env=float(b3[j]), sig_beta_env=float(sb3[j]), beta_env_T_fixed=float(bfit[j]),
                     beta_meet=float(bC), beta_meet_Tpub=float(bC_pub),
                     amp_read=float(abs(a3[j])), amp_line=float(2/np.sqrt((0.25+T3[j]**2)*(2.25+T3[j]**2))),
                     meet_shift_logx=float(shift_meet)))
OUT["T2"] = rows
OUT["chi"] = dict(line=chi_line, beta2=float(np.sum(r2**2)), joint3=float(np.sum(r3**2)))
db = np.array([r["beta_env"] for r in rows]); dm = np.array([r["beta_meet"] for r in rows])
dmp = np.array([r["beta_meet_Tpub"] for r in rows])
dTlu = np.array([r["T_lu"] - r["T_pub"] for r in rows])
note("T2 β lu par l'enveloppe (exposant libre)", "médiane %.4f, min %.4f, max %.4f, écart-type formel médian %.4f" % (np.median(db), db.min(), db.max(), np.median(sb3)))
note("T2 β lu par la rencontre (inversion θ_s, T lu)", "médiane %.4f, min %.4f, max %.4f" % (np.nanmedian(dm), np.nanmin(dm), np.nanmax(dm)))
note("T2 β lu par la rencontre avec T publié (sensibilité au couplage T–phase)", "médiane %.4f, min %.4f, max %.4f" % (np.nanmedian(dmp), np.nanmin(dmp), np.nanmax(dmp)))
note("T2 T lu par ajustement 3 paramètres – T publié (comparaison)", "max |ΔT| = %.4f, médiane |ΔT| = %.4f" % (np.abs(dTlu).max(), np.median(np.abs(dTlu))))
check("T2 amélioration du résidu par β libre (≥ calage de ligne) : résidu pondéré 3 paramètres ≤ ligne",
      OUT["chi"]["joint3"] <= OUT["chi"]["line"], f"χ² ligne {chi_line:.4e}, 2p {OUT['chi']['beta2']:.4e}, 3p {OUT['chi']['joint3']:.4e}")
check("T2 exclusion de β < 1/2 lu par l'enveloppe : médiane |β_env − 1/2| < 0,02 et max < 0,1",
      abs(np.median(db) - .5) < .02 and np.abs(db - .5).max() < .1, f"médiane {np.median(db)-.5:+.4f}, max |.| {np.abs(db-.5).max():.4f}")

# fenêtres en log x : moitiés, modes 1..8, autres modes ajustés (3p) soustraits
fixed = np.zeros(NG)
for j in range(8, KM):
    fixed += np.real(gapmat(np.array([b3[j] + 1j*T3[j]]))[:, 0] * a3[j])
half = NG // 2
hb = {}
for name, rw in (("moitié basse (x petit)", slice(0, half)), ("moitié haute", slice(half, NG))):
    # le milieu en u partage plutôt la longueur
    pass
umid = 0.5 * (U[0] + U[-1]); kmid = int(np.searchsorted(U, umid))
for name, rw in (("basse", slice(0, kmid)), ("haute", slice(kmid, NG))):
    f8 = lambda b: solve(T3[:8], b, rows=rw, fixed=fixed)[1]
    s8 = least_squares(f8, b3[:8], x_scale=0.05, max_nfev=40)
    hb[name] = s8.x.tolist()
OUT["T2_halves"] = dict(umid=float(umid), x_mid=float(math.exp(umid)), **hb)
note("T2 β enveloppe par moitiés de log x (modes 1–8, modes 9–20 lus soustraits)",
     f"x_mid ≈ {math.exp(umid):.0f}; basse {np.round(hb['basse'],3).tolist()}; haute {np.round(hb['haute'],3).tolist()}")

# ---------------- T3 accord des trois paramètres
agree = np.abs(db - dm)
OUT["T3"] = dict(abs_env_minus_meet=agree.tolist(), median=float(np.nanmedian(agree)), max=float(np.nanmax(agree)),
                 meet_Tpub_minus_env=np.abs(db - dmp).tolist())
note("T3 (F) la fréquence est aveugle à β : espacement des rencontres lit T seul ; lecture (F) = T lu",
     f"|T_lu − T_pic| max {np.abs(T3-Tpk).max():.4f}")
check("T3 accord (A) enveloppe vs (C) rencontre (T lu) : médiane |β_A − β_C| < 0,05",
      np.nanmedian(agree) < 0.05, f"médiane {np.nanmedian(agree):.4f}, max {np.nanmax(agree):.4f}; avec T publié médiane {np.nanmedian(np.abs(db-dmp)):.4f}")
bad = [r["j"] for r in rows if abs(r["beta_env"] - r["beta_meet"]) > 0.05 or not np.isfinite(r["beta_meet"])]
note("T3 fréquences où (A) et (C) divergent de plus de 0,05", f"rangs {bad}")
# sensibilité attendue de la rencontre à β : dθ_s/dβ ; erreur de phase induite par δT sur u ~ 11
sens = [float(abs(np.sum([-T/(b*b+T*T) for b in (0.5,)]) + -T/((1.5)**2+T*T))) for T in T3]
OUT["T3"]["dtheta_dbeta"] = sens
note("T3 sensibilité θ_s à β et couplage T–phase",
     f"|dθ_s/dβ| = {sens[0]:.3f} (j=1) … {sens[-1]:.3f} (j=20) ; erreur de phase = δT·u (u≈{U.mean():.1f}) : δT=1e-3 ⇒ {1e-3*U.mean():.4f} rad ⇒ δβ ≈ {1e-3*U.mean()/sens[0]:.3f} (j=1)")

# ---------------- T4 écart par écart : contribution de ligne (T lu) vs zéro publié
def contrib_gap(beta, T, a, rows_):
    return np.real(gapmat(np.array([beta + 1j*T]))[rows_, 0] * a)
t4 = []
wins = {"x≈10^3.5": (3162, 3162*1.5), "x≈10^5": (1e5, 1e5*1.5), "x≈10^6": (1e6, min(1.5e6, XMAX))}
for j in range(6):
    jp = int(np.argmin(np.abs(TS[:KM] - T3[j])))
    rhoP = 0.5 + 1j*TS[jp]
    for name, (lo, hi) in wins.items():
        m = (xa >= lo) & (xa < hi)
        if m.sum() < 36: continue
        pub = np.real(gapmat(np.array([rhoP]))[:, 0] * (-2/(rhoP*(rhoP+1))))[m]
        # ligne : β=1/2, T lu, phase de ligne théorique
        rl = 0.5 + 1j*T3[j]
        line = np.real(gapmat(np.array([rl]))[:, 0] * (-2/(rl*(rl+1))))[m]
        # lecture conjointe : (T, β, a) lus
        read = contrib_gap(b3[j], T3[j], a3[j], np.nonzero(m)[0])
        sc = np.sqrt(np.mean(pub**2))
        e = {}
        for w in (1, 12, 24, 36):
            pw, lw, rw_ = winstat(pub, w), winstat(line, w), winstat(read, w)
            e[w] = dict(line=float(np.sqrt(np.mean((lw-pw)**2)/np.mean(pw**2))), read=float(np.sqrt(np.mean((rw_-pw)**2)/np.mean(pw**2))))
        t4.append(dict(j=j+1, win=name, n=int(m.sum()), rms_pub=float(sc), rel=e))
OUT["T4"] = t4
for r in t4:
    note(f"T4 j={r['j']} {r['win']} ({r['n']} écarts)", "; ".join(f"w={w}: ligne-vs-publié {r['rel'][w]['line']:.3f}, lu-vs-publié {r['rel'][w]['read']:.3f}" for w in (1, 12, 36)))
good = [r for r in t4 if r["j"] <= 3]
check("T4 contribution de ligne (T lu) ≈ zéro publié par écart, j ≤ 3, erreur relative médiane < 0,3 (limitée par δT·u)",
      np.median([r['rel'][1]['line'] for r in good]) < 0.3, f"médiane {np.median([r['rel'][1]['line'] for r in good]):.3f}")
check("T4 lecture conjointe (T, β, a lus) ≈ zéro publié par écart, j ≤ 3, erreur relative médiane < 0,3",
      np.median([r['rel'][1]['read'] for r in good]) < 0.3, f"médiane {np.median([r['rel'][1]['read'] for r in good]):.3f}")

# ---------------- figures
fig, ax = plt.subplots(2, 1, figsize=(9, 7))
for w, c in ((12, "C0"), (24, "C1"), (36, "C2")):
    n = len(dR)//w
    ax[0].semilogy(np.exp(Ua[:n*w:w]), np.abs(winstat(res, w)) + 1e-12, ",", color=c, alpha=.6, label=f"|résidu| fenêtre {w}")
ax[0].set_xscale("log"); ax[0].legend(); ax[0].set_xlabel("x"); ax[0].set_title("T1 : résidu ΔR − Σ(5000 zéros) par fenêtre d'écarts")
m = (xa > 1e5) & (xa < 1.003e5)
ax[1].plot(dR[m], label="ΔR premiers"); ax[1].plot(tot[m], "--", label="Σ 5000 zéros"); ax[1].legend(); ax[1].set_xlabel("écart n"); ax[1].set_title("écart par écart (x≈10^5)")
plt.tight_layout(); plt.savefig("e325_T1_identity.png", dpi=110); plt.close()

jj = np.arange(1, KM+1)
fig, ax = plt.subplots(figsize=(9, 5))
ax.errorbar(jj-.12, db, yerr=sb3, fmt="o", label="β enveloppe (A)")
ax.plot(jj+.12, dm, "s", label="β rencontre (C), T lu"); ax.plot(jj+.2, dmp, "^", alpha=.6, label="β rencontre (C), T publié")
ax.axhline(.5, color="k", lw=.8); ax.set_ylim(0.2, 0.8); ax.set_xlabel("rang j de la fréquence"); ax.set_ylabel("β lu depuis les premiers"); ax.legend(); ax.set_title("T2/T3 : deux lectures de β sur les 20 premières fréquences")
plt.tight_layout(); plt.savefig("e325_T2_beta_readings.png", dpi=110); plt.close()

fig, ax = plt.subplots(1, 2, figsize=(11, 4.5))
ax[0].plot(jj, [r["meet_shift_logx"] for r in rows], "o"); ax[0].axhline(0, color="k", lw=.8)
ax[0].set_title("décalage de rencontre lissée vs ligne (log x)"); ax[0].set_xlabel("j")
ax[1].plot(jj, [r["amp_read"]/r["amp_line"] for r in rows], "o"); ax[1].axhline(1, color="k", lw=.8)
ax[1].set_title("|a| lu / |a| de ligne"); ax[1].set_xlabel("j")
plt.tight_layout(); plt.savefig("e325_T3_meeting_amp.png", dpi=110); plt.close()

fig, ax = plt.subplots(figsize=(9, 4.5))
r0 = [r for r in t4 if r["win"].startswith("x≈10^5")]
ax.plot([r["j"] for r in r0], [r["rel"][1]["line"] for r in r0], "o-", label="ligne (T lu)")
ax.plot([r["j"] for r in r0], [r["rel"][1]["read"] for r in r0], "s-", label="lecture conjointe")
ax.set_ylabel("erreur relative par écart"); ax.set_xlabel("j"); ax.legend(); ax.set_title("T4 : prédiction vs zéro publié, x≈10^5")
plt.tight_layout(); plt.savefig("e325_T4_gap_by_gap.png", dpi=110); plt.close()

OUT["summary"] = dict(PASS=RES["PASS"], FAIL=RES["FAIL"], XMAX=XMAX, n_gaps=NG, seconds=time.time()-T0)
json.dump(OUT, open("results.json", "w"), indent=1)
open("e325_output.md", "w").write("# E325 — sortie\n\n" + "\n".join(LOG) + f"\n\nPASS {RES['PASS']} / FAIL {RES['FAIL']} ; {time.time()-T0:.0f}s\n")
print(RES, time.time()-T0)
