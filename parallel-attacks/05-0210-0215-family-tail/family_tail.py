#!/usr/bin/env python3
"""Attaque 5/6 Zeta24 Tours: relation 0,210799 mesure vs 0,214944 identifie.

Route Tours axe reel (contacts/raccords/selection porteurs), pas de route
spectrale, aucun claim RH, aucun push. On modelise l'ecart 0,004145 comme
budget de famille de Tours: famille finie N, queue, fenetre finie (termes
croises entre Tours dans la fenetre log), premiere vs autres, sensibilite
paire OFF (convention audits: paire miroir beta+iT / 1-beta-iT remplacant
la paire conjuguee en ligne).

Mesure premiers seuls: RMS fenetre log L=ln2 de (psi(y)-y)/sqrt(y),
y log-uniforme dans [X,2X], crible exact jusqu'a 2e7 (meme protocole que
zeta24-primes-alone-ceiling). Identifie: variance totale 0,046201
(= somme sur les paires de Tours de 2/(1/4+gamma^2), queue incluse,
audit zeta24-online-ceiling), RMS 0,214944 si zeros en ligne.
"""
import json, math
import numpy as np
import mpmath as mp

rng = np.random.default_rng(20261216)
V_TOT = 0.046201
RMS_ID = math.sqrt(V_TOT)
MEAS_1E7 = 0.21079927085245392
GAP = RMS_ID - MEAS_1E7
DEFICIT_VAR = V_TOT - MEAS_1E7**2
out = {"identified_rms": RMS_ID, "measured_1e7": MEAS_1E7, "gap": GAP,
       "deficit_var": DEFICIT_VAR, "deficit_var_share": DEFICIT_VAR / V_TOT}

# ---------- Tours exactes 1..200, poids budget variance ----------
import os
if os.path.exists("zeros200.json"):
    gam = np.array(json.load(open("zeros200.json")))
else:
    gam = np.array([float(mp.im(mp.zetazero(n))) for n in range(1, 201)])
    json.dump(gam.tolist(), open("zeros200.json", "w"))
w = 2.0 / (0.25 + gam**2)          # variance par Tour (paire conjuguee)
amp = 2.0 / np.sqrt(0.25 + gam**2) # amplitude du reste normalise par Tour
theta = np.arctan2(gam, 0.5)
out["gamma1"] = float(gam[0]); out["gamma200"] = float(gam[-1])
out["var_first200"] = float(w.sum())
out["tail_var_beyond200"] = float(V_TOT - w.sum())
out["tail_rms_beyond200"] = float(math.sqrt(V_TOT - w.sum()))

def tail_var_model(T):
    """Queue variance au-dela hauteur T: densite Tours (1/2pi)log(T/2pi),
    poids 2/T^2 -> integrale (log(T/2pi)+1)/(pi T)."""
    return (math.log(T / (2 * math.pi)) + 1.0) / (math.pi * T)

def T_of_N(N):
    """Inversion comptage principal N(T)=T/2pi * log(T/2pi e)."""
    lo, hi = 10.0, 1e8
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if mid / (2 * math.pi) * math.log(mid / (2 * math.pi * math.e)) < N:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)

out["tail_model_at_gamma200"] = tail_var_model(float(gam[-1]))
out["tail_model_ratio_vs_actual"] = out["tail_model_at_gamma200"] / out["tail_var_beyond200"]

# ---------- 1. RMS famille N (budget, phases moyennees) ----------
fam = []
for N in [1, 2, 5, 10, 25, 50, 100, 200]:
    pv = float(w[:N].sum())
    fam.append(dict(N=N, source="exact", partial_var=pv, rms=math.sqrt(pv),
                    gap_to_id=RMS_ID - math.sqrt(pv), var_share=pv / V_TOT,
                    tail_var=V_TOT - pv))
for N in [300, 500, 1000, 2000, 5000, 10000, 100000]:
    T = T_of_N(N); tv = tail_var_model(T); pv = V_TOT - tv
    fam.append(dict(N=N, source="tail-model", T_approx=T, partial_var=pv,
                    rms=math.sqrt(pv), gap_to_id=RMS_ID - math.sqrt(pv),
                    var_share=pv / V_TOT, tail_var=tv))
out["family_budget"] = fam

# N effectif: famille dont le budget egale exactement le mesure
lo, hi = 200.0, 1e6
for _ in range(200):
    mid = 0.5 * (lo + hi)
    if tail_var_model(T_of_N(mid)) > DEFICIT_VAR:
        lo = mid
    else:
        hi = mid
out["N_effective_for_measured"] = 0.5 * (lo + hi)
out["T_effective_for_measured"] = T_of_N(out["N_effective_for_measured"])
# decroissance ecart famille: exposant local log-log entre N=200 et 10000
g200 = [f for f in fam if f["N"] == 200][0]["gap_to_id"]
g10k = [f for f in fam if f["N"] == 10000][0]["gap_to_id"]
out["gap_decay_exponent_200_10000"] = math.log(g200 / g10k) / math.log(10000 / 200)

# ---------- 2. Premiere vs autres: degenerescences de l'ecart ----------
w1 = float(w[0]); w_others = V_TOT - w1
out["first_vs_others"] = dict(
    var_first=w1, rms_first=math.sqrt(w1), var_share_first=w1 / V_TOT,
    var_others=w_others, rms_others=math.sqrt(w_others),
    ratio_rms_others_first=math.sqrt(w_others / w1),
    measured_between_others_and_total=bool(math.sqrt(w_others) < MEAS_1E7 < RMS_ID),
    # explications equivalentes du deficit de variance, une a la fois:
    equiv_first_var_cut_share=DEFICIT_VAR / w1,          # couper x% variance 1re
    equiv_first_amp_scale=math.sqrt(1 - DEFICIT_VAR / w1),
    equiv_others_var_cut_share=DEFICIT_VAR / w_others,
    equiv_others_amp_scale=math.sqrt(1 - DEFICIT_VAR / w_others),
    equiv_uniform_amp_scale=MEAS_1E7 / RMS_ID,
    equiv_tail_beyond_Neff_missing=True,
    dRMS_dlog_amp_first=w1 / RMS_ID,    # sensibilite RMS a l'amplitude 1re
    dRMS_dlog_amp_others=w_others / RMS_ID,
)
# participation effective (porteurs)
w_ext = np.concatenate([w, [V_TOT - w.sum()]])  # queue comme un bloc: borne sup participation
out["participation_upper_bound"] = float(V_TOT**2 / (w_ext**2).sum())

# ---------- 3. Fenetre finie, Tours deterministes (termes croises) ----------
def tours_r(u, N, phases=None):
    """Reste normalise famille N en u=log y: -sum amp_i cos(gamma_i u - theta_i)."""
    ph = theta[:N] if phases is None else phases[:N]
    return -(np.cos(np.outer(u, gam[:N]) - ph) * amp[:N]).sum(axis=1)

def window_rms_tours(X, L, N, phases=None, npts=4001):
    u = np.linspace(math.log(X), math.log(X) + L, npts)
    r = tours_r(u, N, phases)
    return float(np.sqrt(np.mean(r**2)))

L0 = math.log(2)
det = {}
for X in [1e5, 1e6, 1e7]:
    det[str(int(X))] = {str(N): window_rms_tours(X, L0, N)
                        for N in [1, 5, 10, 25, 50, 100, 200]}
out["deterministic_family_window_rms_L_ln2"] = det
# famille 200 deterministe + budget queue (croises queue-famille ignores):
# reste a expliquer par ces croises, compare a la mesure premiers seuls
out["det200_plus_tail_budget_rms"] = {
    X: math.sqrt(det[X]["200"]**2 + out["tail_var_beyond200"]) for X in det}

# controle phases brouillees: meme budget, phases aleatoires, famille 200
# + pseudo-queue (poids total queue, hauteurs tirees densite queue)
# pseudo-Tours de queue fixes (graine): 400 hauteurs ~ densite queue
_tail_var = V_TOT - w.sum()
_cand = np.exp(rng.uniform(math.log(gam[-1]), math.log(2e5), 20000))
_dens = np.log(_cand / (2 * math.pi)) / _cand**2
_gt = _cand[rng.uniform(0, _dens.max(), 20000) < _dens][:400]
GAM_ALL = np.concatenate([gam, _gt])
AMP_ALL = np.concatenate([amp, np.full(len(_gt), math.sqrt(2 * _tail_var / len(_gt)))])

def scrambled_window_rms(X, L, nrep=400):
    """Variance fenetre exacte en forme quadratique des phases:
    mean_u [sum a_i cos(g_i u+phi_i)]^2, u in [logX, logX+L].
    = Re z* M z + Re z^T P z, z_i=e^{i phi_i}, phases aleatoires."""
    umid = math.log(X) + L / 2
    g, a = GAM_ALL, AMP_ALL
    dm = g[:, None] - g[None, :]; dp = g[:, None] + g[None, :]
    aa = 0.5 * np.outer(a, a)
    M = aa * np.sinc(dm * L / (2 * np.pi)) * np.exp(1j * dm * umid)
    P = aa * np.sinc(dp * L / (2 * np.pi)) * np.exp(1j * dp * umid)
    Z = np.exp(1j * rng.uniform(0, 2 * math.pi, (nrep, len(g))))
    vals = np.maximum(np.einsum('ri,ij,rj->r', Z.conj(), M, Z).real
                      + np.einsum('ri,ij,rj->r', Z, P, Z).real, 0.0)
    return dict(mean_var=float(vals.mean()), std_var=float(vals.std()),
                mean_rms=float(np.sqrt(vals).mean()), std_rms=float(np.sqrt(vals).std()),
                q05_rms=float(np.quantile(np.sqrt(vals), .05)),
                q95_rms=float(np.quantile(np.sqrt(vals), .95)))
out["scrambled_full_family_window"] = {
    str(int(X)): scrambled_window_rms(X, L0) for X in [1e5, 1e6, 1e7]}
out["scrambled_L_scaling_X1e6"] = {
    str(L): scrambled_window_rms(1e6, L, nrep=120) for L in [0.1, 0.35, L0, 1.5, 3.0]}

# ---------- 4. Mesure premiers seuls, fenetres glissantes ----------
NMAX = 20_000_000
is_p = np.ones(NMAX + 1, dtype=bool); is_p[:2] = False
for i in range(2, int(NMAX ** 0.5) + 1):
    if is_p[i]:
        is_p[i * i::i] = False
primes = np.nonzero(is_p)[0]
lam = np.zeros(NMAX + 1)
for p in primes:
    lp = math.log(int(p)); q = int(p)
    while q <= NMAX:
        lam[q] += lp
        if q > NMAX // int(p):
            break
        q *= int(p)
psi = np.cumsum(lam); del lam, is_p

def prime_window_rms(X, L, npts=40001):
    u = np.linspace(math.log(X), math.log(X) + L, npts)
    y = np.exp(u); idx = np.minimum(y.astype(int), NMAX)
    r = (psi[idx] - y) / np.sqrt(y)
    return float(np.sqrt(np.mean(r**2)))

Xs = np.exp(np.linspace(math.log(1e4), math.log(1e7), 61))
rms_X = np.array([prime_window_rms(float(X), L0) for X in Xs])
out["prime_sliding_windows_L_ln2"] = dict(
    X=[float(x) for x in Xs], rms=[float(v) for v in rms_X],
    mean_rms=float(rms_X.mean()), std_rms=float(rms_X.std()),
    mean_var=float((rms_X**2).mean()), std_var=float((rms_X**2).std()),
    min_rms=float(rms_X.min()), max_rms=float(rms_X.max()),
    frac_above_identified=float(np.mean(rms_X > RMS_ID)),
    rms_at_1e5=prime_window_rms(1e5, L0), rms_at_1e6=prime_window_rms(1e6, L0),
    rms_at_1e7=prime_window_rms(1e7, L0),
)
# tendance variance vs log X (fenetres chevauchantes: erreur naive, a lire comme ordre)
A = np.vstack([np.ones_like(Xs), np.log(Xs)]).T
coef, *_ = np.linalg.lstsq(A, rms_X**2, rcond=None)
out["prime_var_trend_vs_logX"] = dict(intercept=float(coef[0]), slope_per_logX=float(coef[1]))
# longueur de fenetre, premiers
out["prime_L_scaling"] = {}
for X in [1e5, 1e6]:
    out["prime_L_scaling"][str(int(X))] = {
        str(L): prime_window_rms(X, L) for L in [0.1, 0.35, L0, 1.5, 3.0]
        if X * math.exp(L) <= NMAX}
out["prime_long_window_1e4_2e7"] = prime_window_rms(1e4, math.log(2e7 / 1e4), npts=200001)
# ecart mesure-identifie en unites de fluctuation fenetre (controle brouille)
sig_rms = out["scrambled_full_family_window"]["10000000"]["std_rms"]
out["gap_in_window_sigma_scrambled"] = GAP / sig_rms
out["gap_in_window_sigma_prime_sliding"] = GAP / float(rms_X.std())

# ---------- 5. Sensibilite OFF (paire miroir, convention audits) ----------
def off_excess_var(beta, T, X, L=L0):
    d = beta - 0.5
    # moyenne fenetre log de y^{2d} et y^{-2d}
    def mean_pow(s):
        return X**s * (math.exp(s * L) - 1) / (s * L) if abs(s) > 1e-12 else 1.0
    var = (mean_pow(2 * d) / (beta**2 + T**2)
           + mean_pow(-2 * d) / ((1 - beta)**2 + T**2))
    return var - 2.0 / (0.25 + T**2)

off = []
for T in [float(gam[0]), 50.0, 100.0, 500.0]:
    for beta in [0.501, 0.51, 0.53, 0.55, 0.6, 0.7]:
        ex = off_excess_var(beta, T, 1e7)
        off.append(dict(T=T, beta=beta, excess_var=ex,
                        excess_over_deficit=ex / DEFICIT_VAR,
                        predicted_rms_no_cross=math.sqrt(max(V_TOT + ex, 0))))
out["off_sensitivity_X1e7"] = off
# delta minimal detectable: exces = deficit + 2 sigma_var (masquage fenetre)
sig_var = out["scrambled_full_family_window"]["10000000"]["std_var"]
out["window_sigma_var_scrambled"] = sig_var
mask = DEFICIT_VAR + 2 * sig_var
out["masking_capacity_var_deficit_plus_2sigma"] = mask
dmin = {}
for T in [float(gam[0]), 50.0, 100.0, 500.0, 2000.0]:
    lo, hi = 0.0, 0.49
    if off_excess_var(0.5 + hi, T, 1e7) < mask:
        dmin[str(T)] = None
    else:
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            if off_excess_var(0.5 + mid, T, 1e7) < mask:
                lo = mid
            else:
                hi = mid
        dmin[str(T)] = 0.5 * (lo + hi)
out["delta_min_unmaskable_X1e7"] = dmin
# croissance exces avec X: pente dV/dlogX = 2 delta * terme croissant approx
out["off_trend_slope_examples"] = {
    f"beta{b}_T{int(T)}": 2 * (b - 0.5) * (1e7 ** (2 * (b - 0.5))) / (b**2 + T**2)
    for b, T in [(0.51, 50), (0.55, 50), (0.6, 100), (0.51, float(gam[0]))]}

with open("results.json", "w") as f:
    json.dump(out, f, indent=1)
print(json.dumps({k: v for k, v in out.items()
                  if k not in ("prime_sliding_windows_L_ln2", "off_sensitivity_X1e7",
                               "family_budget", "deterministic_family_window_rms_L_ln2")},
                 indent=1))
print("family:", [(f["N"], round(f["rms"], 6), round(f["gap_to_id"], 6)) for f in fam])
print("det window:", det)
print("prime sliding: mean/std/min/max/frac>id",
      out["prime_sliding_windows_L_ln2"]["mean_rms"], out["prime_sliding_windows_L_ln2"]["std_rms"],
      out["prime_sliding_windows_L_ln2"]["min_rms"], out["prime_sliding_windows_L_ln2"]["max_rms"],
      out["prime_sliding_windows_L_ln2"]["frac_above_identified"])
print("off:", [(round(o["T"],1), o["beta"], round(o["excess_var"],6),
               round(o["excess_over_deficit"],2)) for o in off])
