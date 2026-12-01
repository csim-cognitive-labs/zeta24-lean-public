#!/usr/bin/env python3
"""E329 — fenêtres d'écarts premiers consécutifs (50, 300, 2000 écarts), trois premiers zéros, canaux J et pi.

Conventions (E204/E205/E328) :
  F(x)   = li(x) - log 2 + sum_k E1(2k log x)             fond du canal J (puissances premières pondérées 1/k)
  b_j(x) = -2 Re Ei(rho_j log x)                         contribution exacte du zéro j et de son conjugué au canal J
  B_M, a_j : inversion de Möbius, termes m tels que x^(1/m) >= 2
  J0, pi0 : comptages arithmétiques (crible), convention de demi-saut aux points de saut.
Bornes des fenêtres : définies par les seuls premiers. Convention principale : milieux m_n = (p_n + p_{n+1})/2
(aucun saut aux bornes) ; contrôles : bornes p_n^-, p_n (demi-saut), p_n^+.
Trois familles de points TENUES SÉPARÉES : intersections de b_j avec 0 (rencontre de F + b_j avec le fond),
extrema de b_j (T_j log x = pi/2 + k pi, exact pour beta = 1/2), contacts propres de la Tour x^rho/rho
(T_j log x - arg rho_j = k pi) ; événements premiers p_n.
Témoins : suites synthétiques d'E327 (Cramér 2/log n, Cramér mod 6, écarts permutés par classe) — ce ne sont
PAS des suites de premiers. Aucun zéro n'est fabriqué : seuls les zéros publiés d'Odlyzko sont utilisés.
Partie W : sommes pondérées S_alpha(m) = sum_{n<m} (g_n - log p_n) p_n^(-alpha), premiers seuls, jusqu'à 10^8.
"""
from pathlib import Path
import json, math, sys, time
import numpy as np
from scipy.special import expi, exp1
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = Path(__file__).resolve().parent
ROOT = OUT.parent
sys.path.insert(0, str(ROOT / "E327_PrimeQuantitativeGrammar"))
from e327_common import Seq, get_primes            # noqa: E402
from e327_controls import ctrl_cramer, ctrl_b      # noqa: E402

ZEROS = np.array([float(l.split()[0]) for l in (ROOT / "data/odlyzko_zeros1_first5000.txt").read_text().split("\n") if l.strip()])
T3 = ZEROS[:3]
COL = ["#1764b0", "#dc791b", "#8256c9"]
LOG = []
def log(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); LOG.append(s)

def sieve(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for p in range(2, math.isqrt(n) + 1):
        if s[p]: s[p * p::p] = False
    return np.flatnonzero(s)

def mu(n):
    k, d = 0, 2
    while d * d <= n:
        if n % d == 0:
            n //= d; k += 1
            if n % d == 0: return 0
        d += 1
    return -1 if (k + (n > 1)) % 2 else 1

def corr(u):
    u = np.atleast_1d(u)
    return -np.log(2) + np.sum(exp1(2 * np.arange(1, 60)[:, None] * u[None, :]), axis=0)

def Fbg(x):
    u = np.log(x); return expi(u) + corr(u)

def bz(T, x):
    """Contribution exacte au canal J, tableau (len(T), len(x))."""
    return -2 * np.real(expi((0.5 + 1j * np.asarray(T))[:, None] * np.log(x)[None, :]))

def mobius_channel(T, x):
    """B_M(x) et a_j(x) : inversion de Möbius, termes x^(1/m) >= 2."""
    x = np.asarray(x, float); M = int(np.floor(np.log(x.max()) / np.log(2)))
    B = np.zeros_like(x); a = np.zeros((len(T), len(x)))
    for m in range(1, M + 1):
        c = mu(m)
        if not c: continue
        msk = x >= 2.0 ** m; y = x[msk] ** (1.0 / m)
        B[msk] += c / m * Fbg(y)
        a[:, msk] += c / m * bz(T, y)
    return B, a

def counts(P, x, side):
    """pi0, J0 en x ; side='mid' demi-saut, 'left' limite gauche, 'right' limite droite."""
    pw, wt = [], []
    xmax = float(np.max(x))
    for p in P:
        z, k = int(p), 1
        while z <= xmax:
            pw.append(z); wt.append(1.0 / k); z *= int(p); k += 1
    o = np.argsort(pw); pw = np.array(pw, float)[o]; wt = np.array(wt)[o]; cw = np.r_[0, np.cumsum(wt)]
    Pf = np.asarray(P, float)
    lo_p = np.searchsorted(Pf, x, "left"); hi_p = np.searchsorted(Pf, x, "right")
    lo = np.searchsorted(pw, x, "left"); hi = np.searchsorted(pw, x, "right")
    if side == "left": return lo_p.astype(float), cw[lo]
    if side == "right": return hi_p.astype(float), cw[hi]
    return 0.5 * (lo_p + hi_p), cw[lo] + 0.5 * (cw[hi] - cw[lo])

def contact_families(T, xlo, xhi):
    """Trois familles exactes pour beta = 1/2 : extrema de b_j, contacts propres de x^rho/rho ; intersections b_j = 0 par grille."""
    fam = {}
    u0, u1 = np.log(xlo), np.log(xhi)
    for j, t in enumerate(T):
        k = np.arange(math.ceil((t * u0 - np.pi / 2) / np.pi), math.floor((t * u1 - np.pi / 2) / np.pi) + 1)
        ext = np.exp((np.pi / 2 + k * np.pi) / t)
        th = np.angle(0.5 + 1j * t)
        k2 = np.arange(math.ceil((t * u0 - th) / np.pi), math.floor((t * u1 - th) / np.pi) + 1)
        own = np.exp((th + k2 * np.pi) / t)
        g = np.exp(np.linspace(u0, u1, 400000)); v = bz([t], g)[0]
        s = np.flatnonzero(np.sign(v[1:]) != np.sign(v[:-1]))
        inter = g[s] - v[s] * (g[s + 1] - g[s]) / (v[s + 1] - v[s])
        fam[j] = dict(extrema=ext, own_contacts=own, background_intersections=inter)
    return fam

# ---------------------------------------------------------------- Partie A : fenêtres de 50, 300, 2000 écarts
P_ALL = sieve(20000)
RES = {"zeros_used": T3.tolist(), "verification_E328": json.loads((OUT / "e328_verification.json").read_text())}

def window_study(ngaps, synthetic=None, label="premiers"):
    P = P_ALL[: ngaps + 2] if synthetic is None else synthetic[: ngaps + 2]
    mids = 0.5 * (P[:-1] + P[1:])                       # m_n, n = 0..ngaps
    F = Fbg(mids); b = bz(T3, mids); S = b.sum(0)
    _, J0 = counts(P, mids, "mid"); EJ = J0 - F
    B, a = mobius_channel(T3, mids); pi0, _ = counts(P, mids, "mid"); Epi = pi0 - B; A = a.sum(0)
    dEJ, dS, db = np.diff(EJ), np.diff(S), np.diff(b, axis=1)
    dEpi, dA = np.diff(Epi), np.diff(A)
    cross = dS ** 2 - (db ** 2).sum(0)
    g = np.diff(P[: ngaps + 2]).astype(float)
    rlog = (g[1:] - np.log(P[1: ngaps + 1])) / np.log(P[1: ngaps + 1])   # r_n / log p_n, gap p_{n+1}->p_{n+2}... aligned below
    out = dict(label=label, ngaps=int(ngaps), x_range=[float(mids[0]), float(mids[-1])],
               J=dict(corr_dS_dE=float(np.corrcoef(dS, dEJ)[0, 1]),
                      sign_agreement=float(np.mean(np.sign(dS) == np.sign(dEJ))),
                      explained_share=float(1 - np.sum((dEJ - dS) ** 2) / np.sum((dEJ - dEJ.mean()) ** 2)),
                      rms_complement_level=float(np.sqrt(np.mean((EJ - S) ** 2))),
                      rms_correction_level=float(np.sqrt(np.mean(EJ ** 2)))),
               pi=dict(corr_dA_dE=float(np.corrcoef(dA, dEpi)[0, 1]),
                       sign_agreement=float(np.mean(np.sign(dA) == np.sign(dEpi))),
                       rms_complement_level=float(np.sqrt(np.mean((Epi - A) ** 2))),
                       rms_correction_level=float(np.sqrt(np.mean(Epi ** 2)))),
               cross_terms=dict(fraction_negative=float(np.mean(cross < 0)),
                                sum_cross_over_sum_diag=float(cross.sum() / (db ** 2).sum())))
    return out, dict(P=P, mids=mids, F=F, b=b, S=S, EJ=EJ, B=B, a=a, A=A, Epi=Epi, dEJ=dEJ, dS=dS, db=db)

t0 = time.time()
RES["windows"] = {}
DATA = {}
for ng in (50, 300, 2000):
    o, d = window_study(ng); RES["windows"][ng] = o; DATA[ng] = d
    log(f"[A] {ng} écarts : J corr={o['J']['corr_dS_dE']:.3f} signe={o['J']['sign_agreement']:.3f} "
        f"part={o['J']['explained_share']:.3f} | pi corr={o['pi']['corr_dA_dE']:.3f} | croisés<0 {o['cross_terms']['fraction_negative']:.3f}")

# Lien exact demande J par écart <-> résidu d'écart r_n (aucune approximation non contrôlée) :
# entre m_n et m_{n+1} la demande vaut [saut 1 en p_{n+1}] + [puissances premières dans ]m_n, m_{n+1}[] - (F(m_{n+1}) - F(m_n)).
d = DATA[300]; P = d["P"]
jumps = np.diff(counts(P, d["mids"], "mid")[1])
dF = np.diff(d["F"])
g_mid = d["mids"][1:] - d["mids"][:-1]
r_over_log = -(g_mid - np.log(P[1:-1])) / np.log(P[1:-1])
RES["demand_link"] = dict(
    identity_max_error=float(np.max(np.abs(d["dEJ"] - (jumps - dF)))),
    corr_demand_vs_minus_r_over_log=float(np.corrcoef(d["dEJ"], r_over_log)[0, 1]),
    rms_demand_minus_proxy=float(np.sqrt(np.mean((d["dEJ"] - (1 + r_over_log) + 1) ** 2))),
    note="demande J sur ]m_n, m_{n+1}] = sauts - DeltaF ; avec h_n = m_{n+1}-m_n, 1 - h_n/log p_{n+1} = -(h_n - log p)/log p : "
         "le résidu d'écart au poids 1/log p (E327) est le premier ordre de la demande J par écart.")
log("[A] lien demande/résidu :", RES["demand_link"])

# sensibilité : bornes p^-, p (demi-saut), p^+ ; troncature 3/10/100/1000/5000 zéros
P = P_ALL[:302]
sens = {}
for side in ("left", "mid", "right"):
    _, J0 = counts(P, P.astype(float), side); E = J0 - Fbg(P.astype(float)); S = bz(T3, P.astype(float)).sum(0)
    sens[side] = dict(corr=float(np.corrcoef(np.diff(S), np.diff(E))[0, 1]), rms_complement=float(np.sqrt(np.mean((E - S) ** 2))))
RES["sensitivity_bounds_at_primes"] = sens
mids = DATA[300]["mids"]; EJ = DATA[300]["EJ"]
trunc = {}
for N in (3, 10, 100, 1000, 5000):
    S = np.zeros_like(mids)
    for s in range(0, N, 500):
        S += bz(ZEROS[s:min(N, s + 500)], mids).sum(0)
    trunc[N] = dict(rms_complement=float(np.sqrt(np.mean((EJ - S) ** 2))),
                    corr_increments=float(np.corrcoef(np.diff(S), np.diff(EJ))[0, 1]))
RES["truncation_J_300gaps"] = trunc
log("[A] bornes :", sens); log("[A] troncature :", trunc)
# prime powers inside gaps
pp_in_gap = int(np.sum(np.abs(jumps - 1) > 1e-12))
RES["prime_powers_inside_windows_300"] = pp_in_gap

# ---------------------------------------------------------------- Partie B : trois familles de points, séparées
x0, x1 = DATA[300]["mids"][0], DATA[300]["mids"][-1]
fam = contact_families(T3, x0, x1)
Plog = np.log(P_ALL[(P_ALL > x0) & (P_ALL < x1)].astype(float))
fam_stats = {}
rng = np.random.default_rng(329)
for j in range(3):
    st = {}
    for name, pts in fam[j].items():
        lp = np.log(pts)
        dmin = np.min(np.abs(lp[:, None] - Plog[None, :]), axis=1)          # distance log au premier le plus proche
        # référence : le MÊME réseau (pas pi/T en log x) translaté d'une phase uniforme ; il répond à la seule question
        # « la phase du réseau est-elle particulière vis-à-vis des premiers ? »
        ref = []
        for _ in range(400):
            lq = lp + rng.uniform(0, np.pi / T3[j])
            lq = lq[lq < np.log(x1)]
            ref.append(np.median(np.min(np.abs(lq[:, None] - Plog[None, :]), axis=1)))
        st[name] = dict(count=int(len(pts)), median_log_distance_to_prime=float(np.median(dmin)),
                        reference_median=float(np.median(ref)), reference_q05_q95=[float(np.quantile(ref, .05)), float(np.quantile(ref, .95))])
    # distances entre familles (elles ne coïncident pas) : décalages exacts
    st["extrema_minus_own_contacts_log_offset"] = float((np.pi / 2 - np.angle(0.5 + 1j * T3[j])) / T3[j])
    fam_stats[f"Z{j+1}"] = st
RES["point_families_300gaps"] = fam_stats
log("[B] familles :", json.dumps(fam_stats)[:600])

# déphasages par écart
d = DATA[300]; P = d["P"]
ph_inc = np.array([T3[j] * np.log(P[2:].astype(float) / P[1:-1]) for j in range(3)])
RES["dephasing_300gaps"] = dict(mean_phase_increment=[float(v) for v in ph_inc.mean(1)],
                               max_phase_increment=[float(v) for v in ph_inc.max(1)],
                               relative_phase_12_total=float((T3[1] - T3[0]) * np.log(P[-1] / P[1])))

# ---------------------------------------------------------------- Partie C : témoins synthétiques d'E327 (même horizon)
wit = {"cramer_2_over_log": [], "cramer_mod6": [], "class_permuted_gaps": []}
base = Seq(P_ALL[:400])
for seed in range(60):
    r = np.random.default_rng(1000 + seed)
    c1 = ctrl_cramer(3000, r).p; c2 = ctrl_cramer(3000, r, mod6=True).p; c3 = ctrl_b(base, r).p
    for key, Q in (("cramer_2_over_log", c1), ("cramer_mod6", c2), ("class_permuted_gaps", c3)):
        if len(Q) < 302: continue
        o, _ = window_study(300, synthetic=Q, label=key)
        wit[key].append(o["J"]["corr_dS_dE"])
RES["witnesses_corr_J_300gaps"] = {k: dict(n=len(v), median=float(np.median(v)), q95=float(np.quantile(v, .95)), max=float(np.max(v)))
                                   for k, v in wit.items()}
log("[C] témoins :", RES["witnesses_corr_J_300gaps"], " réel :", RES["windows"][300]["J"]["corr_dS_dE"])

# ---------------------------------------------------------------- Partie W : sommes pondérées au poids p^-alpha
Pbig = get_primes(100_000_000)
ALPHAS = (0.5, 0.55, 0.6, 0.75, 0.9, 1.0)
def weighted(p, alphas):
    g = np.diff(p).astype(float); lp = np.log(p[:-1].astype(float)); r = g - lp
    res = {}
    for al in alphas:
        S = np.cumsum(r * np.exp(-al * lp))
        dec = {}
        for k in range(3, 9):
            lo, hi = np.searchsorted(p, 10 ** k), np.searchsorted(p, 10 ** (k + 1)) - 1
            if hi <= lo or hi >= len(S): continue
            dec[k] = float(np.max(np.abs(S[lo:hi] - S[hi])))       # oscillation résiduelle par décade
        ks = np.array(sorted(dec)); osc = np.array([dec[k] for k in ks])
        slope = float(np.polyfit(ks * np.log(10), np.log(osc), 1)[0]) if len(ks) > 2 else None
        res[al] = dict(final=float(S[-1]), max_abs=float(np.max(np.abs(S))), decade_oscillation=dec,
                       oscillation_exponent=slope, rh_prediction_exponent=0.5 - al)
    return res
RES["weighted_sums_primes_1e8"] = weighted(Pbig, ALPHAS)
for al in ALPHAS:
    w = RES["weighted_sums_primes_1e8"][al]
    log(f"[W] alpha={al}: max|S|={w['max_abs']:.3f} final={w['final']:.4f} exposant oscillation={w['oscillation_exponent']} (RH: {0.5-al:+.2f})")
rngw = np.random.default_rng(4329)
RES["weighted_sums_cramer_1e8"] = weighted(ctrl_cramer(100_000_000, rngw).p, ALPHAS)
for al in ALPHAS:
    w = RES["weighted_sums_cramer_1e8"][al]
    log(f"[W-Cramér] alpha={al}: max|S|={w['max_abs']:.3f} exposant oscillation={w['oscillation_exponent']}")

# ---------------------------------------------------------------- figures
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False})
d = DATA[300]
fig, ax = plt.subplots(3, 1, figsize=(13, 10), sharex=True)
for j in range(3): ax[0].plot(d["mids"], d["b"][j], color=COL[j], lw=1, label=f"b{j+1} exact (Ei)")
ax[0].plot(d["mids"], d["S"], color="black", lw=1.6, label="somme des trois")
ax[0].plot(d["mids"], d["EJ"], color="#c62828", lw=1, label="correction attendue J0 − F")
ax[0].set_ylabel("canal J, aux milieux d'écarts"); ax[0].legend(ncol=5, fontsize=7)
ax[0].set_title("E329 : 300 écarts premiers consécutifs, trois premiers zéros, canaux J et π")
ax[1].plot(d["mids"], d["A"], color="black", lw=1.4, label="somme a_j (π, Möbius)")
ax[1].plot(d["mids"], d["Epi"], color="#c62828", lw=1, label="π0 − B_M")
ax[1].plot(d["mids"], d["Epi"] - d["A"], color=".55", lw=.8, label="complément")
ax[1].set_ylabel("canal π"); ax[1].legend(ncol=3, fontsize=7)
ax[2].bar(d["mids"][1:], d["dEJ"], width=np.diff(d["mids"]) * .8, color="#c62828", alpha=.5, label="demande J par écart")
ax[2].plot(d["mids"][1:], d["dS"], color="black", lw=1, label="variation de la somme des trois zéros")
ax[2].set_ylabel("variation par écart"); ax[2].set_xlabel("x"); ax[2].legend(fontsize=7)
fig.tight_layout()
for e in ("png", "svg"): fig.savefig(OUT / f"E329_fenetres_300_ecarts.{e}", dpi=160, bbox_inches="tight")
plt.close(fig)
fig, ax = plt.subplots(1, 2, figsize=(13, 4.5))
for i, (key, lab) in enumerate((("weighted_sums_primes_1e8", "premiers"), ("weighted_sums_cramer_1e8", "Cramér 2/log n (synthétique)"))):
    for al in ALPHAS:
        dd = RES[key][al]["decade_oscillation"]; ks = sorted(dd)
        ax[i].semilogy(ks, [dd[k] for k in ks], marker="o", label=f"α={al}")
    ax[i].set_title(f"oscillation résiduelle de S_α par décade — {lab}"); ax[i].set_xlabel("décade log10 x"); ax[i].legend(fontsize=7)
fig.tight_layout()
for e in ("png", "svg"): fig.savefig(OUT / f"E329_sommes_ponderees.{e}", dpi=160, bbox_inches="tight")
plt.close(fig)

RES["runtime_s"] = round(time.time() - t0, 1)
(OUT / "E329_resultats.json").write_text(json.dumps(RES, indent=1, ensure_ascii=False, default=float))
(OUT / "E329_journal.txt").write_text("\n".join(LOG) + "\n")
log(f"terminé en {RES['runtime_s']} s")
