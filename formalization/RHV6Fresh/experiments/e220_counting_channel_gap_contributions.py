#!/usr/bin/env python3
"""E220 — canal de comptage d'E204, contributions des zéros ÉCART PAR ÉCART (mission E218–E223, 2026-10-13).

Conventions (identiques à E204) :
  * J0(x) = sum_{q^k <= x} 1/k, MILIEU des sauts (J0(p) = J0(p−) + 1/2 en un premier p) ;
  * fond F(x) = li(x) − log 2 + int_x^inf dt/(t(t^2−1) log t) ;
  * b_rho(x) = −2 m Re Ei(rho log x), branche principale (paire rho, conj rho regroupée) ;
  * reste R_J = J0 − F = sum_rho b_rho (formule explicite de Riemann, convergence conditionnelle ordonnée par hauteur ; NON
    formalisée dans Lean ni dans Mathlib : elle est une donnée de référence, jamais un théorème du dépôt) ;
  * complément EXACT défini par différence C_m = R_J − sum_{j<=m} b_j : son existence n'est PAS une borne.
  * canal pi : pi0(x) = sum_{k<=K} mu(k)/k J0(x^{1/k}), K = floor(log2 x) (les termes k > K ont J0(x^{1/k}) = 0 et leur part de la
    formule explicite est nulle) ; F_pi, b^pi_rho définis de même ; reste R_pi = pi0 − F_pi.
Par écart [p_n, p_{n+1}] (valeurs aux premiers, milieux des sauts) :
  Delta J0_n = 1/2 + 1/2 + sum des puissances q^k (k >= 2) strictement dans l'écart, poids 1/k ;
  Delta R_n = sum_{j<=m} Delta b_{j,n} + Delta C_{m,n}  (identité vérifiée écart par écart).
Zéros : 5000 publiés (Odlyzko), m = 1. PORTÉE : observations ; aucune borne ; aucun zéro synthétique.
"""
import os, csv, json, math, time
import numpy as np
import mpmath as mp
from scipy.special import exp1, expi
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e220_counting_channel_gap_contributions"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
LOG = []
XMAX = 100000


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


def ei(z):
    return -exp1(-z) + 1j * np.pi * np.sign(np.imag(z))


def bsum(x, Ts):
    """sum_j b_{rho_j}(x), rho_j = 1/2 + i T_j, x vecteur, par blocs."""
    u = np.log(np.asarray(x, float))
    out = np.zeros(len(u))
    for k in range(0, len(Ts), 250):
        Tb = np.asarray(Ts[k:k + 250])[:, None]
        out += -2 * np.real(ei((0.5 + 1j * Tb) * u[None, :])).sum(axis=0)
    return out


def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


PR = sieve(XMAX + 100)
P = PR[PR <= XMAX].astype(float)
NP = len(P)
z = complex(.5, TS[0]) * 1.7
check("Ei vectorisé = mpmath.ei", abs(ei(np.array([z]))[0] - complex(mp.ei(z))) < 1e-12)

# comptage exact J0 aux premiers (milieu des sauts)
pp = []  # puissances q^k, k >= 2, avec poids 1/k
for q in PR:
    if q * q > XMAX:
        break
    k, v = 2, q * q
    while v <= XMAX:
        pp.append((v, 1.0 / k)); k += 1; v *= q
pp.sort()
ppv = np.array([v for v, _ in pp], float); ppw = np.array([w for _, w in pp])


def J0(x):
    """J0 en un point x quelconque (milieu des sauts aux puissances de premiers)."""
    n_p = np.searchsorted(P, x, side="right") - 0.5 * np.isin(x, P)
    cw = np.concatenate([[0], np.cumsum(ppw)])
    i_r = np.searchsorted(ppv, x, side="right"); i_l = np.searchsorted(ppv, x, side="left")
    return n_p + 0.5 * (cw[i_r] + cw[i_l])


mp.mp.dps = 20
tail = lambda x: float(mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [x, mp.inf]))
Fv = np.array([expi(math.log(x)) - math.log(2) + tail(x) for x in P])
check("fond F : li = Ei(log x) conforme à mpmath", abs(expi(math.log(1000.0)) - float(mp.li(1000))) < 1e-9)
J = J0(P)
check("J0 aux premiers : saut demi + demi", abs(J[1] - J[0] - 1.0) < 1e-12 and abs(J[0] - 0.5) < 1e-12, f"J0(2) = {J[0]}")
RJ = J - Fv

# contributions par zéro
b1 = bsum(P, TS[:1]); b2 = bsum(P, TS[1:2]); b3 = bsum(P, TS[2:3])
S300 = bsum(P, TS[:300])
S5000 = bsum(P, TS)
dRJ = np.diff(RJ)
d = {"b1": np.diff(b1), "b2": np.diff(b2), "b3": np.diff(b3), "S3": np.diff(b1 + b2 + b3), "S300": np.diff(S300),
     "S5000": np.diff(S5000)}
C = {m: RJ - s for m, s in ((0, 0 * RJ), (1, b1), (3, b1 + b2 + b3), (300, S300), (5000, S5000))}
dC = {m: np.diff(v) for m, v in C.items()}
ident = max(np.max(np.abs(dRJ - (d[k] + dC[m]))) for k, m in (("b1", 1), ("S3", 3), ("S300", 300), ("S5000", 5000)))
check("identité écart par écart Delta R = sum Delta b + Delta C_m (m = 1, 3, 300, 5000)", ident < 1e-9,
      f"écart max {ident:.1e} (le complément est défini par différence : vérification arithmétique, pas une borne)")
# ΔJ0 par écart : 1 + puissances internes
dJ = np.diff(J)
inner = np.array([ppw[(ppv > P[i]) & (ppv < P[i + 1])].sum() for i in range(NP - 1)])
check("Delta J0 = 1 + puissances strictement intérieures (9591 écarts)", np.max(np.abs(dJ - 1 - inner)) < 1e-12,
      f"écarts contenant une puissance : {int(np.sum(inner > 0))}")

trunc = C[5000]
rms = lambda v: float(np.sqrt(np.mean(v ** 2)))
LOG.append(f"- troncature (5000 zéros) : RMS de C_5000 aux premiers {rms(trunc):.3f}, max {np.max(np.abs(trunc)):.3f} ; "
           f"RMS de C_300 {rms(C[300]):.3f}, de C_3 {rms(C[3]):.3f}, de R_J {rms(RJ):.3f}")
check("troncature décroissante en m (RMS sur les 9592 premiers)", rms(C[5000]) < rms(C[300]) < rms(C[3]) < rms(C[0]))
rows_stat = []
for key, m in (("b1", 1), ("b2", None), ("b3", None), ("S3", 3), ("S300", 300), ("S5000", 5000)):
    v = d[key]
    same = float(np.mean(np.sign(v) == np.sign(dRJ)))
    corr = float(np.corrcoef(v, dRJ)[0, 1])
    row = dict(contribution=key, rms_par_ecart=rms(v), fraction_meme_signe_que_DeltaR=same, correlation_DeltaR=corr)
    if m is not None:
        row["rms_DeltaC_m"] = rms(dC[m])
    rows_stat.append(row)
LOG.append("- par écart : " + " ; ".join(f"{r['contribution']} RMS {r['rms_par_ecart']:.3e} signe commun avec ΔR "
                                         f"{r['fraction_meme_signe_que_DeltaR']:.3f} corr {r['correlation_DeltaR']:.3f}"
                                         for r in rows_stat))
check("ΔR par écart n'est porté par aucun des trois premiers zéros seuls (|corr| < 0,5)",
      all(abs(r["correlation_DeltaR"]) < .5 for r in rows_stat[:3]), "")
check("la somme de 5000 zéros reproduit ΔR par écart mieux que trois zéros (corrélation)",
      rows_stat[5]["correlation_DeltaR"] > rows_stat[3]["correlation_DeltaR"],
      f"{rows_stat[3]['correlation_DeltaR']:.3f} → {rows_stat[5]['correlation_DeltaR']:.3f}")
# comparaison par écart du complément et de la troncature
ratio_c = np.abs(dC[5000]) / np.maximum(np.abs(dRJ), 1e-300)
LOG.append(f"- |ΔC_5000|/|ΔR| par écart : médiane {np.median(ratio_c):.3f}, quantile 90 % {np.quantile(ratio_c, .9):.3f} "
           f"(le complément n'est pas petit écart par écart à cette troncature)")

# canal pi (Möbius), 300 zéros
mu = {1: 1, 2: -1, 3: -1, 4: 0, 5: -1, 6: 1, 7: -1, 8: 0, 9: 0, 10: 1, 11: -1, 12: 0, 13: -1, 14: 1, 15: 1, 16: 0}
pi0 = np.arange(1, NP + 1) - 0.5
Kx = np.floor(np.log2(P)).astype(int)
Fpi = np.zeros(NP); bpi300 = np.zeros(NP); Jk = np.zeros(NP)
for k in range(1, 17):
    if mu[k] == 0:
        continue
    m_ = Kx >= k
    y = P[m_] ** (1.0 / k)
    Jk[m_] += mu[k] / k * J0(y)
    Fpi[m_] += mu[k] / k * np.array([expi(math.log(t)) - math.log(2) + tail(t) for t in y])
    bpi300[m_] += mu[k] / k * bsum(y, TS[:300])
check("pi0 = sum mu(k)/k J0(x^{1/k}) aux premiers (milieu des sauts)", np.max(np.abs(Jk - pi0)) < 1e-9,
      f"écart {np.max(np.abs(Jk - pi0)):.1e}")
Rpi = pi0 - Fpi
Cpi = Rpi - bpi300
LOG.append(f"- canal pi : RMS de R_pi {rms(Rpi):.3f}, du complément C^pi_300 {rms(Cpi):.3f} ; Δ par écart : RMS ΔR_pi "
           f"{rms(np.diff(Rpi)):.3e}, RMS ΔC^pi_300 {rms(np.diff(Cpi)):.3e}")
check("canal pi : 300 zéros réduisent le reste (RMS)", rms(Cpi) < rms(Rpi))

with open(os.path.join(OUT, "e220_contributions_par_ecart.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["p_n", "p_n+1", "DeltaJ0", "DeltaF", "DeltaR_J", "Db1", "Db2", "Db3", "DS3", "DS300", "DS5000", "DC3",
                "DC300", "DC5000", "DeltaR_pi", "DC_pi_300"])
    dF = np.diff(Fv); dRpi = np.diff(Rpi); dCpi = np.diff(Cpi)
    for i in range(NP - 1):
        w.writerow([int(P[i]), int(P[i + 1])] + [f"{v:.10e}" for v in (dJ[i], dF[i], dRJ[i], d["b1"][i], d["b2"][i], d["b3"][i],
                    d["S3"][i], d["S300"][i], d["S5000"][i], dC[3][i], dC[300][i], dC[5000][i], dRpi[i], dCpi[i])])
with open(os.path.join(OUT, "e220_statistiques.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=["contribution", "rms_par_ecart", "fraction_meme_signe_que_DeltaR", "correlation_DeltaR",
                                      "rms_DeltaC_m"])
    w.writeheader(); w.writerows(rows_stat)

# figures
fig, ax = plt.subplots(3, 1, figsize=(13, 11))
sl = slice(0, 120)
xs = P[:-1][sl]
ax[0].plot(xs, dRJ[sl], "-o", ms=3, color="#333", lw=1, label="ΔR_J (exact)")
for i, k in enumerate(("b1", "b2", "b3")):
    ax[0].plot(xs, d[k][sl], "-", color=PAL[i], lw=1.5, label=f"Δb zéro {i + 1}")
ax[0].plot(xs, d["S3"][sl], "-", color=PAL[3], lw=2, label="Δ(b1+b2+b3)")
ax[0].set_title("Canal de comptage J : contributions SUR CHAQUE ÉCART (120 premiers écarts)")
ax[1].plot(xs, dRJ[sl], "-o", ms=3, color="#333", lw=1, label="ΔR_J")
ax[1].plot(xs, d["S5000"][sl], "-", color=PAL[0], lw=1.5, label="Δ(somme de 5000 zéros)")
ax[1].plot(xs, dC[5000][sl], "-", color=PAL[1], lw=1.5, label="ΔC_5000 (complément exact par différence)")
ax[1].plot(xs, dC[3][sl], "-", color=PAL[2], lw=1, label="ΔC_3")
for x_ in ax[:2]:
    x_.set_xscale("log"); x_.set_xlabel("p_n (échelle log)"); x_.grid(alpha=.25); x_.legend(fontsize=8)
ax[2].plot(P, RJ, color="#333", lw=.8, label="R_J = J0 − F")
ax[2].plot(P, C[3], color=PAL[2], lw=.8, label="C_3")
ax[2].plot(P, C[5000], color=PAL[1], lw=.8, label="C_5000 (troncature)")
ax[2].set_xscale("log"); ax[2].set_xlabel("x = p (échelle log)"); ax[2].grid(alpha=.25); ax[2].legend(fontsize=8)
ax[2].set_title("Reste et compléments aux premiers (9592 premiers ≤ 10^5)")
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e220_fig_ecarts_canal_comptage.{ext}"), dpi=120)
plt.close(fig)

fig, ax = plt.subplots(figsize=(9, 5))
for i, k in enumerate(("b1", "b2", "b3", "S300", "S5000")):
    ax.plot(dRJ, d[k], ".", ms=1.5, color=PAL[i], label=f"{k} (corr {np.corrcoef(d[k], dRJ)[0, 1]:.2f})")
ax.plot([-1, 1.5], [-1, 1.5], color="#333", lw=1)
ax.set_xlim(-0.6, 1.2); ax.set_ylim(-0.6, 1.2)
ax.set_xlabel("ΔR_J par écart"); ax.set_ylabel("Δ contribution par écart")
ax.set_title("Qui porte l'incrément du reste sur un écart ?")
ax.legend(fontsize=8, markerscale=5); ax.grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e220_fig_attribution.{ext}"), dpi=120)
plt.close(fig)

metrics = dict(premiers=NP, ecarts=NP - 1, zeros=5000, rms_C5000=rms(C[5000]), rms_RJ=rms(RJ), duree_s=round(time.time() - T0, 1),
               pass_=sum(": PASS" in l for l in LOG), fail=sum(": FAIL" in l for l in LOG), stats=rows_stat)
json.dump(metrics, open(os.path.join(OUT, "e220_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e220_output.md"), "w").write("# E220 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print({k: v for k, v in metrics.items() if k != "stats"})
