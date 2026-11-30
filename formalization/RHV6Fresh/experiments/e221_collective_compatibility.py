#!/usr/bin/env python3
"""E221 — responsabilité individuelle et compensation collective (mission E218–E223, 2026-10-13).

Canal de comptage J d'E204/E220 (conventions identiques ; formule explicite de Riemann = référence, non formalisée dans Lean).
Profils OFF HYPOTHÉTIQUES (jamais des zéros de zeta), toujours en QUARTET : membres 1/2 ± d + iT, conjugués inclus par
b_rho = −2 Re Ei(rho log x) (la paire rho, conj rho est regroupée ; le membre miroir 1/2 − d + iT est toujours présent).
Trois configurations, à données arithmétiques identiques (J0 inchangé) :
  (I) INSERTION d'un quartet à la hauteur T* = (T_10 + T_11)/2 : défaut Delta_I = b_{+d}(T*) + b_{−d}(T*) ;
  (P) PAIRE contre DOUBLE ON à la hauteur T_10 (même comptage) : défaut Delta_P = b_{+d} + b_{−d} − 2 b_ON, pair en d (E158, E159) ;
  (R) REMPLACEMENT du zéro 10 par le quartet à sa hauteur : défaut Delta_R = b_{+d} + b_{−d} − b_ON.
H1 : la contribution OFF impose un défaut non compensable. H2 : les autres contributions peuvent masquer le défaut sans violer
les identités testées. Test de H2 : la compensation la plus généreuse — coefficients RÉELS LIBRES c_j (multiplicités non
entières, donc PLUS de liberté que zeta) sur les 300 premières contributions ON, ajustés par moindres carrés sur une fenêtre de
premiers, puis lus hors de la fenêtre. PORTÉE : observations sur fenêtres finies ; l'exclusion d'une insertion dans la famille
AUTHENTIQUE est un THÉORÈME (insertTwo_not_reconstruct, unicité de la limite) qui n'exclut pas un membre OFF de zeta elle-même.
"""
import os, csv, json, math, time
import numpy as np
from scipy.special import exp1
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e221_collective_compatibility"); os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
PAL = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300"]
LOG = []


def check(label, cond, detail=""):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    assert cond, label


def ei(z):
    return -exp1(-z) + 1j * np.pi * np.sign(np.imag(z))


def b(x, beta, T):
    return -2 * np.real(ei((beta + 1j * T) * np.log(x)))


def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


P = sieve(100000).astype(float)
Ts = TS[9]; Tstar = 0.5 * (TS[9] + TS[10])
DS = [0.01, 0.05, 0.1, 0.25]
rows = []
# 1. parité en d de la configuration (P) : rapport du défaut entre d et 2d -> 4 (ordre 2)
for x0 in (1e3, 1e5):
    xs = np.array([x0])
    p1 = b(xs, .5 + .01, Ts) + b(xs, .5 - .01, Ts) - 2 * b(xs, .5, Ts)
    p2 = b(xs, .5 + .02, Ts) + b(xs, .5 - .02, Ts) - 2 * b(xs, .5, Ts)
    check(f"(P) paire − double ON est d'ordre 2 en d (x = {x0:.0e}) : rapport 2d/d ≈ 4 (correction d²log²x)", abs(p2[0] / p1[0] - 4) < 0.1,
          f"rapport {p2[0] / p1[0]:.5f}")
# 2. tailles des défauts par configuration et par d, comparées à la troncature C_5000 d'E220 sur les mêmes premiers
e220 = os.path.join(HERE, "e220_counting_channel_gap_contributions", "e220_contributions_par_ecart.csv")
trunc_rms = None
if os.path.exists(e220):
    dat = np.genfromtxt(e220, delimiter=",", names=True)
    trunc_rms = float(np.sqrt(np.mean(dat["DC5000"] ** 2)))
for d in DS:
    DI = b(P, .5 + d, Tstar) + b(P, .5 - d, Tstar)
    DP = b(P, .5 + d, Ts) + b(P, .5 - d, Ts) - 2 * b(P, .5, Ts)
    DR = b(P, .5 + d, Ts) + b(P, .5 - d, Ts) - b(P, .5, Ts)
    for lab, D in (("I insertion", DI), ("P paire−double", DP), ("R remplacement", DR)):
        dD = np.diff(D)
        rows.append(dict(config=lab, d=d, rms_defaut_premiers=float(np.sqrt(np.mean(D ** 2))),
                         max_defaut=float(np.max(np.abs(D))), rms_defaut_par_ecart=float(np.sqrt(np.mean(dD ** 2))),
                         defaut_a_1e5=float(D[-1]), enveloppe_haut_1e5=float(2 * 1e5 ** (.5 + d) / (abs(complex(.5 + d, Ts)) * math.log(1e5)))))
# horizon de la configuration (P) au-delà duquel l'enveloppe du défaut dépasse le niveau de troncature observé (estimation)
hz = []
for d in DS:
    lvl = trunc_rms if trunc_rms else 0.1
    # enveloppe ~ 2 x^{1/2}(x^d + x^{-d} − 2)/(|rho| log x) ≈ 2 x^{1/2}(d log x)^2/(|rho| log x) pour d log x petit
    xs = np.logspace(1, 40, 4000)
    env = 2 * np.sqrt(xs) * (xs ** d + xs ** (-d) - 2) / (abs(complex(.5, Ts)) * np.log(xs))
    ok = np.nonzero(env > lvl)[0]
    hz.append(dict(d=d, horizon_log10x=float(np.log10(xs[ok[0]])) if len(ok) else None, niveau=lvl))
LOG.append("- horizon (P) où l'enveloppe du défaut paire − double dépasse le RMS de troncature C_5000 d'E220 : " +
           ", ".join(f"d={h['d']}: 10^{h['horizon_log10x']:.2f}" for h in hz))
# 3. compensation la plus généreuse : coefficients réels libres sur 300 contributions ON
Xfit = P[(P >= 1000) & (P <= 20000)]
Xout = P[(P > 20000)]
B_fit = np.array([b(Xfit, .5, t) for t in TS[:300]]).T
B_out = np.array([b(Xout, .5, t) for t in TS[:300]]).T
comp = []
for d in DS:
    for lab, beta_fun in (("I insertion", lambda X: b(X, .5 + d, Tstar) + b(X, .5 - d, Tstar)),
                          ("R remplacement", lambda X: b(X, .5 + d, Ts) + b(X, .5 - d, Ts) - b(X, .5, Ts))):
        Dfit, Dout = beta_fun(Xfit), beta_fun(Xout)
        # chercher dc tel que B dc ≈ −D (le complément modifié compense le défaut)
        dc, *_ = np.linalg.lstsq(B_fit, -Dfit, rcond=None)
        res_in = np.sqrt(np.mean((B_fit @ dc + Dfit) ** 2)) / np.sqrt(np.mean(Dfit ** 2))
        res_out = np.sqrt(np.mean((B_out @ dc + Dout) ** 2)) / np.sqrt(np.mean(Dout ** 2))
        comp.append(dict(config=lab, d=d, residu_relatif_fenetre=float(res_in), residu_relatif_hors_fenetre=float(res_out),
                         max_abs_dc=float(np.max(np.abs(dc)))))
LOG.append("- compensation libre (300 coefficients réels, fenêtre [10^3, 2·10^4]) : " + " ; ".join(
    f"{c['config']} d={c['d']} : résidu {c['residu_relatif_fenetre']:.3f} dedans, {c['residu_relatif_hors_fenetre']:.3f} dehors"
    for c in comp))
check("H2 sur fenêtre : une compensation libre réduit le défaut dans la fenêtre d'ajustement (résidu < 1)",
      all(c["residu_relatif_fenetre"] < 1 for c in comp))
check("H2 non transportée : hors de la fenêtre le résidu reste d'ordre 1 ou plus (> 0,5) pour l'insertion",
      all(c["residu_relatif_hors_fenetre"] > .5 for c in comp if c["config"].startswith("I")))
# 4. annulations par écart dans la somme des 300 premières contributions ON
D300 = np.array([np.diff(b(P[:3000], .5, t)) for t in TS[:300]])
canc = np.abs(D300.sum(0)) / np.abs(D300).sum(0)
LOG.append(f"- annulation par écart (300 zéros, 2999 premiers écarts) : |Σ Δb_j| / Σ |Δb_j| médiane {np.median(canc):.3f}, "
           f"quantiles 10/90 % {np.quantile(canc, .1):.3f} / {np.quantile(canc, .9):.3f} — compensations fortes et variables")
signs = np.mean(D300 > 0, axis=0)
LOG.append(f"- signes individuels par écart : fraction positive médiane {np.median(signs):.3f} (min {signs.min():.3f}, "
           f"max {signs.max():.3f})")
check("la somme collective compense fortement écart par écart (annulation médiane < 0,3)", np.median(canc) < .3)

for name, rr in (("e221_defauts.csv", rows), ("e221_compensation_libre.csv", comp), ("e221_horizons.csv", hz)):
    with open(os.path.join(OUT, name), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rr[0].keys())); w.writeheader(); w.writerows(rr)
np.savetxt(os.path.join(OUT, "e221_annulation_par_ecart.csv"), np.c_[P[:2999], canc, signs], delimiter=",",
           header="p_n,annulation,fraction_positive", comments="")

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
for i, d in enumerate(DS):
    ax[0].plot(P, b(P, .5 + d, Ts) + b(P, .5 - d, Ts) - 2 * b(P, .5, Ts), color=PAL[i], lw=1, label=f"(P) hyp d={d}")
if trunc_rms:
    ax[0].axhspan(-trunc_rms, trunc_rms, color="#ccc", alpha=.6, label="± RMS troncature C_5000 (E220)")
ax[0].set_xscale("log"); ax[0].set_xlabel("x = p (échelle log)"); ax[0].set_ylabel("défaut paire − double ON (canal J)")
ax[0].set_title("Défaut d'un quartet hypothétique à T_10 contre un double ON (pair en d)")
ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
for i, d in enumerate(DS):
    cc = [c for c in comp if c["d"] == d]
    ax[1].bar(np.arange(2) + i * 0.2, [c["residu_relatif_hors_fenetre"] for c in cc], 0.18, color=PAL[i], label=f"d={d}")
ax[1].set_xticks(np.arange(2) + 0.3); ax[1].set_xticklabels(["insertion", "remplacement"])
ax[1].axhline(1, color="#333", lw=1)
ax[1].set_ylabel("résidu relatif HORS fenêtre"); ax[1].set_yscale("log")
ax[1].set_title("Compensation libre ajustée sur [10^3, 2·10^4], lue sur ]2·10^4, 10^5]")
ax[1].legend(fontsize=8); ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e221_fig_defauts_compensation.{ext}"), dpi=120)
plt.close(fig)

metrics = dict(duree_s=round(time.time() - T0, 1), pass_=sum(": PASS" in l for l in LOG), fail=sum(": FAIL" in l for l in LOG),
               annulation_mediane=float(np.median(canc)), horizons=hz, compensation=comp)
json.dump(metrics, open(os.path.join(OUT, "e221_metrics.json"), "w"), indent=1)
open(os.path.join(OUT, "e221_output.md"), "w").write("# E221 — sortie\n\n" + "\n".join(LOG) + "\n")
print("\n".join(LOG)); print(metrics["pass_"], metrics["fail"], metrics["duree_s"])
