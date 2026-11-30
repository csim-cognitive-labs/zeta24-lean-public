#!/usr/bin/env python3
"""E268 — première arrivée OFF : paires hypothétiques 1/2 ± d + iT contre le zéro ON 1/2 + iT, 1000 premiers écarts.
Voir common_e268.py (conventions) et README_E268_E288.md. AVERTISSEMENT : les paires sont des PERTURBATIONS
HYPOTHÉTIQUES, jamais des zéros de zêta."""
import os, math, time
import numpy as np, mpmath as mp
from scipy.optimize import brentq
import matplotlib.pyplot as plt
import common_e268 as c

OUT = os.path.join(c.HERE, "E268_premiere_arrivee_OFF")
L = c.Log(os.path.join(OUT, "e268_output.md"))
L("# E268 — première arrivée OFF (canaux J et ψ lissé)\n\n" + c.AVERTISSEMENT + "\n")
DS = [0.01, 0.05, 0.10, 0.20, 0.25, 0.40]
JS = [1, 2, 3, 10, 100, 300]
MET = {"avertissement": c.AVERTISSEMENT}
MX = np.load(os.path.join(c.HERE, "_CJ5000.npy")) if os.path.exists(os.path.join(c.HERE, "_CJ5000.npy")) else c.CJ_matrix(300)
S300 = MX[:300].sum(0)
RES300 = S300 - c.TARGET_J          # résidu de troncature (300 zéros)

# ---------------------------------------------------------------- 1. identité hyperbolique (quadrature mpmath)
L("## 1. Identité hyperbolique e^{ρ−t} + e^{ρ+t} − 2e^{ρ0 t} = 2(cosh(dt) − 1)e^{ρ0 t} (canal J, densités)")
mp.mp.dps = 30
worst = 0.0; worst_psi_naked = 0.0; worst_psi_corr = 0.0
rows = []
for d in (0.05, 0.25):
    for j in (1, 10):
        T = c.TS[j - 1]; r0 = mp.mpc(0.5, T); rm = r0 - d; rp = r0 + d
        for n in (0, 5, 50, 500, 999):
            a, b = mp.mpf(c.A[n]), mp.mpf(c.B[n])
            dC_quad = -2 * mp.re(mp.quad(lambda t: 2 * (mp.cosh(d * t) - 1) * mp.exp(r0 * t) / t, [a, b]))
            dC_ei = float(c.CJ(0.5 - d, T)[n] + c.CJ(0.5 + d, T)[n] - 2 * c.CJ(0.5, T)[n])
            err = abs(float(dC_quad) - dC_ei); worst = max(worst, err)
            # canal ψ lissé : coefficient −1/(ρ+1) différent pour ρ− et ρ+
            dpsi_true = float(c.CPSI(0.5 - d, T)[n] + c.CPSI(0.5 + d, T)[n] - 2 * c.CPSI(0.5, T)[n])
            dpsi_naked = -2 * mp.re(mp.quad(lambda t: 2 * (mp.cosh(d * t) - 1) * mp.exp(r0 * t) / (r0 + 1), [a, b]))
            dpsi_corr = -2 * mp.re(mp.quad(lambda t: mp.exp(rm * t) / (rm + 1) + mp.exp(rp * t) / (rp + 1) - 2 * mp.exp(r0 * t) / (r0 + 1), [a, b]))
            worst_psi_naked = max(worst_psi_naked, abs(float(dpsi_naked) - dpsi_true) / max(abs(dpsi_true), 1e-300))
            worst_psi_corr = max(worst_psi_corr, abs(float(dpsi_corr) - dpsi_true))
            rows.append((d, j, n, dC_ei, float(dC_quad), err, dpsi_true, float(dpsi_naked)))
MET["hyperbolic_identity_max_abs_err_J"] = worst
MET["psi_naked_hyperbolic_max_rel_err"] = worst_psi_naked
MET["psi_corrected_coeffs_max_abs_err"] = worst_psi_corr
ok1 = L.check("HYPERBOLIC_FACTOR_IDENTITY (canal J, Ei contre quadrature mpmath, 20 cellules)", worst < 1e-10, f"écart max {worst:.2e}")
L.check("canal ψ lissé : identité hyperbolique NUE (coefficient −1/(ρ0+1) commun) est FAUSSE", worst_psi_naked > 1e-3,
        f"erreur relative max {worst_psi_naked:.2e} ; avec les coefficients propres −1/(ρ±+1) : écart {worst_psi_corr:.1e}")
L("\nLecture : l'identité hyperbolique vaut pour les DENSITÉS (intégrandes e^{ρt}), donc exactement pour le canal J ; dans le canal "
  "lissé ψ le coefficient −1/(ρ+1) diffère entre ρ− et ρ+ ; la différence paire − 2·ON y est encore d'ordre d² mais n'est pas 2(cosh−1)·ON.\n")
with open(os.path.join(OUT, "t1_identite_hyperbolique.csv"), "w") as f:
    f.write("d,j,n,dC_Ei,dC_quad,err,dpsi_true,dpsi_naked\n")
    for r in rows: f.write(",".join(f"{v}" for v in r) + "\n")

# ---------------------------------------------------------------- 2. grille (d, T) : contributions, ΔC, croissance, défauts
L("## 2. Grille d × T, 1000 écarts : ΔC_n, croissance, rapport, défauts de remplacement / insertion")
L("Pente attendue : enveloppe |ΔC_n| ≲ 2(p^d + p^{−d} − 2) p^{−1/2} g_n/log p_n ; à grand p ~ p^{d−1/2} g/log p ; "
  "on ajuste log(médiane par bande de |ΔC_n| log p_n / g_n) contre log p_n sur p > 500 et on compare à d − 1/2.")
L("\n| d | j | T | pente mesurée (p>500, T·g/p<0,5) | d−1/2 | pente enveloppe exacte | med |ΔC|/|C0| (p<100) | med |ΔC|/|C0| (p>1000) | ‖défaut remplacement double→paire‖/‖résidu 300‖ | ‖défaut simple→paire‖/‖résidu 300‖ | ‖défaut insertion‖/‖résidu 300‖ | λ(ρ−) | λ(ρ+) |")
L("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
grid = {}
bins = np.logspace(np.log10(2), np.log10(c.Q[-1]), 13)
def slope_fit(y, mask):
    xb = np.log(c.P); med_x, med_y = [], []
    for lo, hi in zip(bins[:-1], bins[1:]):
        m = mask & (c.P >= lo) & (c.P < hi) & (y > 0)
        if m.sum() >= 3:
            med_x.append(np.median(xb[m])); med_y.append(np.log(np.median(y[m])))
    if len(med_x) < 2: return float("nan")
    return float(np.polyfit(med_x, med_y, 1)[0])
rr = np.linalg.norm(RES300)
for d in DS:
    for j in JS:
        T = c.TS[j - 1]
        C0 = MX[j - 1]; Cm = c.CJ(0.5 - d, T); Cp = c.CJ(0.5 + d, T)
        dC = Cm + Cp - 2 * C0
        env = 2 * (c.P ** d + c.P ** -d - 2) * c.P ** -0.5 * c.G / np.log(c.P)
        resolved = (c.P > 500) & (T * c.G / c.P < 0.5)      # régime résolu : phase T·g/p < 0,5 sur l'écart (filtre sinc ≈ 1)
        s_meas = slope_fit(np.abs(dC) * np.log(c.P) / c.G, resolved)
        s_env = slope_fit(env * np.log(c.P) / c.G, resolved)
        n_res = int(resolved.sum())
        ratio = np.abs(dC) / np.maximum(np.abs(C0), 1e-300)
        r_lo = float(np.median(ratio[c.P < 100])); r_hi = float(np.median(ratio[c.P > 1000]))
        def_double = np.linalg.norm(dC) / rr
        def_simple = np.linalg.norm(Cm + Cp - C0) / rr
        def_insert = np.linalg.norm(Cm + Cp) / rr
        lm, lp = c.lam(0.5 - d, T), c.lam(0.5 + d, T)
        # phases aux bornes (zéro ON) et contacts dans la fenêtre
        km, Ckm = c.contacts(0.5 - d, T); kp, Ckp = c.contacts(0.5 + d, T); k0, Ck0 = c.contacts(0.5, T)
        grid[f"d={d}|j={j}"] = dict(T=T, n_resolved_gaps=n_res, slope_measured=s_meas, slope_expected=d - 0.5, slope_envelope=s_env,
                                   ratio_med_p_lt_100=r_lo, ratio_med_p_gt_1000=r_hi, max_abs_dC=float(np.abs(dC).max()),
                                   defect_double_to_pair=def_double, defect_simple_to_pair=def_simple, defect_insertion=def_insert,
                                   lambda_minus=lm, lambda_plus=lp, n_contacts_ON=len(k0), n_contacts_minus=len(km),
                                   n_contacts_plus=len(kp), dC_nonzero_fraction=float(np.mean(np.abs(dC) > 1e-14)))
        L(f"| {d} | {j} | {T:.3f} | {s_meas:.3f} ({n_res} écarts) | {d-0.5:.2f} | {s_env:.3f} | {r_lo:.2e} | {r_hi:.2e} | {def_double:.3f} | {def_simple:.3f} | {def_insert:.3f} | {lm:.5f} | {lp:.5f} |")
        if d in (0.05, 0.25) and j in (1, 10):
            np.savetxt(os.path.join(OUT, f"contrib_d{d}_T{j}.csv"), np.c_[c.P, c.Q, C0, Cm, Cp, Cm + Cp, dC, env,
                       np.mod(T * c.A - math.atan(2 * T), 2 * math.pi), np.mod(T * c.B - math.atan(2 * T), 2 * math.pi)],
                       delimiter=",", header="p,q,C_ON,C_minus,C_plus,C_pair,dC,envelope,phase_a_ON,phase_b_ON", comments="")
MET["grid"] = grid
allnz = all(v["dC_nonzero_fraction"] > 0.99 for v in grid.values())
L.check("OFF_LOCAL_MODIFICATION_NONZERO (ΔC_n ≠ 0 sur > 99 % des écarts pour tout d ≠ 0)", allnz,
        f"fraction minimale d'écarts modifiés {min(v['dC_nonzero_fraction'] for v in grid.values()):.4f}")
sl = [(v["slope_measured"], v["slope_envelope"], v["slope_expected"]) for v in grid.values() if not math.isnan(v["slope_measured"])]
dev = np.array([abs(a - b) for a, b, _ in sl]); dev_as = np.array([abs(a - e) for a, _, e in sl])
L.check("pente log-log de |ΔC_n| log p/g en régime résolu = pente de l'enveloppe exacte 2(p^d+p^{−d}−2)p^{−1/2} (à 0,1 près, médiane)",
        np.median(dev) < 0.1, f"|pente − pente enveloppe| médian {np.median(dev):.3f}, max {dev.max():.3f} ; écart à la valeur asymptotique d − 1/2 : médian {np.median(dev_as):.3f} "
        f"(plateau p^{{d−1/2}} non atteint sous p = 8000 pour d ≤ 0,2 : (p^d+p^{{−d}}−2) ≈ (d log p)² y croît encore) ; régime non résolu (T·g/p ≥ 0,5, filtre sinc, cf. E243) exclu : il ne reste que 200 écarts à T_300")
MET["slope_dev_to_envelope_median"] = float(np.median(dev)); MET["slope_dev_to_envelope_max"] = float(dev.max()); MET["slope_dev_to_asymptotic_median"] = float(np.median(dev_as))
dd = [v["defect_double_to_pair"] for v in grid.values()]
L.check("OFF_REPLACEMENT_BREAKS_RECONSTRUCTION (défaut de remplacement non nul si les 299 autres contributions sont INCHANGÉES)",
        min(dd) > 0, f"‖défaut double→paire‖/‖résidu de troncature 300‖ : min {min(dd):.2e} (d=0,01), max {max(dd):.2f} (d=0,40)")
L("\nFormule exacte de l'auteur, citée telle quelle : « la contribution d'un point ρ = β + iT à une portion [a,b] d'un écart est C(a,b) = −2 ∫_a^b t^{β−1} cos(T log t)/log t dt » "
  "(= −2 Re[Ei(ρ log b) − Ei(ρ log a)], égalité vérifiée en E270 §0 sur 22 cellules, écart ≤ 1e−13).")
L("\nOFF_MATHEMATICAL_CONTRADICTION : AUCUNE. Le défaut ci-dessus est un défaut de REMPLACEMENT ou d'INSERTION hypothétique "
  "(Lean : `replacement_not_reconstruct`, `insertTwo_not_reconstruct`) ; une famille authentique de zéros de zêta reconstruit par "
  "théorème quelles que soient ses positions (`authentic_family_reconstructs_any_radial`). Trois niveaux à distinguer : "
  "(a) modification locale non nulle — vraie dès d ≠ 0 ; (b) violation de la reconstruction — seulement sous l'hypothèse "
  "« autres contributions inchangées » ; (c) contradiction mathématique — jamais obtenue.")

# ---------------------------------------------------------------- 2bis. contributions PARTIELLES C(p_n, x) et densité D(x) (correction de l'auteur)
L("\n## 2bis. Contributions partielles C(p_n, x) = −2∫_{p_n}^x t^{β−1}cos(T log t)/log t dt et densité D(x) = −2x^{β−1}cos(T log x)/log x")
L("Six écarts (2–3, 7–11, 23–29, 113–127, p≈1000, p≈7000), 9 positions par écart, pour ρ−, ρ+, paire, ON ; zéros de la densité x_k = exp((π/2+kπ)/T) "
  "communs à ρ−, ρ+, ρ0 (même T) ; le facteur (cosh(d log x) − 1) module l'amplitude seule.")
GAP6 = [0, 3, 8, int(np.searchsorted(c.P, 113)), int(np.searchsorted(c.P, 1000)), int(np.searchsorted(c.P, 7000))]
def partial(beta, T, a, xs):
    r = complex(beta, T); return -2 * np.real(c.ei(r * np.log(xs)) - c.ei(np.array([r * a])))
def density(beta, T, xs):
    return -2 * xs ** (beta - 1) * np.cos(T * np.log(xs)) / np.log(xs)
part_rows = ["d,j,T,n,p,q,x,C_ON_partial,C_minus_partial,C_plus_partial,C_pair_partial,D_ON,D_minus,D_plus,D_pair,cosh_factor_minus_1"]
xk_same = []; mod_err = []
for d in DS:
    for j in JS:
        T = c.TS[j - 1]
        for n in GAP6:
            xs = np.linspace(c.P[n], c.Q[n], 9)
            c0, cm, cp = partial(0.5, T, c.A[n], xs), partial(0.5 - d, T, c.A[n], xs), partial(0.5 + d, T, c.A[n], xs)
            D0, Dm, Dp = density(0.5, T, xs), density(0.5 - d, T, xs), density(0.5 + d, T, xs)
            fac = np.cosh(d * np.log(xs)) - 1
            mod_err.append(np.max(np.abs((Dm + Dp) - 2 * (1 + fac) * D0)))          # D− + D+ = 2cosh(d log x)·D0 exactement
            for i in range(9):
                part_rows.append(",".join(f"{v}" for v in (d, j, T, n, c.P[n], c.Q[n], xs[i], c0[i], cm[i], cp[i], cm[i] + cp[i], D0[i], Dm[i], Dp[i], Dm[i] + Dp[i], fac[i])))
            # zéros de la densité dans l'écart, pour les trois points
            kk = np.arange(math.ceil((T * c.A[n] - math.pi / 2) / math.pi), math.floor((T * c.B[n] - math.pi / 2) / math.pi) + 1)
            for k_ in kk:
                xp = math.exp((math.pi / 2 + k_ * math.pi) / T); lo_, hi_ = xp * math.exp(-0.4 / T), xp * math.exp(0.4 / T)
                roots = [brentq(lambda x: density(bt, T, np.array([x]))[0], lo_, hi_, xtol=1e-13) for bt in (0.5 - d, 0.5, 0.5 + d)]
                xk_same.append(max(abs(math.log(r_ / xp)) for r_ in roots))
with open(os.path.join(OUT, "t2bis_contributions_partielles.csv"), "w") as f: f.write("\n".join(part_rows) + "\n")
L.check("zéros de la densité x_k identiques pour ρ−, ρ+, ρ0 (même T), toutes (d, T), 6 écarts", max(xk_same) < 1e-11, f"{len(xk_same)} racines, écart log max {max(xk_same):.1e}")
L.check("D− + D+ = 2cosh(d log x)·D0 exactement (modulation d'amplitude seule)", max(mod_err) < 1e-10, f"écart max {max(mod_err):.1e}")
MET["density_zeros_common_max_dev"] = float(max(xk_same)); MET["density_cosh_modulation_max_err"] = float(max(mod_err))
# figure : contributions partielles et densités, d = 0,25, T_1, écarts 7–11 et 113–127 ; d=0,25, T_10 pour p≈1000
fig, axes = plt.subplots(2, 3, figsize=(13, 6.5))
for col, (j, n, d) in enumerate(((1, 3, 0.25), (1, int(np.searchsorted(c.P, 113)), 0.25), (10, int(np.searchsorted(c.P, 1000)), 0.25))):
    T = c.TS[j - 1]; xs = np.linspace(c.P[n], c.Q[n], 400)
    ax = axes[0, col]
    ax.plot(xs, 2 * density(0.5, T, xs), color=c.BLEU, lw=1.3, label="2·D_ON")
    ax.plot(xs, density(0.5 - d, T, xs), color=c.VERT, lw=1, ls="--", label="D(ρ−)")
    ax.plot(xs, density(0.5 + d, T, xs), color=c.JAUNE, lw=1, ls="--", label="D(ρ+)")
    ax.plot(xs, density(0.5 - d, T, xs) + density(0.5 + d, T, xs), color=c.ORANGE, lw=1.3, label="D(ρ−)+D(ρ+) = 2cosh(d log x)·D_ON")
    kk = np.arange(math.ceil((T * c.A[n] - math.pi / 2) / math.pi), math.floor((T * c.B[n] - math.pi / 2) / math.pi) + 1)
    for k_ in kk: ax.axvline(math.exp((math.pi / 2 + k_ * math.pi) / T), color=c.GRIS, lw=0.8, ls=":")
    ax.set_title(f"densité D(x) — T_{j}, d = {d}, écart [{int(c.P[n])}, {int(c.Q[n])}]", fontsize=9); ax.set_ylabel("D(x)")
    if col == 0: ax.legend(fontsize=7)
    ax = axes[1, col]
    ax.plot(xs, 2 * partial(0.5, T, c.A[n], xs), color=c.BLEU, lw=1.3, label="2·C_ON(p_n, x)")
    ax.plot(xs, partial(0.5 - d, T, c.A[n], xs) + partial(0.5 + d, T, c.A[n], xs), color=c.ORANGE, lw=1.3, label="paire C(ρ−)+C(ρ+)")
    ax.plot(xs, partial(0.5 - d, T, c.A[n], xs), color=c.VERT, lw=1, ls="--", label="C(ρ−)"); ax.plot(xs, partial(0.5 + d, T, c.A[n], xs), color=c.JAUNE, lw=1, ls="--", label="C(ρ+)")
    ax.set_title("contribution partielle C(p_n, x) (pointillés gris en haut : x_k communs)", fontsize=9); ax.set_xlabel("x"); ax.set_ylabel("C(p_n, x)")
    if col == 0: ax.legend(fontsize=7)
fig.suptitle("E268 (2bis) — densité D(x) = −2x^{β−1}cos(T log x)/log x et contribution partielle : zéros de densité communs, amplitude modulée par cosh(d log x)", fontsize=9)
c.savefig(fig, "E268_fig_densite_partielle")

# ---------------------------------------------------------------- 3. figures E (ON contre OFF), mêmes intervalles / échelles
for j in (1, 10):
    T = c.TS[j - 1]
    fig, axes = plt.subplots(2, 2, figsize=(11, 7))
    for col, d in enumerate((0.05, 0.25)):
        C0 = MX[j - 1]; Cm = c.CJ(0.5 - d, T); Cp = c.CJ(0.5 + d, T)
        for row, (lo, hi) in enumerate(((2, 60), (1000, 1300))):
            ax = axes[row, col]; m = (c.P >= lo) & (c.P < hi)
            ax.step(c.P[m], 2 * C0[m], where="post", color=c.BLEU, lw=1.3, label="2·ON (double 1/2+iT)")
            ax.step(c.P[m], (Cm + Cp)[m], where="post", color=c.ORANGE, lw=1.1, label=f"paire hypothétique d={d}")
            ax.step(c.P[m], (Cm + Cp - 2 * C0)[m], where="post", color=c.VERT, lw=1.0, label="ΔC_n = paire − 2·ON")
            ax.set_title(f"T_{j} = {T:.3f}, d = {d}, écarts p ∈ [{lo}, {hi})"); ax.set_xlim(lo, hi)
            if row == 1: ax.set_xlabel("p_n (premier gauche de l'écart)")
            if col == 0: ax.set_ylabel("contribution locale canal J")
            if row == 0 and col == 0: ax.legend(loc="upper right")
    fig.suptitle(f"E268 — zéro ON contre paire OFF hypothétique (canal J), mêmes écarts, mêmes échelles, hauteur T_{j}\n{c.AVERTISSEMENT[:95]}…", fontsize=9)
    c.savefig(fig, f"E268_fig_ON_vs_OFF_T{j}")
# croissance
fig, ax = plt.subplots(1, 2, figsize=(11, 4))
for i, d in enumerate((0.05, 0.10, 0.25, 0.40)):
    T = c.TS[0]; dC = c.CJ(0.5 - d, T) + c.CJ(0.5 + d, T) - 2 * MX[0]
    y = np.abs(dC) * np.log(c.P) / c.G
    ax[0].loglog(c.P, y, ".", ms=2, color=c.PAL[i], alpha=0.5, label=f"d={d} (T_1)")
    ax[0].loglog(c.P, 2 * (c.P ** d + c.P ** -d - 2) * c.P ** -0.5, "-", color=c.PAL[i], lw=1)
ax[0].set_xlabel("p_n"); ax[0].set_ylabel("|ΔC_n| log p_n / g_n"); ax[0].legend(fontsize=8)
ax[0].set_title("croissance de |ΔC_n| à T_1 ; traits : enveloppe 2(p^d+p^{−d}−2)p^{−1/2}", fontsize=9)
for i, j in enumerate((1, 3, 10, 100, 300)):
    T = c.TS[j - 1]; d = 0.25; dC = c.CJ(0.5 - d, T) + c.CJ(0.5 + d, T) - 2 * MX[j - 1]
    ax[1].semilogx(c.P, np.abs(dC) / np.maximum(np.abs(MX[j - 1]), 1e-300), ".", ms=2, alpha=0.4, color=c.PAL[i], label=f"T_{j}")
ax[1].set_yscale("log"); ax[1].set_ylim(1e-3, 1e3); ax[1].set_xlabel("p_n"); ax[1].set_ylabel("|ΔC_n| / |C_ON,n|, d = 0,25"); ax[1].legend(fontsize=8, ncol=2)
ax[1].set_title("rapport modification / contribution ON (indépendant de T en enveloppe)")
c.savefig(fig, "E268_fig_croissance")
MET["temps_s"] = time.time() - L.t0
c.dumpjson(os.path.join(OUT, "e268_metrics.json"), MET)
L.close()
