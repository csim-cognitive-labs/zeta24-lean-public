#!/usr/bin/env python3
"""Exécution commune E330 (N = 3) / E331 (N = 10) : construction de la résultante, égalité Ei = intégration,
complément, écarts premiers, canal pi, test de liaison résultante -> premiers. Voir resultant_common.py."""
import math, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from resultant_common import (zeros, sieve, counts, Fbg, b_ei, S_ei, b_ei_mp, mobius_channel, Q, Qprime,
                              inst_frequency, S_resultant, S_resultant_mp)

X0, XMAX = 2.0, 1000.0
INK, MUTED, GRID = "#1f2328", "#6e7781", "#d0d7de"
CAT = ["#1764b0", "#dc791b", "#8256c9"]          # palette d'E328/E329 (trois zéros)
P_ALL = sieve(200000)


def background_null(nsamp, X, rng, ndraw):
    """Points tirés avec la densité du fond 1/log x sur [2, X] (jamais l'uniforme ; règle E302)."""
    g = np.exp(np.linspace(math.log(2), math.log(X), 200001))
    dens = g / np.log(g)                             # densité en u = log x : x / log x
    c = np.r_[0, np.cumsum(0.5 * (dens[1:] + dens[:-1]) * np.diff(np.log(g)))]; c /= c[-1]
    return np.exp(np.interp(rng.random((ndraw, nsamp)), c, np.log(g)))


def run(N, log, x0=X0, X=XMAX):
    t0 = time.time()
    T = zeros(N)
    R = {"N": N, "x0": x0, "X": X, "heights": T.tolist()}
    # ---------------------------------------------------------------- valeurs initiales
    u0 = math.log(x0)
    b0_mp = b_ei_mp(T, x0)
    q0 = np.exp(1j * T * u0)
    init = []
    for j, t in enumerate(T):
        rho = complex(0.5, t)
        init.append(dict(j=j + 1, T=t, mode_amplitude=1.0, mode_phase_at_u0=float(np.angle(q0[j])),
                         freq_u=t, freq_x_at_x0=t / (2 * math.pi * x0),
                         psi_coefficient_abs=1 / abs(rho), psi_coefficient_arg=-math.atan2(t, 0.5),
                         b_at_x0=b0_mp[j], b_prime_at_x0=-2 * math.cos(t * u0) / (math.sqrt(x0) * u0)))
    S0 = float(sum(b0_mp))
    R["initial"] = dict(per_zero=init, S_at_x0_from_Ei=S0, Q_at_u0=[float(np.real(q0.sum())), float(np.imag(q0.sum()))],
                        A_at_u0=float(abs(q0.sum())))
    log(f"[N={N}] hauteurs {np.round(T, 10).tolist()}")
    log(f"[N={N}] S_N(x0={x0}) depuis Ei (mpmath) = {S0:.15f}")
    # ---------------------------------------------------------------- résultante sur grille fine en u
    u = np.linspace(u0, math.log(X), int((math.log(X) - u0) * T.max() / math.pi * 80) + 1)
    q = Q(T, u); A = np.abs(q); Phi = np.unwrap(np.angle(q))
    R["amplitude_phase_identity_max_err"] = float(np.max(np.abs(q.real - A * np.cos(Phi))))
    w, _ = inst_frequency(T, u)
    good = A > 1e-3
    out_band = good & ((w < T.min() - 1e-9) | (w > T.max() + 1e-9))
    imin = int(np.argmin(A))
    R["resultant"] = dict(mean_A2=float(np.mean(A ** 2)), parseval_target=N, max_A=float(A.max()), min_A=float(A.min()),
                          x_at_min_A=float(math.exp(u[imin])), frac_A_below_0p1=float(np.mean(A < 0.1)),
                          omega_min=float(np.nanmin(w[good])), omega_max=float(np.nanmax(w[good])))
    R["resultant"]["frac_omega_outside_Tmin_Tmax"] = float(np.mean(out_band[good]))
    R["resultant"]["omega_mean_weighted_A2"] = float(np.sum(w[good] * A[good] ** 2) / np.sum(A[good] ** 2))
    R["resultant"]["mean_T"] = float(T.mean())
    log(f"[N={N}] Re Q = A cos Phi : erreur max {R['amplitude_phase_identity_max_err']:.2e} ; <A^2> = {np.mean(A**2):.4f} "
        f"(Parseval {N}) ; A min {A.min():.2e} en x = {math.exp(u[imin]):.3f}")
    log(f"[N={N}] fréquence instantanée (A > 1e-3) dans [{np.nanmin(w[good]):.3f}, {np.nanmax(w[good]):.3f}] ; "
        f"hors de [T_min, T_max] sur {100*np.mean(out_band[good]):.2f} % ; moyenne pondérée A^2 {R['resultant']['omega_mean_weighted_A2']:.4f} "
        f"(moyenne des T_j {T.mean():.4f})")
    # ---------------------------------------------------------------- dérivée : différences centrées de la méthode 1
    xs = np.exp(np.linspace(math.log(2.5), math.log(X * 0.99), 400)); hstep = 1e-5 * xs
    dnum = (S_ei(T, xs + hstep) - S_ei(T, xs - hstep)) / (2 * hstep)
    dres = -2 / (np.sqrt(xs) * np.log(xs)) * np.real(Q(T, np.log(xs)))
    R["derivative_check_max_abs_err"] = float(np.max(np.abs(dnum - dres)))
    # canal psi : d/dx(-2 Re x^rho/rho) = log x * b'(x)
    rho = 0.5 + 1j * T
    cpsi = lambda y: np.sum(-2 * np.real(np.exp(np.outer(np.log(y), rho)) / rho[None, :]), 1)
    dpsi = (cpsi(xs + hstep) - cpsi(xs - hstep)) / (2 * hstep)
    R["psi_channel_check_max_abs_err"] = float(np.max(np.abs(dpsi - np.log(xs) * dres)))
    log(f"[N={N}] dS/dx = -2 Re Q/(sqrt x log x) : écart max {R['derivative_check_max_abs_err']:.2e} ; "
        f"canal psi d/dx(-2Re x^rho/rho) = log x * dS/dx : écart max {R['psi_channel_check_max_abs_err']:.2e}")
    # ---------------------------------------------------------------- méthode 1 contre méthode 2
    xe = np.exp(np.linspace(u0, math.log(X), 3000))
    m1 = S_ei(T, xe)
    h0 = min(0.25, math.pi / (6 * T.max()))
    variants = {"GL8_h": (8, h0), "GL8_h/2": (8, h0 / 2), "GL4_h": (4, h0), "GL16_h/4": (16, h0 / 4), "GL4_4h": (4, 4 * h0)}
    R["method_comparison"] = {}
    for k, (o, hh) in variants.items():
        m2 = S_resultant(T, xe, x0, S0, order=o, panel=hh)
        R["method_comparison"][k] = dict(order=o, panel_u=hh, max_abs_err=float(np.max(np.abs(m2 - m1))),
                                         rms_err=float(np.sqrt(np.mean((m2 - m1) ** 2))))
        log(f"[N={N}] Ei contre intégration {k:9s} : max |écart| {np.max(np.abs(m2 - m1)):.2e}")
    chk = [3.0, 5.5, 10.25, 31.0, 97.5, 150.0, 300.0, 500.0, 777.0, 1000.0]
    R["mp_checkpoints"] = []
    for xc in chk:
        e1 = sum(b_ei_mp(T, xc)); e2 = S_resultant_mp(T, xc, x0, S0)
        R["mp_checkpoints"].append(dict(x=xc, ei_mp=e1, integral_mp=e2, diff=e1 - e2,
                                        ei_scipy_minus_mp=float(S_ei(T, [xc])[0] - e1)))
    mx = max(abs(c["diff"]) for c in R["mp_checkpoints"])
    log(f"[N={N}] mpmath 30 chiffres, 10 points de contrôle : max |Ei - intégrale| = {mx:.2e} ; "
        f"scipy - mpmath max {max(abs(c['ei_scipy_minus_mp']) for c in R['mp_checkpoints']):.2e}")
    # ---------------------------------------------------------------- complément J
    P = P_ALL[P_ALL <= 2 * X]
    xg = np.linspace(x0, X, 40000)
    _, J0g = counts(P, xg); Fg = Fbg(xg); Sg = S_ei(T, xg); Eg = J0g - Fg - Sg
    PX = P[P <= X]
    mids = 0.5 * (PX[:-1] + PX[1:])
    pim, J0m = counts(P, mids); Fm = Fbg(mids); Sm = S_ei(T, mids); Em = J0m - Fm - Sm
    R["complement_J"] = dict(rms_grid=float(np.sqrt(np.mean(Eg ** 2))), max_abs_grid=float(np.max(np.abs(Eg))),
                             rms_correction_grid=float(np.sqrt(np.mean((J0g - Fg) ** 2))),
                             rms_midpoints=float(np.sqrt(np.mean(Em ** 2))), max_abs_midpoints=float(np.max(np.abs(Em))))
    dS, dC = np.diff(Sm), np.diff(J0m - Fm)
    R["per_gap_J"] = dict(ngaps=int(len(dS)), corr_dS_dCorrection=float(np.corrcoef(dS, dC)[0, 1]),
                          sign_agreement=float(np.mean(np.sign(dS) == np.sign(dC))),
                          explained_share=float(1 - np.sum((dC - dS) ** 2) / np.sum((dC - dC.mean()) ** 2)))
    log(f"[N={N}] complément J sur [{x0},{X}] : RMS {R['complement_J']['rms_grid']:.4f} (correction J0-F RMS "
        f"{R['complement_J']['rms_correction_grid']:.4f}), max {R['complement_J']['max_abs_grid']:.4f} ; par écart "
        f"(milieux, {len(dS)} écarts) corr {R['per_gap_J']['corr_dS_dCorrection']:.3f}, signes {R['per_gap_J']['sign_agreement']:.3f}")
    # ---------------------------------------------------------------- canal pi (Möbius, E205)
    Bm, am = mobius_channel(T, mids); Epi = pim - Bm - am
    Bg, ag = mobius_channel(T, xg[::8]); pig, _ = counts(P, xg[::8]); Epig = pig - Bg - ag
    dA, dCpi = np.diff(am), np.diff(pim - Bm)
    R["pi_channel"] = dict(rms_grid=float(np.sqrt(np.mean(Epig ** 2))), max_abs_grid=float(np.max(np.abs(Epig))),
                           rms_correction_grid=float(np.sqrt(np.mean((pig - Bg) ** 2))),
                           corr_per_gap=float(np.corrcoef(dA, dCpi)[0, 1]),
                           sign_agreement=float(np.mean(np.sign(dA) == np.sign(dCpi))))
    log(f"[N={N}] canal pi : RMS complément {R['pi_channel']['rms_grid']:.4f} (correction {R['pi_channel']['rms_correction_grid']:.4f}) ; "
        f"corr par écart {R['pi_channel']['corr_per_gap']:.3f}")
    # ---------------------------------------------------------------- liaison résultante -> premiers (test, pas hypothèse)
    rng = np.random.default_rng(330 + N)
    nul = background_null(len(PX), X, rng, 4000)
    stat = lambda pts: np.mean(np.real(Q(T, np.log(pts.ravel()))).reshape(pts.shape), axis=-1)
    s_true = float(np.mean(np.real(Q(T, np.log(PX)))))
    s_null = stat(nul)
    # extrema de S_N = zéros de Re Q_N(log x)
    uu = np.linspace(math.log(2), math.log(X), 400001); rq = np.real(Q(T, uu))
    zc = uu[np.flatnonzero(np.sign(rq[1:]) != np.sign(rq[:-1]))]
    def dist(pts):
        lu = np.log(pts); k = np.clip(np.searchsorted(zc, lu), 1, len(zc) - 1)
        d = np.minimum(np.abs(lu - zc[k - 1]), np.abs(zc[k] - lu)); sp = zc[k] - zc[k - 1]
        return np.mean(d / sp, axis=-1)
    d_true = float(dist(PX)); d_null = dist(nul)
    R["link_test"] = dict(n_primes=int(len(PX)), mean_ReQ_at_primes=s_true, null_mean=float(s_null.mean()),
                          null_sd=float(s_null.std()), z=float((s_true - s_null.mean()) / s_null.std()),
                          p_low=float(np.mean(s_null <= s_true)),
                          per_zero_mean_cos=[float(np.mean(np.cos(t * np.log(PX)))) for t in T],
                          extrema_count=int(len(zc)), mean_rel_dist_to_extremum=d_true,
                          null_rel_dist=float(d_null.mean()), null_rel_dist_sd=float(d_null.std()),
                          z_dist=float((d_true - d_null.mean()) / d_null.std()))
    log(f"[N={N}] liaison : moyenne de Re Q_N(log p) sur {len(PX)} premiers = {s_true:.4f} ; témoin (densité du fond) "
        f"{s_null.mean():.4f} ± {s_null.std():.4f} (z = {R['link_test']['z']:.2f}) ; distance relative aux extrema de S_N "
        f"{d_true:.4f} contre {d_null.mean():.4f} ± {d_null.std():.4f} (z = {R['link_test']['z_dist']:.2f})")
    R["seconds"] = time.time() - t0
    arrays = dict(T=T, u=u, q=q, A=A, Phi=Phi, w=w, xe=xe, m1=m1, xg=xg, J0g=J0g, Fg=Fg, Sg=Sg, Eg=Eg, P=P, PX=PX,
                  mids=mids, J0m=J0m, Fm=Fm, Sm=Sm, Em=Em, pim=pim, Bm=Bm, am=am, Epi=Epi, S0=S0, x0=x0, X=X)
    arrays["m2"] = S_resultant(T, xe, x0, S0)
    return R, arrays


def six_views(d, path, title):
    """Six vues synchronisées (abscisse commune x, échelle logarithmique ; u = log x)."""
    T, u, q, A, Phi, w = d["T"], d["u"], d["q"], d["A"], d["Phi"], d["w"]
    x = np.exp(u); N = len(T)
    fig, ax = plt.subplots(9, 1, figsize=(12, 25), sharex=True,
                           gridspec_kw=dict(height_ratios=[1.6 if N > 3 else 1.1, 1.1, 0.8, 0.8, 1, 0.8, 1.1, 1.1, 0.9]))
    for a in ax:
        a.grid(True, color=GRID, lw=0.6); a.set_xscale("log")
        for s in ("top", "right"): a.spines[s].set_visible(False)
    # 1 oscillations individuelles Re q_j = cos(T_j u)
    if N <= 3:
        for j in range(N):
            ax[0].plot(x, np.cos(T[j] * u), color=CAT[j], lw=1.2, label=f"cos(T{j+1} log x), T{j+1} = {T[j]:.6f}")
        ax[0].legend(loc="upper right", fontsize=8, frameon=False)
    else:
        for j in range(N):
            ax[0].plot(x, np.cos(T[j] * u) + 2.4 * (N - 1 - j), color=INK, lw=0.8)
            ax[0].text(x[0], 2.4 * (N - 1 - j), f"T{j+1}={T[j]:.3f}  ", ha="right", va="center", fontsize=7, color=MUTED)
        ax[0].set_yticks([])
    ax[0].set_title("1. Oscillations individuelles q_j(u) = exp(i T_j u), partie réelle (amplitude unité, fréquence propre T_j)", fontsize=10, loc="left")
    # 2 somme réelle et résultante
    ax[1].plot(x, q.real, color=INK, lw=0.9, label="Re Q_N(u) = Σ cos(T_j u)")
    ax[1].plot(x, A, color=CAT[0], lw=1.2, label="± A_N(u) = |Q_N(u)|"); ax[1].plot(x, -A, color=CAT[0], lw=1.2)
    ax[1].legend(loc="upper right", fontsize=8, frameon=False)
    ax[1].set_title("2. Somme réelle et résultante amplitude-phase : Re Q_N = A_N cos Φ_N", fontsize=10, loc="left")
    # 3 amplitude, 4 phase (deux bandes, aucune double échelle)
    ax[2].plot(x, A, color=CAT[0], lw=1.0); ax[2].axhline(math.sqrt(N), color=MUTED, ls="--", lw=0.8)
    ax[2].text(x[-1], math.sqrt(N), " √N (Parseval)", fontsize=7, color=MUTED, va="bottom", ha="right")
    ax[2].set_title("3a. Amplitude résultante A_N(u)", fontsize=10, loc="left")
    ax[3].plot(x, Phi - T.mean() * u, color=CAT[1], lw=1.0)
    ax[3].set_title(f"3b. Phase continue Φ_N(u) − T̄ u  (T̄ = moyenne des T_j = {T.mean():.4f})", fontsize=10, loc="left")
    # 5 fréquence instantanée
    good = A > 1e-3
    ax[4].plot(x[good], np.clip(w[good], T.min() - 40, T.max() + 40), color=INK, lw=0.8, label="ω_N(u) = Im(Q'/Q)")
    for j, t in enumerate(T):
        ax[4].axhline(t, color=CAT[j % 3] if N <= 3 else MUTED, ls=":", lw=0.8)
    ax[4].set_ylim(T.min() - 40, T.max() + 40)
    ax[4].set_title("4a. Fréquences propres T_j (pointillés, constantes) et fréquence instantanée de la résultante (tronquée à ±40 ; indéfinie où Q = 0)", fontsize=10, loc="left")
    ax[5].plot(x[good], np.clip(w[good], 0, None) / (2 * math.pi * x[good]), color=INK, lw=0.8)
    for j, t in enumerate(T[:3]):
        ax[5].plot(x, t / (2 * math.pi * x), color=CAT[j], ls=":", lw=0.8)
    ax[5].set_yscale("log")
    ax[5].set_title("4b. Fréquence spatiale f_N(x) = ω_N/(2πx) en cycles par unité de x (décroît avec x ; pointillés : T_j/(2πx), j ≤ 3)", fontsize=10, loc="left")
    # 7 S_N par Ei et par intégration
    ax[6].plot(d["xe"], d["m1"], color=INK, lw=1.4, label="méthode 1 : Σ −2 Re Ei(ρ_j log x)")
    ax[6].plot(d["xe"][::25], d["m2"][::25], "o", ms=3, color=CAT[1], label="méthode 2 : S_N(x0) − 2∫ A cos Φ /(√t log t) dt")
    ax[6].legend(loc="upper left", fontsize=8, frameon=False)
    err = np.max(np.abs(d["m2"] - d["m1"]))
    ax[6].set_title(f"5. Correction S_N^J(x) : somme des Ei et intégrale de la résultante (écart max {err:.1e})", fontsize=10, loc="left")
    # 8 F + S contre J0
    ax[7].plot(d["xg"], d["J0g"] - d["Fg"], color=MUTED, lw=0.8, label="J0(x) − F(x) (premiers, demi-saut)")
    ax[7].plot(d["xg"], d["Sg"], color=CAT[0], lw=1.2, label="S_N^J(x)")
    ax[7].legend(loc="upper left", fontsize=8, frameon=False)
    ax[7].set_title("6. F + S_N^J confrontée au comptage J0 (représentée par rapport au fond F)", fontsize=10, loc="left")
    # 9 complément
    ax[8].plot(d["xg"], d["Eg"], color=CAT[2], lw=0.8)
    ax[8].axhline(0, color=MUTED, lw=0.6)
    ax[8].set_title(f"Complément E_N^J = J0 − F − S_N^J (RMS {np.sqrt(np.mean(d['Eg']**2)):.3f}) : ce n'est PAS la résultante", fontsize=10, loc="left")
    ax[8].set_xlabel("x (échelle logarithmique ; u = log x)")
    fig.suptitle(title, fontsize=12, x=0.01, ha="left")
    fig.tight_layout(rect=(0, 0, 1, 0.985))
    for ext in ("png", "svg"):
        fig.savefig(path.with_suffix("." + ext), dpi=130)
    plt.close(fig)
