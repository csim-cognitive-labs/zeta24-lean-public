#!/usr/bin/env python3
"""stable_towers.py — producteur des Tours constantes (mission de reconstruction E345/E346, 2026-10-20).

Pour chacun des cinq premiers zéros certifiés (β = 1/2), trois objets distincts (common.py) :
  H_i(u) = A_i cos(T_i u + φ_i)   mode harmonique intrinsèque, A_i, T_i, φ_i constants ;
  Q_i(u) = exp(i(T_i u + φ_Q))    Tour complexe normalisée, |Q_i| = 1, d arg Q/du = T_i ;
  S_i(x) = −2 Re Ei(ρ_i log x)    contribution exacte au comptage (enveloppe variable, paramètres constants).
Figures 1–6 de la mission + figure 0 : reproduction du graphique « Trois Tours ON — amplitudes fixes, fréquences
différentes et fins d'écarts premiers » en abscisse x et son redressement en u = log x. Contrôles §7 en assertions.
Données sources des figures : figures/*.csv.
"""
import json
import math
import sys

import numpy as np

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from common import (CAT, FIG, GAPS, HERE, J0, MID, N_GAPS, N_ZEROS, P, RHO, RHO_ALL, XMAX, F_background, H_mode, Log, Q_mode,
                    S, S_density_u, contacts, density_zeros, envelope_u, li, log_contact, mandatory_controls, mode_params, tower, write_csv)

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False, "axes.grid": True, "grid.alpha": 0.25})
LOG = Log()
U = np.linspace(math.log(2.0), math.log(XMAX), 40000)
X = np.exp(U)

# ---------------------------------------------------------------------------------------------- contrôles §7
for i, r in enumerate(RHO):
    assert mandatory_controls(r, U, LOG, f"Z{i+1}"), f"contrôle §7 en échec pour Z{i+1}"
# invariance des paramètres intrinsèques le long de u : A, T, β lus localement sur Q et sur l'enveloppe
for i, r in enumerate(RHO):
    Q = Q_mode(r, U)
    ph = np.unwrap(np.angle(Q))
    T_loc = np.diff(ph) / np.diff(U)
    env = envelope_u(r, U)
    beta_loc = np.diff(np.log(env)) / np.diff(U)
    A_loc = np.abs(H_mode(r, U)).max()
    LOG.check(f"intrinsic_invariance_Z{i+1}", "PASS" if np.ptp(T_loc) < 1e-6 and np.ptp(beta_loc) < 1e-6 else "FAIL",
              f"T lu localement : [{T_loc.min():.9f}, {T_loc.max():.9f}] ; β lu sur l'enveloppe du terme exact : [{beta_loc.min():.9f}, {beta_loc.max():.9f}] ; A = {A_loc:.6f} = 2/|ρ| = {2/abs(r):.6f}",
              depends="mode")

# ---------------------------------------------------------------------------------------------- figure 0 (reproduction)
# Reproduction du graphique fourni : trois modes H_i(u) d'amplitude fixe tracés contre x (pas contre u), avec les fins d'écarts.
sel3 = X <= 300
fig, axes = plt.subplots(2, 1, figsize=(11, 7))
for i in range(3):
    axes[0].plot(X[sel3], H_mode(RHO[i], U[sel3]), color=CAT[i], lw=1.2, label=f"Z{i+1} : H_i, T = {RHO[i].imag:.4f}, A = {mode_params(RHO[i])[0]:.4f}")
    axes[1].plot(U[sel3], H_mode(RHO[i], U[sel3]), color=CAT[i], lw=1.2)
for p in P[P <= 300]:
    axes[0].axvline(p, color="#bbbbbb", lw=0.4, zorder=0)
    axes[1].axvline(math.log(p), color="#bbbbbb", lw=0.4, zorder=0)
axes[0].set_xlabel("x (abscisse première ; traits gris = fins d'écarts p_j)")
axes[0].set_title("Figure 0a — reproduction : trois Tours ON, amplitudes fixes, fréquences différentes, tracées contre x.\n"
                  "La période apparente en x vaut x(e^{2π/T} − 1) ≈ 2πx/T : elle croît linéairement avec x. DILATATION DE COORDONNÉE, pas de la Tour.")
axes[0].legend(fontsize=8, loc="upper right")
axes[1].set_xlabel("u = log x (coordonnée intrinsèque)")
axes[1].set_title("Figure 0b — mêmes modes contre u = log x : période 2π/T constante, amplitude constante (fréquence intrinsèque fixe)")
fig.tight_layout(); fig.savefig(FIG / "fig0_reproduction_three_towers_x_vs_u.png", dpi=150); plt.close(fig)
# mesure de la dilatation : périodes apparentes successives en x
dil = {}
for i in range(3):
    T = RHO[i].imag
    zc = np.nonzero(np.diff(np.sign(H_mode(RHO[i], U))) != 0)[0]
    xz = X[zc]
    per_x = np.diff(xz[::2])            # période en x entre zéros de même parité
    per_u = np.diff(np.log(xz[::2]))
    dil[f"Z{i+1}"] = dict(first_period_x=float(per_x[0]), last_period_x=float(per_x[-1]), ratio=float(per_x[-1] / per_x[0]),
                         period_u_min=float(per_u.min()), period_u_max=float(per_u.max()), period_u_theory=2 * math.pi / T,
                         ratio_x_theory=float(xz[::2][-2] / xz[::2][0]))
LOG.check("figure0_dilation_is_coordinate_effect", "PASS" if all(abs(v["period_u_max"] - v["period_u_theory"]) < 1e-3 for v in dil.values()) else "FAIL",
          "période en u constante = 2π/T (" + "; ".join(f"{k}: [{v['period_u_min']:.5f}, {v['period_u_max']:.5f}] vs {v['period_u_theory']:.5f}" for k, v in dil.items())
          + ") ; période en x multipliée par " + ", ".join(f"{v['ratio']:.0f}" for v in dil.values()) + " entre 2 et 727 (= rapport des abscisses, " + ", ".join(f"{v['ratio_x_theory']:.0f}" for v in dil.values()) + ")", depends="graphic")

# ---------------------------------------------------------------------------------------------- figure 1 : modes H_i(u)
rows = ["u,x," + ",".join(f"H{i+1}" for i in range(5))]
fig, axes = plt.subplots(5, 1, figsize=(11, 10), sharex=True)
for i, r in enumerate(RHO):
    A, phH, phQ = mode_params(r)
    ax = axes[i]
    ax.plot(U, H_mode(r, U), color=CAT[i], lw=1.0)
    ax.axhline(A, color="#999999", lw=0.6, ls="--"); ax.axhline(-A, color="#999999", lw=0.6, ls="--")
    for k, v in contacts(0.5, r.imag, -5, 400).items():
        if 2 <= v <= XMAX:
            ax.axvline(math.log(v), color=CAT[i], lw=0.5, alpha=0.5)
    ax.set_ylabel(f"H_{i+1}(u)")
    ax.text(0.99, 0.92, f"Z{i+1}: T = {r.imag:.6f}, A = 2/|ρ| = {A:.5f}, φ = π − arg ρ = {phH:.5f} rad ; traits = contacts C_k (Q réel)", ha="right", va="top", transform=ax.transAxes, fontsize=7.5)
axes[-1].set_xlabel("u = log x")
axes[0].set_title("Figure 1 — modes harmoniques intrinsèques H_i(u) = A_i cos(T_i u + φ_i) : amplitude, fréquence et phase constantes")
fig.tight_layout(); fig.savefig(FIG / "fig1_intrinsic_modes_u.png", dpi=150); plt.close(fig)
sub = U[::40]
for n, u in enumerate(sub):
    rows.append(f"{u:.9f},{math.exp(u):.6f}," + ",".join(f"{float(H_mode(r, u)):.9f}" for r in RHO))
write_csv(FIG / "fig1_intrinsic_modes_u.csv", rows[0], rows[1:])

# ---------------------------------------------------------------------------------------------- figure 2 : Tours Q_i
fig = plt.figure(figsize=(15, 9))
gs = fig.add_gridspec(3, 5, height_ratios=[1.2, 1.2, 1.4])
rows = ["i,k,u_k=log C_k,C_k,Re Q(u_k),Im Q(u_k),|Q(u_k)|,unwrapped_phase_at_contact"]
axp = fig.add_subplot(gs[0, :])
axr = fig.add_subplot(gs[1, :], sharex=axp)
U2 = np.linspace(math.log(2.0), math.log(60.0), 6000)
for i, r in enumerate(RHO):
    Q = Q_mode(r, U2)
    ph = r.imag * U2 + mode_params(r)[2]          # phase exacte T u − arg ρ (= déroulement continu de arg Q)
    assert np.max(np.abs(np.exp(1j * ph) - Q)) < 1e-12
    axp.plot(U2, ph, color=CAT[i], lw=1.2, label=f"Z{i+1} : pente = T = {r.imag:.4f}")
    axr.plot(U2, Q.real, color=CAT[i], lw=1.0)
    axr.plot(U2, Q.imag, color=CAT[i], lw=0.8, ls=":")
    ks = [k for k in range(-5, 400) if math.log(2.0) <= log_contact(0.5, r.imag, k) <= math.log(60.0)]
    for k in ks:
        uk = log_contact(0.5, r.imag, k); q = Q_mode(r, uk)
        axr.plot([uk], [q.real], marker="s", ms=4, color=CAT[i])
        axp.plot([uk], [k * math.pi], marker="s", ms=3, color=CAT[i])
        rows.append(f"{i+1},{k},{uk:.9f},{math.exp(uk):.6f},{q.real:.9f},{q.imag:.9f},{abs(q):.12f},{k*math.pi:.9f}")
axp.set_ylabel("arg Q déroulé (rad)"); axp.legend(fontsize=8, ncol=5, loc="upper left")
axp.set_title("Figure 2a — phase déroulée de Q_i : droites de pente T_i (fréquence intrinsèque constante) ; carrés = contacts, phase = kπ")
axr.set_ylabel("Re Q (trait), Im Q (pointillé)"); axr.set_xlabel("u = log x")
axr.set_title("Figure 2b — Re Q_i et Im Q_i : module 1 ; contacts C_k = points où Im Q = 0, Re Q = (−1)^k")
for i, r in enumerate(RHO):
    ax = fig.add_subplot(gs[2, i], aspect="equal")
    us = np.linspace(math.log(2.0), math.log(2.0) + 1.5 * math.pi / r.imag, 300)
    Q = Q_mode(r, us)
    ax.plot(Q.real, Q.imag, color=CAT[i], lw=1.4)
    ax.annotate("", xy=(Q.real[-1], Q.imag[-1]), xytext=(Q.real[-6], Q.imag[-6]), arrowprops=dict(arrowstyle="->", color=CAT[i]))
    ax.plot([0], [0], marker="+", color="#333333", ms=8)
    ax.plot([Q.real[0]], [Q.imag[0]], marker="o", color="#333333", ms=5)
    ax.plot([1, -1], [0, 0], marker="s", ls="none", ms=4, color="#333333")
    ax.set_title(f"Z{i+1} : Q_i sur 3/4 de tour depuis u = log 2", fontsize=8)
    ax.set_xlim(-1.3, 1.3); ax.set_ylim(-1.3, 1.3)
fig.suptitle("Figure 2 — Tours complexes normalisées Q_i(u) = e^{i(T_i u + φ)} : |Q| = 1, progression angulaire T_i par unité de u, contacts à Q = ±1, pôle = origine")
fig.tight_layout(); fig.savefig(FIG / "fig2_normalized_towers.png", dpi=150); plt.close(fig)
write_csv(FIG / "fig2_normalized_towers.csv", rows[0], rows[1:])

# ---------------------------------------------------------------------------------------------- figure 3 : projection en x
fig, axes = plt.subplots(5, 1, figsize=(11, 10), sharex=True)
sel = X <= 300
for i, r in enumerate(RHO):
    ax = axes[i]
    ax.plot(X[sel], H_mode(r, U[sel]), color=CAT[i], lw=1.0)
    for p in P[P <= 300]:
        ax.axvline(p, color="#cccccc", lw=0.3, zorder=0)
    ax.set_ylabel(f"H_{i+1}")
axes[-1].set_xlabel("x (AVERTISSEMENT : la période apparente 2πx/T_i croît avec x par changement de coordonnée ; T_i est constant)")
axes[0].set_title("Figure 3 — projection des modes intrinsèques en abscisse première x ; dilatation apparente = effet de coordonnée u → x")
fig.tight_layout(); fig.savefig(FIG / "fig3_projection_x.png", dpi=150); plt.close(fig)

# ---------------------------------------------------------------------------------------------- figure 4 : S_i(x), enveloppe, extrema
fig, axes = plt.subplots(5, 1, figsize=(11, 10), sharex=True)
sel = X <= 300
rows = ["i,x,u,S_i,envelope_2x^beta/(|rho| log x),density_dS/du"]
for i, r in enumerate(RHO):
    ax = axes[i]
    Si = S(r, X[sel])
    env = 2.0 * np.exp(r.real * U[sel]) / (abs(r) * U[sel])           # enveloppe asymptotique de S (|x^ρ/(ρ log x)| × 2)
    ax.plot(X[sel], Si, color=CAT[i], lw=1.1, label="S_i(x) = −2 Re Ei(ρ_i log x)")
    ax.plot(X[sel], env, color="#999999", lw=0.6, ls="--", label="enveloppe asymptotique 2x^β/(|ρ| log x) (varie avec x)")
    ax.plot(X[sel], -env, color="#999999", lw=0.6, ls="--")
    for k, v in density_zeros(r.imag, -5, 400).items():
        if 2 <= v <= 300:
            ax.plot([v], [float(S(r, v))], marker="o", ms=3.5, color="#333333")
    ax.set_ylabel(f"S_{i+1}")
    for n in range(0, sel.sum(), 60):
        rows.append(f"{i+1},{X[sel][n]:.6f},{U[sel][n]:.9f},{Si[n]:.9f},{env[n]:.9f},{S_density_u(r, U[sel][n]):.9f}")
axes[0].legend(fontsize=7.5, loc="lower right")
axes[-1].set_xlabel("x")
axes[0].set_title("Figure 4 — contributions exactes au comptage S_i(x) : enveloppe VARIABLE en x (points = extrema, cos(T log x) = 0) ; paramètres (β, T) constants")
fig.tight_layout(); fig.savefig(FIG / "fig4_exact_counting_contributions.png", dpi=150); plt.close(fig)
write_csv(FIG / "fig4_exact_counting_contributions.csv", rows[0], rows[1:])

# ---------------------------------------------------------------------------------------------- figure 5 : reconstruction collective
grid = np.unique(np.concatenate([np.exp(np.linspace(math.log(2.0), math.log(130.0), 4000)), P[P <= 130], P[P <= 130] - 1e-9, P[P <= 130] + 1e-9]))
grid = grid[grid >= 2.0]
Jg, lig, Fg = J0(grid), li(grid), F_background(grid)
Sg = np.array([S(r, grid) for r in RHO])
Fk = Fg[None, :] + np.cumsum(Sg, axis=0)
S5000 = np.array([S(r, grid) for r in RHO_ALL]).sum(axis=0)
fig, ax = plt.subplots(figsize=(11, 5))
ax.step(grid, Jg - lig, where="post", color="#333333", lw=1.2, label="J0 − li (escalier, milieu aux sauts)")
ax.plot(grid, Fg - lig, color="#888888", lw=0.9, ls="--", label="fond F − li = −log 2 + ∫_x^∞ dt/(t(t²−1)log t)")
for i in range(5):
    ax.plot(grid, Fk[i] - lig, color=CAT[i], lw=1.2, label=f"F + Σ_(i≤{i+1}) S_i − li")
ax.plot(grid, Fg + S5000 - lig, color="#999999", lw=0.7, ls=":", label="F + Σ_(i≤5000) S_i − li (complément mesuré)")
for q, k in [(a, b) for a, b in zip(__import__('common').ATOM_X, 1 / __import__('common').ATOM_W) if a <= 130 and b > 1]:
    ax.axvline(q, color="#d1742a", lw=0.5, ls=":", zorder=0)
for p in P[P <= 130]:
    ax.axvline(p, color="#dddddd", lw=0.4, zorder=0)
ax.set_xlabel("x (gris = premiers ; pointillés orange = puissances de premiers)"); ax.set_ylabel("écart à li(x)")
ax.set_title("Figure 5 — reconstruction collective du canal de comptage J0 : fond complet, cinq contributions EXACTES cumulées, complément spectral (5000 zéros)")
ax.legend(fontsize=7.5, ncol=2, loc="lower left")
fig.tight_layout(); fig.savefig(FIG / "fig5_collective_reconstruction.png", dpi=150); plt.close(fig)
rows = ["x,J0,li,F,S1,S2,S3,S4,S5,F5,S_sum_5000"]
for n in range(0, len(grid), 8):
    rows.append(f"{grid[n]:.6f},{Jg[n]:.6f},{lig[n]:.9f},{Fg[n]:.9f}," + ",".join(f"{Sg[i,n]:.9f}" for i in range(5)) + f",{Fk[4,n]:.9f},{S5000[n]:.9f}")
write_csv(FIG / "fig5_collective_reconstruction.csv", rows[0], rows[1:])
# contrôle : les modes normalisés NE reconstruisent PAS J0 (règle D de la mission)
Hsum = np.sum([H_mode(r, np.log(grid)) for r in RHO], axis=0)
rms_exact = float(np.sqrt(np.mean((Jg - Fk[4]) ** 2)))
rms_modes = float(np.sqrt(np.mean((Jg - Fg - Hsum) ** 2)))
rms_modes_scaled = float(np.sqrt(np.mean((Jg - Fg - Hsum * np.sqrt(grid) / np.log(grid)) ** 2)))
LOG.check("modes_do_not_reconstruct_J0", "MESURE",
          f"résidu RMS de J0 − F après 5 termes : contributions exactes {rms_exact:.4f} ; somme des modes normalisés {rms_modes:.4f} ; modes × √x/log x {rms_modes_scaled:.4f} ; "
          "les modes × √x/log x approchent S_i au premier ordre asymptotique (enveloppe), mais seule la contribution exacte entre dans l'identité de reconstruction (règle D)", depends="graphic")

# ---------------------------------------------------------------------------------------------- figure 6 : contacts et écarts premiers
fig, ax = plt.subplots(figsize=(11, 4.6))
rows = ["i,k,C_ik,u_ik,gap_j_containing,p_j,p_next,d_ij_of_that_gap,Q_real_at_contact"]
Sp = np.array([S(r, P) for r in RHO]); d = np.diff(Sp, axis=1)
for j in range(N_GAPS):
    ax.axvspan(math.log(P[j]), math.log(P[j + 1]), color="#f4f4f4" if j % 2 else "#ffffff", zorder=0)
for i, r in enumerate(RHO):
    cs = {k: v for k, v in contacts(0.5, r.imag, -5, 400).items() if 2 <= v <= XMAX}
    for k, v in cs.items():
        ax.plot([math.log(v)], [i + 1], marker="|", ms=12, color=CAT[i])
        j = int(np.searchsorted(P, v, side="right") - 1)
        j = min(max(j, 0), N_GAPS - 1)
        rows.append(f"{i+1},{k},{v:.9f},{math.log(v):.9f},{j+1},{int(P[j])},{int(P[j+1])},{d[i,j]:.9f},{Q_mode(r, math.log(v)).real:+.0f}")
ax.set_yticks(range(1, 6)); ax.set_yticklabels([f"Z{i+1} (π/T = {math.pi/RHO[i].imag:.4f})" for i in range(5)])
ax.set_xlabel("u = log x ; bandes alternées = écarts premiers [p_j, p_(j+1)]")
ax.set_title("Figure 6 — contacts C_(i,k) (pas logarithmique π/T_i constant par Tour) synchronisés aux bornes des 128 écarts premiers")
ax.set_xlim(math.log(2.0), math.log(XMAX))
fig.tight_layout(); fig.savefig(FIG / "fig6_contacts_and_prime_gaps.png", dpi=150); plt.close(fig)
write_csv(FIG / "fig6_contacts_and_prime_gaps.csv", rows[0], rows[1:])

json.dump(dict(zeros=[dict(rank=i + 1, T=float(r.imag), beta=0.5, A=mode_params(r)[0], phi_H=mode_params(r)[1], phi_Q=mode_params(r)[2], pitch=math.pi / r.imag) for i, r in enumerate(RHO)],
               dilation=dil, log=LOG.rows), open(HERE / "stable_towers_results.json", "w"), indent=1)
print("TOTAL", LOG.counts())
