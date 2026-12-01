#!/usr/bin/env python3
"""E342-A — figures de synthèse (validateur, après gel du producteur).

1. inversion_weighted_vs_unweighted.png : |erreur| en T et en β des trois couples selon l'horizon, ajustement non pondéré
   contre ajustement pondéré par B(ω) (règle retenue).
2. ghost_residual_map.png : résidu |P − M_θ̂| / B et seuil d'exclusion d'un 4e mode (ON isolé, paire miroir) sur ]5, 28[.
3. counting_plane_F_plus_S.png : plan du comptage, J0 − F (premiers) contre S_3 (couples reconstruits) et S_10, S_30, S_100
   (zéros certifiés / publiés), x ∈ ]1, 617].
Palette : emplacements catégoriels 1–3 (bleu, orange, vert d'eau) dans l'ordre fixe ρ1, ρ2, ρ3, validée
(validate_palette.js, light) ; marqueurs distincts et étiquettes en plus de la couleur.
"""
import csv
import json
import math
import sys
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE / "producer")); sys.path.insert(0, str(HERE / "validator"))
from spectral_core import Window, complement_bound, prime_power_atoms  # noqa: E402
from inverse_e342 import model, D_MAX, N_CUT  # noqa: E402
from validate_e342 import load_zeros, re_ei, J0, Fbg  # noqa: E402

FIG = HERE / "figures"; OUT = HERE / "validator_out"; PO = HERE / "producer_out"
COL = ["#2a78d6", "#eb6834", "#1baf7a"]; MK = ["o", "s", "^"]
INK, INK2, GRID = "#0b0b0b", "#52514e", "#e4e3df"
plt.rcParams.update({"axes.edgecolor": INK2, "axes.labelcolor": INK, "xtick.color": INK2, "ytick.color": INK2,
                     "axes.grid": True, "grid.color": GRID, "grid.linewidth": 0.6, "axes.spines.top": False,
                     "axes.spines.right": False, "font.size": 9, "lines.linewidth": 2})


def fig_errors():
    Tc, _, _ = load_zeros()
    w = [r for r in csv.DictReader((OUT / "A2_weighted_couples.csv").open()) if r["cut"] == "30"]
    u = [r for r in csv.DictReader((OUT / "A2_couples.csv").open()) if r["cut"] == "28"]
    fig, ax = plt.subplots(1, 2, figsize=(11, 4.2), sharey=True)
    for k, key in enumerate(("err_T", "err_beta")):
        for j in range(3):
            ww = sorted([r for r in w if int(r["j"]) == j + 1], key=lambda r: int(r["window"]))
            uu = sorted([r for r in u if int(r["j"]) == j + 1], key=lambda r: int(r["window"]))
            xs = [int(r["window"]) for r in ww]
            ax[k].loglog(xs, [max(abs(float(r[key])), 1e-16) for r in ww], marker=MK[j], color=COL[j], label=f"ρ{j+1} pondéré (coupure 30)")
            ax[k].loglog([int(r["window"]) for r in uu], [max(abs(float(r[key])), 1e-16) for r in uu], marker=MK[j],
                         color=COL[j], ls=":", lw=1.2, alpha=0.8, label=f"ρ{j+1} non pondéré (coupure 28)")
        ax[k].set_xlabel("borne de la fenêtre x_b (fenêtres [2, x_b])")
        ax[k].set_title(["|T̂ − T certifié|", "|β̂ − 1/2|"][k], color=INK)
    ax[0].set_ylabel("erreur absolue")
    ax[1].legend(fontsize=7, ncol=2, frameon=False)
    fig.suptitle("Inversion aveugle depuis les seuls premiers : pondération par la borne du complément B(ω)", color=INK)
    fig.tight_layout(); fig.savefig(FIG / "inversion_weighted_vs_unweighted.png", dpi=140); plt.close(fig)


def fig_ghost():
    atoms = prime_power_atoms(1_100_000)
    wf = {r["window"][1]: r for r in json.loads((PO / "weighted_fit_cut28.json").read_text())}
    fig, ax = plt.subplots(1, 2, figsize=(11, 4.2), sharey=True)
    for k, xb in enumerate((41, 999959)):
        r = wf[xb]; win = Window(2, xb, r["K"]); th = np.array(r["theta_weighted"])
        om = np.arange(5.05, 28.0, 0.05)
        P, _ = win.prime_side(atoms, om); B, _ = complement_bound(win, om, 28.0, D_MAX, n_cut_exact=N_CUT)
        res = np.abs(P - model(win, th, om))
        on = np.abs(win.W_hat(0j) + win.W_hat(-2j * om))
        ax[k].semilogy(om, res / B, color=INK, lw=1.5, label="résidu |P − M_θ̂| / B")
        ax[k].semilogy(om, (on - res) / B, color=COL[0], lw=1.5, label="(amplitude min. d'un 4e zéro ON − résidu) / B")
        ax[k].axhline(1, color=INK2, lw=1, ls="--"); ax[k].text(5.3, 1.15, "seuil 1 : au-dessus, 4e mode exclu", color=INK2, fontsize=7)
        for j in range(3):
            ax[k].axvline(th[2 * j], color=COL[j], lw=1, ls=":"); ax[k].text(th[2 * j] + 0.1, 1e-6, f"T̂{j+1}", color=INK2, fontsize=7)
        ax[k].set_title(f"[2, {xb}]", color=INK); ax[k].set_xlabel("ω")
    ax[0].legend(fontsize=7, frameon=False, loc="lower left")
    fig.suptitle("Fantômes : aucun 4e mode requis sous la coupure ; exclusion par les premiers seuls hors de la zone voisine de 28", color=INK)
    fig.tight_layout(); fig.savefig(FIG / "ghost_residual_map.png", dpi=140); plt.close(fig)


def fig_plane():
    Tc, _, Tall = load_zeros()
    wf = {r["window"][1]: r for r in json.loads((PO / "weighted_fit_cut30.json").read_text())}
    th = wf[999959]["theta_weighted"]
    atoms = prime_power_atoms(700)
    xs = np.linspace(1.6, 617, 2500)
    JF = np.array([J0(x, atoms) - Fbg(x) for x in xs])
    S3 = sum(-2 * re_ei(complex(th[2 * j + 1], th[2 * j]), xs)[0] for j in range(3))
    fig, ax = plt.subplots(figsize=(11, 4.6))
    ax.plot(xs, JF, color="#9b9a96", lw=1.0, label="J0 − F (premiers, exact)", drawstyle="steps-post")
    for N, c, lw in ((100, INK, 1.2), (30, INK2, 1.0), (10, "#8a8985", 1.0)):
        SN = (-2 * re_ei(0.5 + 1j * Tall[:N], xs)).sum(0)
        ax.plot(xs, SN, color=c, lw=lw, label=f"S_{N} (zéros publiés, validateur)")
    ax.plot(xs, S3, color=COL[0], lw=2, label="S_3 (trois couples reconstruits depuis les premiers)")
    ax.set_xscale("log"); ax.set_xlabel("x"); ax.set_ylabel("comptage − fond")
    ax.legend(fontsize=7, frameon=False, ncol=2)
    ax.set_title("Plan du comptage : écarts premiers (sauts horizontaux de J0) et contributions S_N = Σ −2 Re Ei(ρ log x)", color=INK)
    fig.tight_layout(); fig.savefig(FIG / "counting_plane_F_plus_S.png", dpi=140); plt.close(fig)


if __name__ == "__main__":
    fig_errors(); fig_ghost(); fig_plane(); print("figures écrites")
