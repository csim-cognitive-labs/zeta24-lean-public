#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Figures A (Tours individuelles du canal J, x de 2 à 60) et C (cartes thermiques 300 × 1000) de la campagne E264–E267."""
import sys, os, time, math
import matplotlib.ticker
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from e264_e267_common import *
from matplotlib.colors import TwoSlopeNorm

T0 = time.time()
d = np.load(os.path.join(DATA, "e264_matrix.npz")); CJ = d["CJ"]
# ---------------------------------------------------------------- A : Tours individuelles
xg = np.exp(np.linspace(math.log(2), math.log(60), 3000))
lix = li_vec(xg)
primes = PR[PR <= 60]
for name, grp in [("A1_zeros_1_3", [1, 2, 3]), ("A2_zeros_4_8", [4, 5, 6, 7, 8]), ("A3_zeros_50_100_200_300", [50, 100, 200, 300])]:
    fig, ax = plt.subplots(figsize=(13, 5))
    ax2 = ax.twinx(); ax2.grid(False)
    ax2.plot(xg, lix, color=GREY, lw=1.0, ls="--", label="fond li(x) (axe droit)")
    for k in range(len(primes) - 1):
        ax.axvspan(primes[k], primes[k + 1], color="#000000", alpha=0.03 if k % 2 else 0.0, lw=0)
    for p in primes: ax.axvline(p, color="#999999", lw=0.5, alpha=0.7)
    for c, j in zip(PAL, grp):
        T = TS[j - 1]; r = 0.5 + 1j * T
        b = -2 * np.real(ei(r * np.log(xg)))
        ax.plot(xg, b, color=c, lw=0.9, label=f"−2 Re Ei(ρ_{j} log x), T = {T:.2f}")
        a = math.atan(2 * T); ks = np.arange(math.floor((T * math.log(2) - a) / math.pi), math.ceil((T * math.log(60) - a) / math.pi) + 1)
        ck = np.exp((a + ks * math.pi) / T); ck = ck[(ck > 2) & (ck < 60)]
        ax.plot(ck, -2 * np.real(ei(r * np.log(ck))), "o", color=c, ms=3.5, mfc="white", mew=0.9)
    ax.axhline(0, color="black", lw=0.5)
    ax.set_xscale("log"); ax.xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter()); ax.xaxis.set_minor_locator(matplotlib.ticker.NullLocator())
    labs, last = [], -10.0
    for p in primes:   # on n'étiquette que les premiers suffisamment espacés en log (41/43, 59/61 : un seul label)
        if math.log(p) - last > 0.06: labs.append(str(p)); last = math.log(p)
        else: labs.append("")
    ax.set_xticks(primes.tolist()); ax.set_xticklabels(labs, fontsize=7)
    ax.set_xlabel("x (échelle logarithmique ; traits verticaux = nombres premiers ; bandes alternées = écarts)")
    ax.set_ylabel("contribution ponctuelle −2 Re li(x^ρ) (axe gauche)"); ax2.set_ylabel("li(x)")
    h1, l1 = ax.get_legend_handles_labels(); h2, l2 = ax2.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, fontsize=7, loc="upper left", ncol=2)
    ax.set_title(f"E264 — Tours individuelles du canal J, zéros {grp} (ronds blancs : contacts ON C_k = exp((arctan 2T + kπ)/T)) ; deux axes y distincts", fontsize=9)
    savefig(fig, f"E264_{name}_tours_individuelles")

# ---------------------------------------------------------------- C : cartes thermiques 300 × 1000
M = CJ[:, :1000]
env = np.array([envelope_J(TS[j], PA[:1000], G[:1000]) for j in range(300)])
sat = np.percentile(np.abs(M), 98)
fig, axs = plt.subplots(3, 1, figsize=(13, 13))
ext = [1, 1000, 300, 1]
im0 = axs[0].imshow(M, aspect="auto", cmap="RdBu_r", norm=TwoSlopeNorm(0, -sat, sat), extent=ext, interpolation="nearest")
axs[0].set_title(f"C_{{j,n}} signée (saturation au 98e centile : ±{sat:.3f} ; {np.mean(np.abs(M)>sat)*100:.1f} % des cellules saturées)", fontsize=9)
fig.colorbar(im0, ax=axs[0], fraction=0.02, pad=0.01, label="C_{j,n}")
im1 = axs[1].imshow(np.sign(M), aspect="auto", cmap="RdBu_r", vmin=-1, vmax=1, extent=ext, interpolation="nearest")
axs[1].set_title("signe de C_{j,n}", fontsize=9); fig.colorbar(im1, ax=axs[1], fraction=0.02, pad=0.01, ticks=[-1, 0, 1], label="signe")
im2 = axs[2].imshow(M / env, aspect="auto", cmap="RdBu_r", vmin=-1, vmax=1, extent=ext, interpolation="nearest")
axs[2].set_title("C_{j,n} / enveloppe au premier ordre (2/log p)·|q^ρ − p^ρ|/|ρ| (≈ cosinus de phase ; bornes ±1)", fontsize=9)
fig.colorbar(im2, ax=axs[2], fraction=0.02, pad=0.01, label="C / enveloppe")
for ax in axs:
    ax.set_ylabel("indice du zéro j"); ax.grid(False)
axs[-1].set_xlabel("rang n de l'écart [p_n, p_{n+1}] (p_1 = 2 … p_1000 = 7919)")
fig.suptitle("E264 — Carte thermique 300 zéros × 1000 écarts, canal J", fontsize=10)
fig.tight_layout()
savefig(fig, "E264_C_cartes_thermiques")
print(f"[figures A, C] saturation {sat:.4f}, |C/env| > 1 : {np.mean(np.abs(M/env)>1)*100:.2f} % ; terminé en {time.time()-T0:.1f} s")
dump_json({"saturation_98": float(sat), "fraction_saturee": float(np.mean(np.abs(M) > sat)), "fraction_abs_C_sur_env_sup_1": float(np.mean(np.abs(M / env) > 1))},
          os.path.join(HERE, "E264_matrice", "e264_figures_AC.json"))
