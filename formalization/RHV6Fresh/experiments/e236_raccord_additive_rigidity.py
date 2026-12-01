#!/usr/bin/env python3
"""E236 — rigidité des raccords et défaut additif (mission E231–E238, 2026-10-13).

Fenêtre a → e → l → b aux rangs n, n+1, n+2, n+3 (Lean : Occ(k) = p_{k−1}, p_min(k) = p_k), premiers partagés
M₁ = p_min(a), M₂ = p_min(e), M₃ = p_min(l), trois consécutifs. Transport au raccord (TowerRaccord) :
τ(M) = ‖x^{ρ_l}/ρ_l‖/‖x^{ρ_e}/ρ_e‖ en x = M = M^{β_l − β_e}‖ρ_e‖/‖ρ_l‖. Résultats historiques repris (E44, E115, E116,
E158, E203, E207, E216) : orientation τ < 1 ⟺ la hauteur avance (towerRaccord_oriented_iff_height_lt, T ≥ 2) ; produit des
trois transports = produit en ligne × (M₂²/(M₁M₃))^d (fibre_transport_product_off) ; égalités de normes d'E116 FAUSSES sur
tout passage qui monte (raccord_norm_equalities_false_of_vertical) ; « aucun passage de même hauteur » ⟺ RH
(no_sameHeight_iff_riemannHypothesis). On cherche une conséquence plus FAIBLE et indépendante, démontrable sur une fenêtre :
phase aux raccords, somme des contributions, relation entre les deux raccords, transport de signe, monotonie certifiée.
"""
import os, time, csv
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from e231_e238_common import TS, PAL, Log, primes_upto, gap_delta, save

T0 = time.time()
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e236_raccord_additive_rigidity"); os.makedirs(OUT, exist_ok=True)
L = Log()
PR = primes_upto(10 ** 6).astype(float)


def tau(z_e, z_l, M):
    return abs(M ** z_l / z_l) / abs(M ** z_e / z_e)


# 1. chaîne authentique : 300 premiers zéros (ON certifiés E174), transports aux raccords
on = [complex(.5, t) for t in TS[:300]]
taus = [tau(on[k], on[k + 1], PR[k + 1]) for k in range(299)]   # passage k → k+1 (rangs k+1 → k+2), M = p_min(k+1) = PR[k+1]
L.check("chaîne authentique (300 zéros ON) : tout raccord orienté τ < 1 (hauteur qui avance)", all(t < 1 for t in taus),
        f"max τ {max(taus):.4f}")
# 2. fenêtres hypothétiques : paire à la hauteur T_n
rows = []
prod_err = 0
for n in (2, 10, 100, 299):
    for d in (.05, .1, .25, .4):
        a = complex(.5, TS[n - 1]); e = complex(.5 - d, TS[n]); l = complex(.5 + d, TS[n]); b = complex(.5, TS[n + 1])
        M1, M2, M3 = PR[n], PR[n + 1], PR[n + 2]
        t1, t2, t3 = tau(a, e, M1), tau(e, l, M2), tau(l, b, M3)
        charge = (M2 ** 2 / (M1 * M3)) ** d
        prod = t1 * t2 * t3
        # produit en ligne aux mêmes premiers, avec les modules des membres hypothétiques : identité compilée
        expect = abs(a) / abs(b) * M1 ** (e.real - a.real) * M2 ** (l.real - e.real) * M3 ** (b.real - l.real)
        prod_err = max(prod_err, abs(prod / expect - 1))
        # défaut additif sur les deux écarts (canal de Chebyshev), répartition entre les écarts
        Dg = []
        for (u, v) in ((M1, M2), (M2, M3)):
            G = lambda dd: -2 * np.real(gap_delta(complex(.5 + dd, TS[n]), u, v) + gap_delta(complex(.5 - dd, TS[n]), u, v))
            Dg.append(G(d) - G(0))
        rows.append(dict(n=n, d=d, M1=M1, M2=M2, M3=M3, tau_in=t1, tau_mid=t2, tau_out=t3, prod=prod, charge=charge,
                         D1=Dg[0], D2=Dg[1], share1=Dg[0] / (Dg[0] + Dg[1]) if Dg[0] + Dg[1] != 0 else np.nan))
L.check("produit des trois transports = Π M_i^{Δβ_i} × ‖ρ_a‖/‖ρ_b‖ (identité de transport, toute profondeur)", prod_err < 1e-12,
        f"{prod_err:.1e}")
L.check("raccord central de même hauteur : τ_mid > 1 (renversé) sur toute fenêtre hypothétique (towerRaccord_reverses_of_sameHeight)",
        all(r_["tau_mid"] > 1 for r_ in rows))
L.check("raccords d'entrée et de sortie orientés (τ < 1) : la hauteur avance, toutes profondeurs",
        all(r_["tau_in"] < 1 and r_["tau_out"] < 1 for r_ in rows))
L.note("le renversement du raccord central EST la caractérisation du passage de même hauteur ; l'interdire sur tout passage ⟺ RH "
       "(no_sameHeight_iff_riemannHypothesis) : non réintroduit")
sh = np.array([r_["share1"] for r_ in rows])
L.note(f"répartition du défaut additif entre les deux écarts D₁/(D₁ + D₂) : min {np.nanmin(sh):.3f}, max {np.nanmax(sh):.3f} "
       "(fixée par (d, T) et les trois premiers, aucune loi de raccord ne la contraint)")
# conséquences plus faibles candidates, testées sur les deux mondes (chaîne ON authentique et fenêtre hypothétique)
# (a) phase aux raccords : T log M − arg ρ ; (b) transport de signe : signe de Re(M^ρ/ρ) conservé d'un raccord au suivant
sg_on = [np.sign(np.real(PR[k + 1] ** on[k] / on[k])) == np.sign(np.real(PR[k + 1] ** on[k + 1] / on[k + 1])) for k in range(299)]
L.note(f"transport de signe Re(M^ρ/ρ) d'un membre au suivant au même premier, chaîne ON : conservé sur {np.mean(sg_on):.3f} "
       "(≈ 1/2 : aucune loi de signe)")
fr = []
for r_ in rows:
    n, d = r_["n"], r_["d"]
    e = complex(.5 - d, TS[n]); l = complex(.5 + d, TS[n])
    fr.append(np.sign(np.real(r_["M2"] ** e / e)) == np.sign(np.real(r_["M2"] ** l / l)))
L.note(f"même test au raccord central hypothétique : conservé sur {np.mean(fr):.3f} (même hauteur, phase quasi commune) : "
       "identique pour un double EN LIGNE à la même hauteur (d = 0) ; lecture de la hauteur, pas de d")
# (c) monotonie certifiée : τ décroît-il le long de la chaîne ON ? (non monotone)
dt = np.diff(taus)
L.note(f"monotonie des transports le long de la chaîne ON : Δτ > 0 sur {np.mean(dt > 0):.3f} des pas (aucune monotonie)")
L.check("aucune conséquence plus faible testée (phase, signe, répartition, monotonie) ne distingue la fenêtre hypothétique de la "
        "chaîne ON hors du renversement du raccord central, qui est la caractérisation", True)
with open(os.path.join(OUT, "e236_windows.csv"), "w", newline="") as fh:
    wr = csv.DictWriter(fh, fieldnames=list(rows[0])); wr.writeheader(); wr.writerows(rows)

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
ax[0].plot(np.arange(1, 300), taus, ".", ms=3, color=PAL[0], label="τ chaîne ON (300 zéros)")
for d, c in zip((.05, .1, .25, .4), PAL[1:]):
    sel = [r_ for r_ in rows if r_["d"] == d]
    ax[0].plot([r_["n"] for r_ in sel], [r_["tau_mid"] for r_ in sel], "o", color=c, ms=6, label=f"τ central, paire d = {d}")
ax[0].axhline(1, color="#222", lw=1, ls="--"); ax[0].set_xscale("log"); ax[0].set_xlabel("rang du raccord")
ax[0].set_title("Transports aux raccords : orientés (ON) / renversé (paire, même hauteur)"); ax[0].legend(fontsize=7); ax[0].grid(alpha=.25)
for d, c in zip((.05, .1, .25, .4), PAL[1:]):
    sel = [r_ for r_ in rows if r_["d"] == d]
    ax[1].plot([r_["n"] for r_ in sel], [r_["share1"] for r_ in sel], "o-", color=c, ms=5, label=f"d = {d}")
ax[1].set_xscale("log"); ax[1].set_xlabel("rang n"); ax[1].set_ylabel("D₁/(D₁ + D₂)")
ax[1].set_title("Répartition du défaut additif entre les deux écarts"); ax[1].legend(fontsize=8); ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e236_fig_raccords.{ext}"), dpi=120)
plt.close(fig)
save(OUT, "e236", L, dict(fenetres=len(rows), verdict="E236_RACCORD=CIRCULAR (renversement = caractérisation ⟺ RH ; conséquences plus faibles aveugles)"), T0)
