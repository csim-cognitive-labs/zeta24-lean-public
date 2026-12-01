#!/usr/bin/env python3
"""E240 — courant harmonique individuel (mission E239–E241, partie B, 2026-10-13).

u_n(t) = e^{d_n t + iT_n t}, J_n = Im(ū_n u_n') = T_n e^{2d_n t}, K_n = e^{2d_n t}, Q = K_{n+1}/K_n = e^{2(d_{n+1} − d_n)t}
(Lean : harmonicCurrent_eq, currentRatio_eq). Tests A–E ; arrivées hors ligne HYPOTHÉTIQUES (jamais des zéros de ζ).
"""
import os, sys, time, csv
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.dirname(HERE))
from e231_e238_common import TS, PAL, Log, save

T0 = time.time(); OUT = HERE; L = Log()
rng = np.random.default_rng(240)


def u(d, T, t):
    return np.exp((d + 1j * T) * t)


# identités
err = 0.0
for _ in range(200):
    d, T, t = rng.uniform(-.5, .5), rng.uniform(1, 200), rng.uniform(-3, 8)
    h = 1e-6
    du = (u(d, T, t + h) - u(d, T, t - h)) / (2 * h)
    J = np.imag(np.conj(u(d, T, t)) * du)
    err = max(err, abs(J - T * np.exp(2 * d * t)) / (T * np.exp(2 * d * t)))
L.check("J = Im(ū u') = T e^{2dt} (dérivée numérique, 200 tirages)", err < 1e-6, f"erreur relative max {err:.2e}")
d1, d2 = rng.uniform(-.5, .5, 100), rng.uniform(-.5, .5, 100); t = rng.uniform(-3, 8, 100)
Q = np.exp(2 * d2 * t) / np.exp(2 * d1 * t)
L.check("Q = K₂/K₁ = e^{2(d₂ − d₁)t}", np.max(np.abs(Q - np.exp(2 * (d2 - d1) * t)) / Q) < 1e-12)


def line_contacts(T, ks):
    return np.exp((np.arctan(2 * T) + ks * np.pi) / T)


def contacts(beta, T, ks):
    return np.exp((np.arctan(T / beta) + ks * np.pi) / T)


# Test A : enroulement et phase seuls, arrivée hypothétique à la hauteur du zéro suivant
rows = []
ks = np.arange(0, 6)
for j in (0, 9, 99, 299):
    Te, Tl = TS[j], TS[j + 1]
    for d in (.01, .05, .1, .25, .4):
        beta = .5 - d
        lam = contacts(beta, Tl, ks) / line_contacts(Tl, ks)
        adm = np.allclose(lam, lam[0]) and 1 <= lam[0] < np.exp(1 / (2 * Tl ** 2))
        Ce = contacts(.5, Te, ks)
        Qc = np.exp(2 * (-d - 0) * np.log(Ce))      # départ ON, arrivée de profondeur −d
        rows.append(dict(j=j + 1, Te=Te, Tl=Tl, d=d, admissible=adm, lam=lam[0], Q0=Qc[0], Q1=Qc[1],
                         rel_var=abs(Qc[1] / Qc[0] - 1), pred=1 - np.exp(-2 * d * np.pi / Te)))
L.check("A — pour toute profondeur d ∈ {0,01 … 0,4} et tout passage testé, la grille d'arrivée est admissible "
        "(contacts = ligne × λ, 1 ≤ λ < e^{1/(2T²)}) : enroulement et phase n'imposent rien au courant",
        all(r["admissible"] for r in rows), f"{len(rows)} cas")
L.check("B — Q = 1 en un contact C_k > 1 du départ ⟺ d = 0 : Q(C_0) ≠ 1 dans tous les cas hors ligne",
        all(abs(r["Q0"] - 1) > 1e-12 for r in rows))
L.check("C — Q(C_0) ≠ Q(C_1) dès d ≠ 0 ; variation relative = 1 − e^{−2dπ/T_e} exactement",
        all(abs(r["rel_var"] - r["pred"]) < 1e-12 * max(1, r["pred"]) + 1e-15 for r in rows),
        f"d = 0,1 : {[f'{r['rel_var']:.2e}' for r in rows if r['d'] == .1]}")
L.check("D — Q non constant pour d ≠ 0 : strictement décroissant en t (currentRatio_strictMono, d₂ < d₁)",
        all(r["Q1"] < r["Q0"] for r in rows))
L.note("lisibilité : entre deux contacts consécutifs la variation relative de Q est ≈ 2dπ/T_e (T₃₀₀ ≈ 541 : 1,2·10⁻³ à d = 0,1) ; "
       "le test C est un détecteur, il ne fournit pas l'égalité")
# Test E : passages authentiques (300 premiers zéros, tous ON d'après le comptage certifié jusqu'à T_cut, E174)
Qauth = []
for j in range(299):
    Ce = contacts(.5, TS[j], ks[:2])
    Qauth.append(np.exp(2 * 0 * np.log(Ce)))
L.check("E — passages authentiques (299, données ON) : Q(C_0) = Q(C_1) = 1", np.allclose(Qauth, 1))
L.note("E est CIRCULAIRE comme fermeture : l'égalité observée découle de d = 0 sur les données (comptage certifié), et "
       "contact_current_transport_iff montre qu'elle ÉQUIVAUT au but radialFactor = 1 ; aucun théorème ne la fournit avant l'arrivée")
L.note("sonde ProbeE240_TwoContactCurrent : le but :399 est réécrit exactement en currentRatio(d_e, d_l)(log C_0) = "
       "currentRatio(d_e, d_l)(log C_1) ; aucune hypothèse du contexte ne le ferme")
with open(os.path.join(OUT, "e240_tests.csv"), "w", newline="") as fh:
    wr = csv.DictWriter(fh, fieldnames=list(rows[0])); wr.writeheader(); wr.writerows(rows)

fig, ax = plt.subplots(1, 2, figsize=(14, 5))
tt = np.linspace(0, np.log(1e6), 600)
Te = TS[0]
for d, c in zip((0, .05, .1, .25, .4), PAL):
    ax[0].plot(tt, np.exp(-2 * d * tt), color=c, lw=1.4, label=f"d_l = −{d}" if d else "d_l = 0 (ON)")
for k in range(0, 6):
    ax[0].axvline(np.log(contacts(.5, Te, np.array([k]))[0]), color="#bbb", lw=.6, ls=":")
ax[0].set_xlabel("t = log x (pointillés : contacts du départ, T₁)"); ax[0].set_ylabel("Q(t) = K_l/K_e")
ax[0].set_title("E240 — rapport des courants réduits, départ ON"); ax[0].legend(fontsize=8); ax[0].grid(alpha=.25)
Tg = TS[:3000]
for d, c in zip((.05, .1, .25), PAL[1:]):
    ax[1].loglog(Tg, 1 - np.exp(-2 * d * np.pi / Tg), color=c, lw=1.2, label=f"d = {d}")
ax[1].set_xlabel("T_e"); ax[1].set_ylabel("|Q(C₁)/Q(C₀) − 1|")
ax[1].set_title("Test C : variation entre deux contacts consécutifs (détecteur)"); ax[1].legend(fontsize=8); ax[1].grid(alpha=.25, which="both")
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e240_fig.{ext}"), dpi=120)
plt.close(fig)
save(OUT, "e240", L, dict(cases=len(rows), verdict="HARMONIC_CURRENT_IDENTITY=PROVED ; TWO_CONTACT_CURRENT_TRANSPORT=CIRCULAR (⟺ but) ; A=REFUTED (contre-modèle)"), T0)
