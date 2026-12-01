#!/usr/bin/env python3
"""E233 — six battements et contrainte collective (mission E231–E238, 2026-10-13).

Quatre contributions u_k(x) = x^{ρ_k}/ρ_k (a ON à T_{j−1}, paire HYPOTHÉTIQUE e, l = 1/2 ∓ d + iT_j, b ON à T_{j+1}).
|S|² = Σ|u_k|² + 2 Σ_{i<k} Re(u_i ū_k) : six battements, fréquence T_i − T_k, exposant β_i + β_k, amplitude
1/(|ρ_i||ρ_k|), phase arg ρ_k − arg ρ_i. Vérifié : identité de décomposition ; battement e–l d'exposant 1 pour toute d
(Lean : mirror_beat_modulus) ; somme des modules 2√x cosh(d log x) (pair_modulus_sum) ; parité exacte E(d) = E(−d) (échange
e ↔ l) ; écart à la configuration double d'ordre d² ; quatre contrôles (ON, paire, paire + compensation libre, paire +
complément authentique). Le dernier n'est PAS vérifié : aucune borne rigoureuse du complément dans le canal brut.
NB : énergie quadratique ≠ formule explicite (linéaire) ; aucune loi de conservation des battements n'est supposée.
"""
import os, time, csv
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from e231_e238_common import TS, PAL, Log, primes_upto, vonmangoldt_upto, save

T0 = time.time()
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e233_six_beats_closure"); os.makedirs(OUT, exist_ok=True)
L = Log()
P = primes_upto(10 ** 6).astype(float)
NAMES = ["a", "e", "l", "b"]


def window(j, d):
    return [complex(.5, TS[j - 1]), complex(.5 - d, TS[j]), complex(.5 + d, TS[j]), complex(.5, TS[j + 1])]


def terms(rhos, x):
    return [np.power(x, r) / r for r in rhos]


rows = []
dec_err = 0.0; beat_err = 0.0; mod_err = 0.0; even_err = 0.0
ratios = []
for j in (1, 2, 99, 299):
    for d in (.05, .1, .25, .4):
        rh = window(j, d); rh_m = window(j, -d)
        for i0 in (0, 3, 100, 1000, 30000):
            p, q, r = P[i0], P[i0 + 1], P[i0 + 2]
            xs = np.linspace(p, r, 400)
            u = terms(rh, xs); S = sum(u)
            E = np.abs(S) ** 2
            diag = sum(np.abs(v) ** 2 for v in u)
            cross = {}
            for a_ in range(4):
                for b_ in range(a_ + 1, 4):
                    cross[NAMES[a_] + "–" + NAMES[b_]] = 2 * np.real(u[a_] * np.conj(u[b_]))
            dec_err = max(dec_err, np.max(np.abs(E - diag - sum(cross.values())) / E))
            # battement miroir e–l : |x^ρe||x^ρl| = x
            beat_err = max(beat_err, np.max(np.abs(np.abs(np.power(xs, rh[1])) * np.abs(np.power(xs, rh[2])) / xs - 1)))
            mod_err = max(mod_err, np.max(np.abs((np.abs(np.power(xs, rh[1])) + np.abs(np.power(xs, rh[2])))
                                                  / (2 * np.sqrt(xs) * np.cosh(d * np.log(xs))) - 1)))
            Em = np.abs(sum(terms(rh_m, xs))) ** 2
            even_err = max(even_err, np.max(np.abs(E - Em) / E))
            # configuration double (d = 0, multiplicité 2) : écart d'ordre d²
            rh0 = window(j, 0.0)
            E0 = np.abs(sum(terms(rh0, xs))) ** 2
            if d == .05:
                E1s = np.abs(sum(terms(window(j, .005), xs))) ** 2
                E2s = np.abs(sum(terms(window(j, .01), xs))) ** 2
                dE1 = np.max(np.abs(E1s - E0)); dE2 = np.max(np.abs(E2s - E0))
                if dE1 > 0:
                    ratios.append(dE2 / dE1)
            for k_, c in cross.items():
                ia, ib = NAMES.index(k_[0]), NAMES.index(k_[2])
                rows.append(dict(j=j, d=d, p=p, beat=k_, freq=abs(rh[ia].imag - rh[ib].imag), expo=rh[ia].real + rh[ib].real,
                                 amp=1 / (abs(rh[ia]) * abs(rh[ib])), phase=np.angle(rh[ib]) - np.angle(rh[ia]),
                                 var_gap1=c[np.argmin(np.abs(xs - q))] - c[0], var_gap2=c[-1] - c[np.argmin(np.abs(xs - q))],
                                 sign_changes=int(np.sum(np.diff(np.sign(c)) != 0))))
L.check("décomposition |S|² = Σ|u_k|² + six battements (identité, précision machine)", dec_err < 1e-9, f"{dec_err:.1e}")
L.check("battement miroir e–l : ‖x^{ρ_e}‖‖x^{ρ_l}‖ = x pour toute d (mirror_beat_modulus)", beat_err < 1e-12, f"{beat_err:.1e}")
L.check("somme des modules de la paire = 2√x cosh(d log x) (pair_modulus_sum)", mod_err < 1e-12, f"{mod_err:.1e}")
L.check("énergie paire en la profondeur : E(d) = E(−d) (échange e ↔ l)", even_err < 1e-10, f"{even_err:.1e}")
L.check("écart à la configuration double d'ordre d² : ΔE(0,01)/ΔE(0,005) ∈ [3,5 ; 4,5]",
        3.5 < np.median(ratios) < 4.5, f"médiane {np.median(ratios):.3f}")
el = [r_ for r_ in rows if r_["beat"] == "e–l"]
L.check("battement e–l : fréquence nulle, exposant 1, pour toute profondeur (aucune lecture radiale)",
        all(abs(r_["freq"]) < 1e-12 and abs(r_["expo"] - 1) < 1e-12 for r_ in el))
sc = np.array([r_["sign_changes"] for r_ in rows if r_["beat"] != "e–l"])
L.note(f"battements de fréquence non nulle : changements de signe sur une fenêtre de deux écarts : médiane {np.median(sc):.0f}, max {sc.max()} ; le signe sur la fenêtre est celui de la phase de départ (fonction de T, pas de d)")
# élimination : aucune combinaison linéaire des six battements n'élimine les termes ON en ne gardant que d
# test numérique : la matrice des six battements (colonnes) aux abscisses de la fenêtre a un rang plein ; la dépendance en d
# entre par les amplitudes cosh et les phases arg ρ, toutes paires en d ⟹ toute combinaison est paire en d
j, d = 2, .1
p, q, r = P[100], P[101], P[102]
xs = np.linspace(p, r, 200)
u = terms(window(j, d), xs)
Mx = np.column_stack([2 * np.real(u[a_] * np.conj(u[b_])) for a_ in range(4) for b_ in range(a_ + 1, 4)])
rk = np.linalg.matrix_rank(Mx / np.abs(Mx).max(axis=0), tol=1e-10)
L.note(f"rang de la matrice des six battements sur [p, r] (p = {int(p)}) : {rk} (sur 6 ; e–l constant à x près)")
# quatre contrôles sur les deux écarts, canal de Chebyshev (incrément −2Re((b^ρ − a^ρ)/ρ))
LAM = vonmangoldt_upto(10 ** 6); CL = np.cumsum(LAM)
def psi0(x): x = int(x); return CL[x] - LAM[x] / 2
def inc(rh, a, b): return sum(-2 * np.real((b ** z - a ** z) / z) for z in rh)
ctrl = []
for i0 in (3, 100, 1000):
    p, q, r = P[i0], P[i0 + 1], P[i0 + 2]
    req = np.array([psi0(q) - psi0(p) - (q - p), psi0(r) - psi0(q) - (r - q)])
    on = np.array([inc([complex(.5, TS[1])], p, q), inc([complex(.5, TS[1])], q, r)])
    pair = np.array([inc([complex(.4, TS[1]), complex(.6, TS[1])], p, q), inc([complex(.4, TS[1]), complex(.6, TS[1])], q, r)])
    free = req - pair            # complément libre : restitue exactement
    ctrl.append(dict(p=p, req1=req[0], req2=req[1], on1=on[0], on2=on[1], pair1=pair[0], pair2=pair[1],
                     free1=free[0], free2=free[1]))
L.check("contrôle « paire + compensation libre » : restitution exacte des deux écarts (par construction)",
        all(abs(c["free1"] + c["pair1"] - c["req1"]) < 1e-9 for c in ctrl))
L.note("contrôle « paire + complément authentique » : NON VÉRIFIÉ — le complément des autres Tours n'est ni calculé "
       "exactement (somme infinie) ni borné rigoureusement dans le canal brut (aucune borne compilée ; seule la borne linéaire "
       "lissée existe) ; aucune conclusion n'est tirée de ce cas")
with open(os.path.join(OUT, "e233_beats.csv"), "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
with open(os.path.join(OUT, "e233_controls.csv"), "w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=list(ctrl[0])); w.writeheader(); w.writerows(ctrl)

# figures A et B
fig, ax = plt.subplots(1, 2, figsize=(14, 5))
xs = np.exp(np.linspace(np.log(2), np.log(60), 3000))
for k_, (z, c) in enumerate(zip(window(2, .1), PAL)):
    w_ = np.power(xs, z) / z / np.sqrt(xs)
    ax[0].plot(w_.real, w_.imag, color=c, lw=1, label=f"{NAMES[k_]} : β = {z.real:.2f}, T = {z.imag:.2f}")
ax[0].plot([0], [0], "k+", ms=10)
ax[0].set_aspect("equal"); ax[0].set_title("A — fenêtre de quatre Tours (x^ρ/(ρ√x), x ∈ [2, 60], paire d = 0,1 hypothétique)")
ax[0].legend(fontsize=7); ax[0].grid(alpha=.25)
xs = np.linspace(2, 60, 3000)
u = terms(window(2, .1), xs)
k_ = 0
for a_ in range(4):
    for b_ in range(a_ + 1, 4):
        ax[1].plot(xs, 2 * np.real(u[a_] * np.conj(u[b_])) / xs, color=PAL[k_], lw=1, label=f"{NAMES[a_]}–{NAMES[b_]}")
        k_ += 1
for v in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59):
    ax[1].axvline(v, color="#bbb", lw=.5)
ax[1].set_xlabel("x"); ax[1].set_ylabel("2Re(u_i ū_k)/x"); ax[1].set_title("B — six battements (e–l constant : exposant 1, fréquence 0)")
ax[1].legend(fontsize=7, ncol=2); ax[1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e233_fig_A_B.{ext}"), dpi=120)
plt.close(fig)
save(OUT, "e233", L, dict(battements=len(rows), rang=int(rk),
                         verdict="E233_BEATS_CLOSURE=DIAGNOSTIC (identités ; toute dépendance en d est paire ; complément authentique non borné)"), T0)
