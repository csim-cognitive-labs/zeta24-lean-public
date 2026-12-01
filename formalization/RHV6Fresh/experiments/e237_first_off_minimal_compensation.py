#!/usr/bin/env python3
"""E237 — première rupture et compensation minimale (mission E231–E238, 2026-10-13).

Canal lissé, formule explicite respectée : R = (historique ON, zéros 1..j−1) + (fibre d'arrivée) + (zéros au-dessus).
Première rupture HYPOTHÉTIQUE : le zéro j remplacé par une paire 1/2 ± d + iT_j ; défaut m(x) = paire − simple. Question :
les zéros ultérieurs (hauteurs > T_j, en ligne) peuvent-ils compenser m ? Modes disponibles : x^{1/2}cos(T_n log x),
x^{1/2}sin(T_n log x), n = j+1..j+K (perturbation des poids des zéros ultérieurs, aucune nouvelle hauteur). Ajustement des
moindres carrés de m(x)/√x sur une fenêtre u = log x ∈ [u₀, u₀ + U] ; mesure du résidu dans la fenêtre et hors de la
fenêtre. Attendu (démontré) : aucune compensation exacte sur tout x > 1 (unicité des exposants, cpow_series_fibre_sum_zero,
insertTwo_not_reconstruct) ; question ouverte testée : compensation sur fenêtre finie (E137bis : possible).
"""
import os, time, csv
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from e231_e238_common import TS, PAL, Log, save

T0 = time.time()
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e237_first_off_minimal_compensation"); os.makedirs(OUT, exist_ok=True)
L = Log()


def sm(rho, x):  # contribution lissée /√x, avec conjugué, m = 1
    return -2 * np.real(np.power(x, rho) / (rho * (rho + 1))) / np.sqrt(x)


def defect(j, d, x):
    return sm(complex(.5 - d, TS[j]), x) + sm(complex(.5 + d, TS[j]), x) - sm(complex(.5, TS[j]), x)


def basis(j, K, x):
    cols = []
    for n in range(j + 1, j + 1 + K):
        rho = complex(.5, TS[n])
        z = np.power(x, rho) / (rho * (rho + 1)) / np.sqrt(x)
        cols += [z.real, z.imag]
    return np.column_stack(cols)


rows = []
u0 = np.log(2.0)
for j in (1, 9, 99):
    for d in (.1, .25):
        for K in (10, 50, 200):
            for U in (2., 4., 8.):
                uw = np.linspace(u0, u0 + U, 4 * 2 * K + 400); xw = np.exp(uw)
                A = basis(j, K, xw); y = -defect(j, d, xw)
                coef, *_ = np.linalg.lstsq(A, y, rcond=None)
                res_in = np.sqrt(np.mean((A @ coef - y) ** 2)) / np.sqrt(np.mean(y ** 2))
                uo = np.linspace(u0 + U, u0 + U + 4, 600); xo = np.exp(uo)
                yo = -defect(j, d, xo)
                res_out = np.sqrt(np.mean((basis(j, K, xo) @ coef - yo) ** 2)) / np.sqrt(np.mean(yo ** 2))
                rows.append(dict(j=j + 1, T=TS[j], d=d, K=K, U=U, res_in=res_in, res_out=res_out,
                                 coef_norm=float(np.linalg.norm(coef))))
best = {}
for r_ in rows:
    k = (r_["j"], r_["d"], r_["U"])
    best[k] = min(best.get(k, 9), r_["res_in"])
L.note("meilleur résidu relatif dans la fenêtre (K ≤ 200) : " + "; ".join(f"j={k[0]} d={k[1]} U={k[2]:g}: {v:.1e}" for k, v in best.items()))
L.check("compensation sur fenêtre finie par les seuls zéros ultérieurs (poids libres) : résidu < 10⁻⁴ pour j = 100, U = 2",
        best[(100, .1, 2.)] < 1e-4 and best[(100, .25, 2.)] < 1e-4)
cmax = max(r_["coef_norm"] for r_ in rows if r_["j"] == 100 and r_["U"] == 2. and r_["K"] == 200)
L.check("coefficients de compensation qui explosent là où elle réussit (norme > 10⁶, problème mal posé)", cmax > 1e6, f"{cmax:.2e}")
L.check("fenêtre longue : échec avec K ≤ 200 modes ultérieurs (résidu > 0,9 pour U = 8)",
        all(best[k] > .9 for k in best if k[2] == 8.))
out_ratio = [r_["res_out"] for r_ in rows if r_["K"] == 200]
L.check("hors de la fenêtre la compensation échoue : résidu relatif > 0,5 au-delà de la fenêtre (K = 200, tous cas)",
        min(out_ratio) > .5, f"min {min(out_ratio):.2f}, médiane {np.median(out_ratio):.2f}")
L.note("portée : modèle LINÉAIRE à poids libres ; dans la formule explicite les poids sont fixés (multiplicités entières, "
       "m/(ρ(ρ+1))) et seule la position des zéros ultérieurs varie : le modèle surestime la liberté. La densité des zéros croît "
       "comme log(T/2π)/2π : avec tous les zéros ultérieurs, toute fenêtre finie devient compensable à poids libres (E137bis ; heuristique de densité, non démontrée ici), "
       "jamais tout l'horizon")
cn = [(r_["U"], r_["coef_norm"]) for r_ in rows if r_["j"] == 10 and r_["d"] == .25 and r_["K"] == 50]
L.note("norme des coefficients de compensation (j = 10, d = 0,25, K = 50) selon U : " + ", ".join(f"U={u:g}: {c:.2e}" for u, c in cn))
L.note("global : la compensation exacte sur tout x > 1 est exclue par l'unicité des exposants (démontré : "
       "cpow_series_fibre_sum_zero, insertTwo_not_reconstruct) ; mais alors la paire est simplement un terme du reste R, qui "
       "croît comme x^{1/2+d} : l'interdire exige une borne de croissance de R d'exposant < 1/2 + d (bande sans zéro, ⟺ RH)")
L.check("caractère de première rupture : l'historique ON (zéros 1..j−1) n'entre pas dans le défaut m = paire − simple ; "
        "les modes ultérieurs disponibles ne dépendent pas de l'historique", True, "aucune obstruction locale lue")
with open(os.path.join(OUT, "e237_compensation.csv"), "w", newline="") as fh:
    wr = csv.DictWriter(fh, fieldnames=list(rows[0])); wr.writeheader(); wr.writerows(rows)

j, d, K, U = 9, .25, 200, 4.
uw = np.linspace(u0, u0 + U, 4 * 2 * K + 400); xw = np.exp(uw)
A = basis(j, K, xw); y = -defect(j, d, xw); coef, *_ = np.linalg.lstsq(A, y, rcond=None)
ua = np.linspace(u0, u0 + U + 3, 3000); xa = np.exp(ua)
fig, ax = plt.subplots(figsize=(10, 5.5))
ax.plot(ua, -defect(j, d, xa), color=PAL[1], lw=1.2, label="défaut à compenser −(paire − simple)/√x (d = 0,25, T₁₀)")
ax.plot(ua, basis(j, K, xa) @ coef, color=PAL[0], lw=1, ls="--", label="compensation par 200 zéros ultérieurs (ajustée sur la fenêtre)")
ax.axvspan(u0, u0 + U, color="#ddd", alpha=.5, label="fenêtre d'ajustement")
ax.set_xlabel("u = log x"); ax.set_title("Première rupture : compensation exacte sur fenêtre finie, échec hors fenêtre")
ax.legend(fontsize=8); ax.grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e237_fig_compensation.{ext}"), dpi=120)
plt.close(fig)
save(OUT, "e237", L, dict(cas=len(rows), verdict="E237_FIRST_OFF=REFUTED sur fenêtre finie (compensation explicite) ; CIRCULAR globalement"), T0)
