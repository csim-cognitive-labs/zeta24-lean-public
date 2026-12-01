#!/usr/bin/env python3
"""E234 — non-compensation par contrainte de grammaire (mission E231–E238, 2026-10-13).

Canal LISSÉ (le seul où une borne du complément est démontrée) : contribution −m x^ρ/(ρ(ρ+1)) (avec conjugué).
Première rupture modélisée : historique ON (zéros 1..j−1), le zéro j remplacé par une paire HYPOTHÉTIQUE 1/2 ± d + iT_j,
zéros au-dessus authentiques. Vecteur des deux écarts R = (ΔR(p,q), ΔR(q,r)), contribution de la paire B_d, complément
C_d = R − (historique) − B_d = queue Q_{T_j} requise. Ensemble admissible construit UNIQUEMENT depuis des théorèmes
démontrés (Lean, StageCell : tail_window_increment_bound) : C_auth = {|ΔQ| ≤ budget(T_j)(a + b)} sur chaque écart,
budget(H) = Σ_{|Im ρ| > H} m/(|ρ||ρ+1|). On teste si R − B_d ∉ C_auth pour d ≠ 0 : il suffit de comparer le déplacement
requis |ΔB_simple − ΔB_d| et la queue authentique numérique |ΔQ_vrai| à budget·(a + b).
budget(T_j) : 5000 zéros d'Odlyzko + queue au-delà par la densité de Riemann–von Mangoldt (estimation externe, Rosser 1941,
non compilée) ; ΔQ_vrai : somme tronquée à 5000 zéros (non certifiée). Canal de comptage : aucune borne compilée, C_auth = ℝ².
"""
import os, time, csv
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from e231_e238_common import TS, PAL, Log, primes_upto, smoothed_term, save

T0 = time.time()
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "e234_grammar_noncompensation"); os.makedirs(OUT, exist_ok=True)
L = Log()
P = primes_upto(2 * 10 ** 6).astype(float)
RHO = .5 + 1j * TS
w = 2.0 / (np.abs(RHO) * np.abs(RHO + 1))            # m = 1, avec conjugué
TN = TS[-1]
tail_est = (np.log(TN / (2 * np.pi)) + 1) / (np.pi * TN)   # ∫_{T_N}^∞ 2/T² · log(T/2π)/(2π) dT
L.note(f"queue du budget au-delà de T₅₀₀₀ = {TN:.1f} : {tail_est:.3e} (estimation externe)")


def budget(j):
    return float(np.sum(w[j + 1:]) + tail_est)


def inc_smoothed(rhos, ms, a, b):
    return sum(smoothed_term(z, b, m) - smoothed_term(z, a, m) for z, m in zip(rhos, ms))


rows = []
for j in (1, 99, 299, 999):
    B = budget(j)
    # queue authentique numérique au-dessus de T_j (5000 zéros) sur les écarts testés
    for i0 in (0, 3, 30, 300, 3000, 30000, 140000):
        p, q, r = P[i0], P[i0 + 1], P[i0 + 2]
        for (a, b, g) in ((p, q, 1), (q, r, 2)):
            Qv = float(np.sum(smoothed_term(RHO[j + 1:], b) - smoothed_term(RHO[j + 1:], a)))
            simple = inc_smoothed([RHO[j]], [1], a, b)
            for d in (.05, .1, .25, .4):
                pair = inc_smoothed([complex(.5 - d, TS[j]), complex(.5 + d, TS[j])], [1, 1], a, b)
                need = simple - pair         # déplacement requis de la queue pour restituer R
                rows.append(dict(j=j + 1, T=TS[j], d=d, p=p, gap=g, a=a, b=b, budget=B, bound=B * (a + b), Q_vrai=Qv,
                                 need=need, ratio_need=abs(need) / (B * (a + b)),
                                 ratio_total=(abs(Qv) + abs(need)) / (B * (a + b))))
rt = np.array([r_["ratio_total"] for r_ in rows]); rn = np.array([r_["ratio_need"] for r_ in rows])
L.check("R − B_d ∈ C_auth sur toutes les fenêtres : |ΔQ_vrai| + |déplacement requis| ≤ budget(T_j)(a + b)",
        np.all(rt <= 1), f"max {rt.max():.3e}, médiane {np.median(rt):.3e} ({len(rows)} cas)")
L.check("le déplacement requis est petit devant la marge démontrée (|ΔB_simple − ΔB_d| / budget(a+b) < 0,1 partout)",
        np.all(rn < .1), f"max {rn.max():.3e}")
for d in (.05, .1, .25, .4):
    sel = np.array([r_["d"] == d for r_ in rows])
    L.note(f"d = {d} : rapport (requis + vrai)/borne : médiane {np.median(rt[sel]):.3e}, max {rt[sel].max():.3e}")
L.check("contre-modèle de compensation : queue Q' = Q_vrai + déplacement requis, dans C_auth et restituant exactement R",
        np.all(rt <= 1), "aucun théorème démontré n'exclut Q'")
L.note("canal de comptage : aucune borne du complément n'est compilée (formule explicite de J absente) ; C_auth = ℝ², "
       "la non-compensation n'y est pas formulable")
L.note("lecture : C_auth construit depuis les bornes démontrées (exposant 1 de la queue) contient le complément de toute paire "
       "testée ; un C_auth excluant la paire exigerait une borne de la queue d'exposant < 1/2 + d (bande sans zéro)")
with open(os.path.join(OUT, "e234_windows.csv"), "w", newline="") as fh:
    wr = csv.DictWriter(fh, fieldnames=list(rows[0])); wr.writeheader(); wr.writerows(rows)

fig, ax = plt.subplots(figsize=(9, 5.5))
for d, c in zip((.05, .1, .25, .4), PAL):
    sel = [r_ for r_ in rows if r_["d"] == d and r_["j"] == 100]
    ax.loglog([r_["a"] for r_ in sel], [r_["ratio_need"] for r_ in sel], "o", color=c, ms=5, label=f"requis / borne, d = {d} (j = 100)")
sel = [r_ for r_ in rows if r_["d"] == .1 and r_["j"] == 100]
ax.loglog([r_["a"] for r_ in sel], [abs(r_["Q_vrai"]) / r_["bound"] for r_ in sel], "s", color=PAL[5], ms=5, label="|ΔQ_vrai| / borne")
ax.axhline(1, color="#222", lw=1, ls="--"); ax.text(2.2, 1.2, "frontière de C_auth (borne démontrée)")
ax.set_xlabel("p (début de l'écart)"); ax.set_ylabel("fraction de la borne démontrée budget(T_j)(a + b)")
ax.set_title("F — complément requis par la paire contre l'ensemble admissible démontré (canal lissé)")
ax.legend(fontsize=8); ax.grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e234_fig_F.{ext}"), dpi=120)
plt.close(fig)
save(OUT, "e234", L, dict(cas=len(rows), ratio_total_max=rt.max(),
                         verdict="E234_NONCOMPENSATION=REFUTED (C_auth démontré contient le complément ; contre-modèle)"), T0)
