#!/usr/bin/env python3
"""E210 — Structure logique d'un PREMIER événement de défaut (mission E208–E211, 2026-10-13).

Aucun zéro OFF synthétique n'est produit. On raisonne par contradiction : D(T) = 0 avant un premier niveau T*, et
ΔD(T*) > 0. Chaque conséquence est rapportée à son théorème Lean (axiomes standard) ou marquée NON DÉMONTRÉE :
  C1  une paire miroir OFF apparaît à la hauteur T* : membre bas et miroir haut, distincts, même hauteur, même multiplicité
      (`first_off_level_has_mirror_pair`, `first_regime_break_profile`, `zetaZeroMultiplicity_mirrorPoint`)
  C2  le saut OFF est PAIR : ΔD = 2·fibre_BASSE(T*) ≥ 2 (`offLine_fiber_contribution_even`, `zeroCountDeficit_eq`)
  C3  la fibre de T* contient aussi d'éventuels membres ON : fibre = fibre_ON + 2·fibre_BASSE (`fiberCount_eq_on_add_low_add_high`)
  C4  ΔN(T*) = fibre(T*) ≥ 2 sur le passage consécutif qui atteint T* (`passage_count_step_eq_fiber`, `two_le_fiberCount_of_low`)
  C5  ΔN₀(T*) = fibre_ON(T*) = multiplicité de ζ en 1/2 + iT*, lue par la fonction réelle (`passage_onCount_step_eq_fiber`,
      `onFiberCount_eq`) : un comptage ON de la fibre, pas un changement de signe
  C6  la variation de l'argument sur le rectangle [−1, 2] × [T_e, T_l] compte toute la fibre, miroir compris : elle est AVEUGLE
      au côté (`completedEntire_argument_principle`, `box_order_sum`) ; aucun théorème du dépôt ne borne S(T)
  C7  multiplicité : la paire n'est pas nécessairement simple ; un ON double à T* donnerait aussi ΔN = 2 avec ΔD = 0
      (`onLine_double_breaks_count_step`) : le pas de comptage ne distingue pas « paire OFF » de « ON double »
  C8  le dernier événement ON antérieur est le départ du passage : il monte, son miroir est annulé, son historique est ON
      (`first_regime_break_profile`, `canonical_vertical_of_history`)
  C9  tout passage sortant du membre bas garde la hauteur (`exists_fiberSuccessor`) ; la grille d'arrivée est translatée λ > 1
      (`radialFactor_gt_one_iff`), de `(1/2 − β)/(T² + 1/4) ≤ log λ ≤ (1/2 − β)/T²` (`arrival_contact_geometry`)
Numérique (mpmath) : S(T) observé et S(T) hypothétique sous un premier défaut (saut +2 sans changement de signe de Z) ;
enroulements de rectangles de droite [σ', 2] × [T_e, T_l] pour σ' → 1/2⁺ (lecture exacte de la ligne, `lineDefect_zero_of_right_boxes`) ;
diagramme de parité des fibres. Conclusion : aucune contradiction ne résulte des hypothèses connues.
"""
import os, json, csv, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e210_first_regime_change"); os.makedirs(OUT, exist_ok=True)
mp.mp.dps = 15; t0 = time.time()
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")); T = TS[:300]
G = np.load(os.path.join(HERE, "e208_on_regime_anchor", "e208_zgrid.npz")); tg, Zg, thg = G["t"], G["Z"], G["theta"]
Ng = np.searchsorted(T, tg, side="right"); Sg = Ng - thg / np.pi - 1.0

lines, checks = [], []
def P(s=""): lines.append(s); print(s)
def check(name, ok, detail=""):
    checks.append((name, bool(ok), detail)); P(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f" — {detail}" if detail else ""))
P("# E210 — structure logique d'un premier événement de défaut\n")

# ---------------------------------------------------------------- 1. table des conséquences (Lean)
P("## 1. Conséquences rigoureuses d'un premier défaut (chaque ligne : théorème Lean ou NON DÉMONTRÉE)")
table = [
 ("C1", "paire miroir OFF à T* : bas + haut, distincts, même hauteur, même multiplicité", "first_off_level_has_mirror_pair", "DÉMONTRÉ"),
 ("C2", "saut OFF pair : ΔD(T*) = 2·fibre_BASSE(T*) ≥ 2", "offLine_fiber_contribution_even, zeroCountDeficit_eq", "DÉMONTRÉ"),
 ("C3", "fibre(T*) = fibre_ON(T*) + 2·fibre_BASSE(T*)", "fiberCount_eq_on_add_low_add_high", "DÉMONTRÉ"),
 ("C4", "ΔN = fibre(T*) ≥ 2 au passage consécutif qui atteint T*", "passage_count_step_eq_fiber, two_le_fiberCount_of_low", "DÉMONTRÉ"),
 ("C5", "ΔN₀ = fibre_ON(T*) = multiplicité de ζ en 1/2 + iT* (lecture ponctuelle, pas un changement de signe)", "passage_onCount_step_eq_fiber, onFiberCount_eq", "DÉMONTRÉ"),
 ("C6", "variation d'argument sur [−1,2]×[T_e,T_l] = fibre entière, aveugle au côté ; S(T) non bornée dans le dépôt", "completedEntire_argument_principle, box_order_sum", "DÉMONTRÉ (aveugle)"),
 ("C7", "ON double et paire OFF donnent le même pas ΔN = 2 ; seule ΔD les sépare", "onLine_double_breaks_count_step, count_step_iff_on_unique_simple", "DÉMONTRÉ"),
 ("C8", "dernier ON antérieur = départ du passage : monte, miroir annulé, historique ON, D = 0 sous T*", "first_regime_break_profile", "DÉMONTRÉ"),
 ("C9", "passage sortant du bas à hauteur gardée ; λ > 1 encadré par (1/2−β)/(T²+1/4) et (1/2−β)/T²", "exists_fiberSuccessor, radialFactor_gt_one_iff, arrival_contact_geometry", "DÉMONTRÉ"),
 ("C10", "une loi indépendante du comptage ou de la structure analytique interdit la première apparition", "—", "NON DÉMONTRÉE"),
 ("C11", "ΔD(T_e, T*) = 0 ⟺ aucun membre hors ligne dans ]T_e, T*] (forme exacte de l'obligation)", "counting_increment_eq_iff_noOffInInterval", "DÉMONTRÉ (caractérisation)"),
 ("C12", "l'obligation ΔD = 0 sur tout passage d'historique ON est ÉQUIVALENTE à RH", "lineDefect_invariant_iff_riemannHypothesis", "DÉMONTRÉ (équivalence)"),
]
for c, s, th, st in table: P(f"- {c} [{st}] {s} — `{th}`")
with open(os.path.join(OUT, "e210_consequences.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["code", "consequence", "theoreme_lean", "statut"]); w.writerows(table)
check("Toutes les conséquences C1–C9, C11, C12 sont rapportées à un théorème Lean nommé ; C10 est la seule NON DÉMONTRÉE",
      sum(1 for *_, st in table if st.startswith("NON")) == 1)

# ---------------------------------------------------------------- 2. S(T) sous un premier défaut hypothétique
P("\n## 2. Argument S(T) : observé, et sous un premier défaut hypothétique (jamais un vrai zéro)")
# premier défaut hypothétique entre T_10 et T_11 : N saute de +2 à T* sans changement de signe de Z
Tstar = 0.5 * (T[9] + T[10])
S_hyp = Sg + 2.0 * (tg >= Tstar)
Sobs = float(np.max(np.abs(Sg[tg > 20]))); Shyp = float(np.max(np.abs(S_hyp[tg > 20])))
P(f"T* = {Tstar:.4f} (milieu de T₁₀, T₁₁) ; max |S| observé {Sobs:.3f} ; max |S| hypothétique {Shyp:.3f}")
P("Un saut +2 de N sans zéro ON rend |S| ≥ 2 au-delà de T* : incompatible avec les OBSERVATIONS (|S| < 3/2 sur la plage), mais")
P("aucun théorème du dépôt ni résultat inconditionnel connu ne borne S (S(T) = Ω(√(log T / log log T)), Selberg ; |S| > 1 déjà atteint).")
check("Le défaut hypothétique n'est exclu par aucune borne démontrée sur S (|S| < 3/2 est une observation)", Sobs < 1.5 and Shyp > 2.0,
      f"{Sobs:.3f} < 3/2 ; hypothétique {Shyp:.3f}")
# Turing : la méthode borne N par les points de Gram ; elle lit N, jamais N₀ : un saut +2 est accepté par Turing
P("Méthode de Turing (mpmath `nzeros`) : elle compte N(T) total ; elle accepterait un saut +2 ; elle ne lit pas la ligne.")

# ---------------------------------------------------------------- 3. rectangles de droite [σ', 2] × [T_e, T_l] : enroulement
P("\n## 3. Enroulement de ζ sur les rectangles de droite [σ', 2] × [T_e, T_l], σ' → 1/2⁺ (numérique)")
def winding(sa, sb, ta, tb, n=400):
    # variation d'argument de ζ le long du bord (orienté), en tours
    def seg(z0, z1):
        tot = 0.0; prev = complex(mp.zeta(z0))
        for k in range(1, n + 1):
            z = z0 + (z1 - z0) * k / n; cur = complex(mp.zeta(z))
            tot += np.angle(cur / prev); prev = cur
        return tot
    c = [complex(sa, ta), complex(sb, ta), complex(sb, tb), complex(sa, tb)]
    return (seg(c[0], c[1]) + seg(c[1], c[2]) + seg(c[2], c[3]) + seg(c[3], c[0])) / (2 * np.pi)
wrows = []
for n in range(0, 10):
    Te, Tl = float(T[n]), float(T[n + 1]); ta, tb = Te + 0.1, Tl + 0.1  # la fibre de T_l est à l'intérieur, celle de T_e exclue
    for sp in (0.75, 0.6, 0.55, 0.51):
        w = winding(sp, 2.0, ta, tb); wrows.append(dict(rang_l=n + 2, T_e=Te, T_l=Tl, sigma_p=sp, enroulement=w))
with open(os.path.join(OUT, "e210_rectangles_droite.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(wrows[0].keys())); w.writeheader(); w.writerows(wrows)
wmax = max(abs(r["enroulement"]) for r in wrows)
check("Enroulement nul (|w| < 0,05) sur 40 rectangles de droite σ' ∈ {0,75, 0,6, 0,55, 0,51}, passages vers les rangs 2–11",
      wmax < 0.05, f"max |w| = {wmax:.4f}")
P("Lecture : `lineDefect_zero_of_right_boxes` — des rectangles de droite d'enroulement nul pour σ' → 1/2⁺ donnent ΔD = 0 ;")
P("la valeur certifiée de ces enroulements à TOUTE hauteur est exactement l'absence de membre haut : c'est l'obligation, pas une dérivation.")
# rectangle entier [−1, 2] : compte la fibre, aveugle au côté
w_full = winding(-1.0, 2.0, float(T[0]) + 0.1, float(T[1]) + 0.1)
check("Rectangle entier [−1, 2] × ]T₁, T₂] : enroulement 1 (fibre de T₂ ; il compterait 2 pour une paire : aveugle au côté)",
      abs(w_full - 1.0) < 0.05, f"{w_full:.4f}")

# ---------------------------------------------------------------- 4. parité des fibres : ce que le pas de comptage distingue
P("\n## 4. Parité des fibres : compositions possibles d'une fibre et leurs pas (ΔN, ΔN₀, ΔD)")
compos = [("ON simple", 1, 1, 0), ("ON double", 2, 2, 0), ("paire OFF simple", 2, 0, 2), ("paire OFF + ON simple", 3, 1, 2),
          ("paire OFF double", 4, 0, 4), ("deux paires OFF", 4, 0, 4), ("ON triple", 3, 3, 0)]
for name, dN, dN0, dD in compos: P(f"- {name} : ΔN = {dN}, ΔN₀ = {dN0}, ΔD = {dD}")
check("ΔD est pair dans toutes les compositions (parité démontrée) et ΔN seul ne sépare pas « ON double » de « paire OFF »",
      all(d % 2 == 0 for *_, d in compos) and compos[1][1] == compos[2][1])
P("\n## 5. Conclusion")
P("Aucune contradiction ne résulte des hypothèses connues : toutes les conséquences C1–C9 sont vraies pour la paire hypothétique,")
P("C10 n'est portée par aucun théorème. La propriété manquante est une loi qui lit N₀ (la ligne) et non N (le rectangle) :")
P("exactement `CountingExtension` / `ΔD = 0`, équivalente à RH une fois quantifiée (`lineDefect_invariant_iff_riemannHypothesis`).")

def save(fig, name):
    fig.savefig(os.path.join(OUT, name + ".png"), dpi=150, bbox_inches="tight"); fig.savefig(os.path.join(OUT, name + ".svg"), bbox_inches="tight"); plt.close(fig)
fig, axes = plt.subplots(1, 2, figsize=(14, 4.5))
ax = axes[0]; ax.plot(tg, Sg, lw=0.6, label="S(T) observé"); ax.plot(tg, S_hyp, lw=0.6, color="#d62728", alpha=0.7, label="S(T) sous un premier défaut hypothétique en T*")
ax.axvline(Tstar, color="#d62728", ls=":"); ax.axhline(0, color="k", lw=0.5); ax.legend(fontsize=8); ax.set_xlabel("T"); ax.grid(alpha=0.3)
ax.set_title("S(T) : un premier défaut = saut +2 sans changement de signe de Z")
ax = axes[1]; m = (tg > Tstar - 8) & (tg < Tstar + 8); ax.plot(tg[m], Sg[m], lw=1, label="observé"); ax.plot(tg[m], S_hyp[m], lw=1, color="#d62728", label="hypothétique")
ax.axvline(Tstar, color="#d62728", ls=":"); ax.axhline(0, color="k", lw=0.5); ax.legend(fontsize=8); ax.grid(alpha=0.3); ax.set_title(f"gros plan autour de T* = {Tstar:.2f}")
fig.suptitle("E210 — Figure A : argument S(T) et premier défaut hypothétique (aucune borne démontrée ne l'exclut)")
save(fig, "e210_figA_argument_premier_defaut")
fig, axes = plt.subplots(1, 2, figsize=(14, 4.5))
ax = axes[0]
for sp, col in zip((0.75, 0.6, 0.55, 0.51), ("#1f77b4", "#ff7f0e", "#2ca02c", "#d62728")):
    ax.plot([r["rang_l"] for r in wrows if r["sigma_p"] == sp], [r["enroulement"] for r in wrows if r["sigma_p"] == sp], "o-", ms=4, color=col, label=f"σ' = {sp}")
ax.axhline(0, color="k", lw=0.5); ax.set_ylim(-0.2, 1.2); ax.legend(fontsize=8); ax.set_xlabel("rang d'arrivée"); ax.set_title("enroulement des rectangles de droite [σ', 2] × ]T_e, T_l] : 0 (aucun membre haut)"); ax.grid(alpha=0.3)
ax = axes[1]; names = [c[0] for c in compos]; x = np.arange(len(compos))
ax.bar(x - 0.25, [c[1] for c in compos], 0.25, label="ΔN"); ax.bar(x, [c[2] for c in compos], 0.25, label="ΔN₀"); ax.bar(x + 0.25, [c[3] for c in compos], 0.25, label="ΔD")
ax.set_xticks(x); ax.set_xticklabels(names, rotation=25, fontsize=7, ha="right"); ax.legend(fontsize=8); ax.set_title("parité des fibres : ΔD toujours pair ; ΔN ne sépare pas ON double / paire OFF"); ax.grid(alpha=0.3, axis="y")
fig.suptitle("E210 — Figure B : lecture de la ligne par les rectangles de droite ; compositions de fibre")
save(fig, "e210_figB_rectangles_parite")

json.dump(dict(Tstar=float(Tstar), max_abs_S_obs=Sobs, max_abs_S_hyp=Shyp, winding_max_abs=wmax, winding_full_T2=w_full,
               non_demontree=["C10"], runtime_s=time.time() - t0), open(os.path.join(OUT, "e210_metrics.json"), "w"), indent=1)
npass = sum(1 for _, ok, _ in checks if ok)
P(f"\nRÉSULTAT : {npass} PASS, {len(checks) - npass} FAIL ; durée {time.time() - t0:.0f} s")
open(os.path.join(OUT, "e210_output.md"), "w").write("\n".join(lines) + "\n")
