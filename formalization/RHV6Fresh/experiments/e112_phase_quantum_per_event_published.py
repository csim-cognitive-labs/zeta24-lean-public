#!/usr/bin/env python3
"""
E112 — quantum de phase par événement : la progression analytique continue ΔΘ_n = T·log(p_{n+1}/p_n)
possède-t-elle une borne inférieure positive structurelle ? (auteur, 2026-09-28, audit de 237c075c :
« quelle quantité de mouvement analytique un nouvel événement zéro exige-t-il ? si cette quantité a une
borne positive structurelle, la contraction de l'écart logarithmique force T à croître »).

Objet mesuré (compilé, `phase_increment_eq_pi_span`, Terminal/MirrorFrequency.lean) :
    ΔΘ_n(z) = π·towerPosition z p_{n+1} − π·towerPosition z p_n = T(z)·log(p_{n+1}/p_n) = π·TowerPrimeGapSpan z n.
C'est le mouvement analytique CONTINU de l'événement « p_n → p_{n+1} » à la hauteur T — jamais un
compteur d'anneaux (E111 a réfuté « événement ⟹ anneau »). Il est strictement positif (théorème :
`thm_primeGapLogRatio_pos`, T > 0) : la question n'est pas « > 0 ? » mais « ≥ c > 0 uniforme ? ».

Convention E085/E111 : l'événement ON de rang j (hauteur T_j, j-ième zéro d'Odlyzko) réalise l'arête
Occ(Z_j) = p_{j−1} → p_min(Z_j) = p_j (p_0 = 2). Aucun zéro OFF : côté miroir, formule exacte évaluée à
la MÊME hauteur T_j (la phase ΔΘ est aveugle à β, théorème `mirror_phase_increment_eq`).
Statut : VÉRIFICATION indicative ; ne réfute ni ne clôt aucun maître.
"""
import math, os

HERE = os.path.dirname(os.path.abspath(__file__))
D300 = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
D5000 = os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")
OUT = os.path.join(HERE, "e112_phase_quantum_per_event_published_output.md")
pub = [float(l) for l in open(D300) if l.strip()]
assert len(pub) == 300
pub5k = [float(l) for l in open(D5000) if l.strip()]
assert len(pub5k) >= 5000
pub5k = pub5k[:5000]

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)
assert len(PR) > 5002

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

def dtheta(T, a, b): return T * math.log(b / a)

P("# E112 — quantum de phase par événement : ΔΘ_n = T·log(p_{n+1}/p_n) a-t-elle une borne inférieure "
  "positive ? (Odlyzko zeros1, 300 hauteurs publiées ; supplément de tendance sur 5000)")
P()
P("Objet : ΔΘ_j = T_j·log(p_j/p_{j−1}) = π·TowerPrimeGapSpan (compilé, `phase_increment_eq_pi_span`), "
  "mouvement analytique continu de l'événement ON de rang j. Théorème : ΔΘ_j > 0 toujours. "
  "Question : existe-t-il c > 0 avec ΔΘ_j ≥ c pour tout j ?")
P()

# ---------- A. ΔΘ sur les 300 événements ON ----------
P("## A. La progression de phase des 300 événements ON réels")
P()
dt = [dtheta(pub[j - 1], PR[j - 1], PR[j]) for j in range(1, 301)]
gaps = [PR[j] - PR[j - 1] for j in range(1, 301)]
P(f"- ΔΘ_j > 0 : {sum(1 for d in dt if d > 0)}/300 (théorème, contrôle)")
P(f"- min ΔΘ_j : {min(dt):.4f} rad (rang {dt.index(min(dt))+1}, arête {PR[dt.index(min(dt))]}→{PR[dt.index(min(dt))+1]}, "
  f"T = {pub[dt.index(min(dt))]:.3f}) ; max ΔΘ_j : {max(dt):.4f} rad (rang {dt.index(max(dt))+1})")
P(f"- ΔΘ_j < π (moins d'un anneau, cohérent E111) : {sum(1 for d in dt if d < math.pi)}/300 ; "
  f"ΔΘ_j < π/2 : {sum(1 for d in dt if d < math.pi/2)}/300 ; ΔΘ_j < 1 : {sum(1 for d in dt if d < 1)}/300")
P()
P("| bloc | min ΔΘ | moyenne ΔΘ | max ΔΘ | min sur arêtes g=2 | moyenne T·g/p (modèle) |")
P("|---|---|---|---|---|---|")
for a in range(0, 300, 50):
    blk = dt[a:a+50]
    tw = [dt[i] for i in range(a, a+50) if gaps[i] == 2]
    mdl = [pub[i] * gaps[i] / PR[i] for i in range(a, a+50)]
    P(f"| Z{a+1}..Z{a+50} | {min(blk):.4f} | {sum(blk)/50:.4f} | {max(blk):.4f} | "
      f"{(f'{min(tw):.4f}' if tw else '—')} | {sum(mdl)/50:.4f} |")
P()
P("Lecture : le minimum ET la moyenne par bloc DÉCROISSENT avec le rang. Le mouvement analytique par "
  "événement n'est pas borné inférieurement par une constante visible : il s'affaiblit. "
  "Heuristique (citée, non prouvée, hors code) : T_n ~ 2πn/log n (Riemann–von Mangoldt) et "
  "log(p_{n+1}/p_n) ~ g_n/(n log n) (PNT), donc ΔΘ_n ~ 2π·g_n/log²n → 0, même en moyenne (g_n ~ log n).")
P()

# ---------- B. Test de quantum : un c fixé sur le premier bloc est-il tenu ensuite ? ----------
P("## B. Test de quantum : le minimum du premier bloc est-il respecté par les blocs suivants ?")
P()
c50 = min(dt[:50])
P(f"- c := min ΔΘ sur Z1..Z50 = {c50:.4f} rad")
for a in range(50, 300, 50):
    viol = sum(1 for d in dt[a:a+50] if d < c50)
    P(f"- Z{a+1}..Z{a+50} : ΔΘ_j < c dans {viol}/50 événements ON")
P(f"- total Z51..Z300 : {sum(1 for d in dt[50:] if d < c50)}/250 événements ON sous le quantum du premier bloc")
P()
P("Lecture : tout c > 0 calibré sur les premiers événements ON est violé par des événements ON ultérieurs. "
  "« L'événement zéro exige ΔΘ ≥ c » exclurait donc des zéros SUR LA LIGNE ; ce n'est pas une loi ON.")
P()

# ---------- C. Supplément 5000 : tendance ----------
P("## C. Supplément de tendance : 5000 hauteurs publiées (même convention)")
P()
dt5 = [dtheta(pub5k[j - 1], PR[j - 1], PR[j]) for j in range(1, 5001)]
g5 = [PR[j] - PR[j - 1] for j in range(1, 5001)]
P("| bloc | min ΔΘ | moyenne ΔΘ | ΔΘ < 1 | ΔΘ < 0,5 | min sur g=2 | 2π·moy(g)/log²(n_milieu) (heuristique) |")
P("|---|---|---|---|---|---|---|")
for a in range(0, 5000, 500):
    blk = dt5[a:a+500]; tw = [dt5[i] for i in range(a, a+500) if g5[i] == 2]
    nmid = a + 250; heur = 2 * math.pi * (sum(g5[a:a+500]) / 500) / math.log(nmid) ** 2
    P(f"| {a+1}..{a+500} | {min(blk):.4f} | {sum(blk)/500:.4f} | {sum(1 for d in blk if d < 1)}/500 | "
      f"{sum(1 for d in blk if d < 0.5)}/500 | {(f'{min(tw):.4f}' if tw else '—')} | {heur:.4f} |")
P()
P(f"- min global sur 5000 : {min(dt5):.4f} rad (rang {dt5.index(min(dt5))+1}) ; "
  f"nombre d'événements ON avec ΔΘ < min(Z1..Z300) = {min(dt):.4f} : {sum(1 for d in dt5 if d < min(dt))}/5000")
P()

# ---------- D. Le miroir OFF à la même hauteur ----------
P("## D. Le quantum, s'il existait, discrimine-t-il la paire miroir OFF (même T, deux arêtes consécutives) ?")
P()
P("Paire consécutive : z (hauteur T_j) réalise p_{j−1}→p_j ; z* (MÊME T_j, β-aveugle par théorème) "
  "réalise p_j→p_{j+1}. Quantum c := min ΔΘ ON sur les 300 (le plus exigeant compatible avec la ligne).")
cstar = min(dt)
dt_star = [dtheta(pub[j - 1], PR[j], PR[j + 1]) for j in range(1, 301)]
okboth = sum(1 for j in range(300) if dt[j] >= cstar and dt_star[j] >= cstar)
P(f"- z ET z* satisfont ΔΘ ≥ c* = {cstar:.4f} à la même hauteur : {okboth}/300")
P(f"- ΔΘ(z*) < ΔΘ(z) (second événement moins de mouvement que le premier, même T) : "
  f"{sum(1 for j in range(300) if dt_star[j] < dt[j])}/300 ; > : {sum(1 for j in range(300) if dt_star[j] > dt[j])}/300 ; "
  f"= : {sum(1 for j in range(300) if dt_star[j] == dt[j])}/300 — c'est le signe de g_{{j+1}} − g_j, rien d'autre")
P(f"- T minimal qui satisferait les DEUX quanta : max(c*/log(p_j/p_{{j−1}}), c*/log(p_{{j+1}}/p_j)) ≤ T_j dans "
  f"{sum(1 for j in range(300) if max(cstar/math.log(PR[j]/PR[j-1]), cstar/math.log(PR[j+1]/PR[j])) <= pub[j-1])}/300")
P()
P("Lecture : une borne inférieure uniforme ΔΘ ≥ c est une condition sur T·log(ratio) SEUL ; à T donné, "
  "elle est satisfaite par les deux membres dès que T ≥ c/log(ratio) (pure inégalité réelle, "
  "`quantum_pair_satisfiable_at_same_height`). Elle force T ≥ c/log(p_{n+1}/p_n) → ∞ EN MOYENNE, jamais "
  "T_E < T_L sur un passage : la croissance stricte par événement (`PHeightProgression` ⟺ RH) n'en découle pas.")
P()

# ---------- E. Verdict ----------
P("## E. Verdict")
P()
P(f"RÉFUTÉ : « l'événement zéro exige une progression de phase ≥ c > 0 structurelle » — le minimum ON "
  f"décroît par bloc ({', '.join(f'{min(dt[a:a+50]):.3f}' for a in range(0,300,50))} sur 300 ; "
  f"{', '.join(f'{min(dt5[a:a+1000]):.3f}' for a in range(0,5000,1000))} par millier sur 5000), tout quantum "
  f"calibré sur un préfixe est violé ensuite par des zéros ON ; tendance ~2π·g_n/log²n → 0 (heuristique citée).")
P("BORNÉ : ΔΘ_n > 0 toujours (théorème) ; ΔΘ_n < T·log 2 (Bertrand, à compiler) ; le quantum, même admis, "
  "est β-aveugle et satisfait par les deux membres miroir à la même hauteur (D).")
P("NON DÉMONTRÉ (inchangé) : « progression continue > 0 ⟹ T progresse ».")
P("SÉLECTIONS : Terminal/MirrorFrequency.lean (`phase_increment_eq_pi_span`), base TowerPrimeGapSpan.lean, "
  "E085/E111 (cités, non rejoués). RH_FOUND=FALSE.")

open(OUT, "w").write("\n".join(out) + "\n")
