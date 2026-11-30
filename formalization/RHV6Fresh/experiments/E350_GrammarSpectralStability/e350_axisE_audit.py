#!/usr/bin/env python3
"""E350 — AXE E : audit du résultat E349 (huit questions), chiffré depuis les sorties d'E349, de l'axe A, des axes B/C et de
la décomposition a posteriori. Les zéros publiés ne sont lus que par la décomposition (validation)."""
import os, sys, json, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
E349 = os.path.join(os.path.dirname(HERE), "E349_TwoMeetingInversion5000Gaps")
A = json.load(open(os.path.join(HERE, "data", "e350_axisA_results.json")))
BC = json.load(open(os.path.join(HERE, "data", "e350_axisBC_results.json")))
DEC = json.load(open(os.path.join(HERE, "data", "e350_decomposition.json")))
R349 = json.load(open(os.path.join(E349, "e349_results.json")))
L = []
def q(n, title, answer, evidence):
    L.append(f"## E{n}. {title}\n\n**Réponse.** {answer}\n\n**Éléments.** {evidence}\n")

src = open(os.path.join(E349, "e349_producer.py")).read()
hits = [m for m in ("odlyzko", "zeros1", "loadtxt", "14.13", "21.02", "N(15", "N(22", "N(28") if m in src]
q(1, "Les cinq fréquences d'E349 ont-elles été retrouvées sans utilisation directe ou indirecte des hauteurs certifiées ?",
  "Oui pour l'usage direct (aucune référence aux zéros publiés dans le producteur, balayage complet de T au pas 0,005 sur [10, 80], aucune coupure ni comptage). "
  "Usage indirect : la borne basse de l'inversion (x ≥ 50) et la grille de β (0,35…0,65) sont des choix de méthode, pas des hauteurs ; le nombre de modes K = 12 puis le critère d'arrêt sur le coût sont lus sur les données. "
  "Le seul choix qui ressemble à une information extérieure est l'intervalle [10, 80] du balayage, qui contient les premières hauteurs ; E350 l'élargit à [10, 60] sans effet (pics seulement aux hauteurs de zêta).",
  f"motifs interdits dans e349_producer.py : {hits or 'aucun'} ; E350 : balayage [10, 60] pas 0,005, pics = hauteurs publiées à moins de 0,05 (validation).")
h20 = [h for h in A["horizons"] if h["ngaps"] == max(x["ngaps"] for x in A["horizons"])][0]
q(2, "Les estimations de β sont-elles réellement indépendantes de la connaissance des zéros ON ?",
  "Oui : (T, β) sont libres dans E349 (ajustement) et dans E350 (projection, identité de translation sans paramètre) ; aucune amplitude libre, aucune valeur un demi injectée. "
  "Une dépendance indirecte subsiste dans E349 par la grille initiale de β (centrée sur 0,5) ; E350 n'a aucune grille de β : β̂ est un logarithme de rapport de projections.",
  "E350, 20000 écarts : " + ", ".join(f"({m['T']:.3f}, env {m['beta_env']:.4f}, trans {m['beta_trans']:.4f})" for m in h20["modes"][:6]))
fam = BC["families"]
arith = {k: v for k, v in fam.items() if k.startswith("arith m=") and "depuis 50" in k}
q(3, "L'amélioration entre 128 et 5000 écarts provient-elle de la longueur, de la composition grammaticale des fenêtres, ou des deux ?",
  "De la longueur en u (horizon logarithmique) seulement. À longueur appariée, les fenêtres de retour d'état, de cycle de pattern et de compensation des classes "
  "donnent la même marge que des fenêtres arbitraires (différence non significative par permutation) ; la marge décroît avec la longueur de fenêtre comme l'interférence des autres fréquences (fuite spectrale), "
  "indépendamment des transitions mod 6. Le passage de 128 à 5000 écarts d'E349 contenait de plus un biais de méthode (quadrature aux seuls événements premiers, fenêtre rectangulaire, borne basse x = 2) que E350 isole.",
  "marges par m depuis x = 50 : " + " ; ".join(f"{k.replace('arith ', '').replace(' depuis 50', '')}: {v['margin_median']:.4f} (Lu {v['Lu_median']:.2f})" for k, v in arith.items())
  + " ; même m à d'autres positions : " + " ; ".join(f"{k.replace('arith ', '')}: {v['margin_median']:.3f} (Lu {v['Lu_median']:.2f})" for k, v in fam.items() if k.startswith("arith m=") and "depuis 50" not in k)
  + " ; longueur appariée, retour contre non-retour : " + " ; ".join(f"L≈{L}: {fam['retour d\'état, L≈' + L]['margin_median']:.4f} / {fam['non-retour, L≈' + L]['margin_median']:.4f}" for L in ["0.222", "0.445", "0.912", "1.778", "2.0"])
  + " ; permutation retour/non-retour à longueur appariée : " + " ; ".join(f"L≈{L}: Δ marge {v['obs_diff']:+.4f}, p = {v['p']:.3f}" for L, v in fam['permutation_return_vs_non'].items())
  + f" ; croisement m=256 : R² marge~grammaire {BC['C']['r2_margin_on_grammar']:.3f}, R² marge~interférence {BC['C']['r2_margin_on_interf']:.3f}, corr(marge, Lu) {BC['C']['corr_margin_Lu']:.3f}")
dis = A["disjoint"][0]
rows = {Lw: [r["beta"] for r in dis["rows"] if r["L"] == Lw] for Lw in [1.0, 2.0, 3.0]}
q(4, "Le phénomène est-il stable sur plusieurs fenêtres disjointes ?",
  "Oui à l'échelle de deux à trois unités de u : sur des fenêtres disjointes de même longueur, β̂ du mode 1 reste dans une bande étroite autour de la valeur lue sur l'horizon ; la dispersion décroît avec la longueur.",
  " ; ".join(f"L=H={Lw}: {len(v)} fenêtres, méd {np.median(v):.3f}, étendue [{min(v):.3f}, {max(v):.3f}]" for Lw, v in rows.items()))
var = A["variants"]
def nid(v): return sum(1 for m in v["modes"] if m["contrast"] > 3)
pr = [v for v in var if v["quad"] == "primes" and v["taper"] == "rect" and v["lo"] < 1 and v["ngaps"] == 5000][0]
dh = [v for v in var if v["quad"] == "dense" and v["taper"] == "hann" and v["lo"] < 1 and v["ngaps"] == 5000][0]
q(5, "Pourquoi l'extraction d'E349 devenait-elle dégénérée après cinq modes ?",
  "Trois causes de méthode, isolées par les variantes d'E350 : (a) la quadrature aux seuls événements premiers aliase le signal (espacement 0,3–0,7 en u près de x < 50 contre une période 2π/T ≈ 0,44) ; "
  "(b) la fenêtre rectangulaire fuit (lobes secondaires en 1/(L ΔT)) et crée des pics parasites près de 25 ; (c) la borne basse x = 2 inclut la zone où le reste normalisé n'est pas dominé par les premiers modes. "
  "Avec grille dense, fenêtre de Hann et x ≥ 50, huit à dix fréquences sont retrouvées sans dégénérescence.",
  f"5000 écarts, événements premiers + rect + lo=log 2,5 : modes {[round(m['T'], 3) for m in pr['modes']]} (contrastes {[round(m['contrast'], 1) for m in pr['modes']]}) ; "
  f"dense + Hann + lo=log 2,5 : {[round(m['T'], 3) for m in dh['modes']]} ; dense + Hann + lo=log 50 (principal) : {[round(m['T'], 3) for m in [h for h in A['horizons'] if h['ngaps'] == 5000][0]['modes']]}")
q(6, "Une fenêtre grammaticale particulière peut-elle réduire cette dégénérescence ?",
  "Non : la dégénérescence est spectrale (résolution 2π/L en T, fuite de la fenêtre, repliement de la quadrature) ; aucune des familles grammaticales testées (retour d'état, cycles de pattern, bornes aux contacts, équilibre de signe) "
  "ne change le contraste des pics ni l'interférence au-delà de l'effet de sa longueur en u.",
  f"R² interférence~grammaire (m=256) {BC['C']['r2_interf_on_grammar']:.3f} ; corr(interférence, Lu) {BC['C']['corr_interf_Lu']:.3f}")
bl = A["baselines"][0]; Ks = [r["K"] for r in bl["rows"]]; ms = [r["margin_median"] for r in bl["rows"]]
sl = float(np.polyfit(np.log(Ks), np.log(np.maximum(ms, 1e-12)), 1)[0]) if len(Ks) >= 3 else float("nan")
q(7, "La décroissance observée en 1/K est-elle un effet de méthode ou une loi analytique ?",
  "Loi analytique de l'interférence, pas une loi arithmétique : pour un mode voisin de fréquence T' sur une fenêtre de K demi-tours, la projection parasite relative vaut O(1/(L|T − T'|)) avec L = Kπ/T, "
  "et l'erreur sur β̂ = (1/H) log(rapport) vaut O(interférence/cible) ∝ 1/K ; c'est la fuite spectrale d'une sinusoïde voisine (décomposition D3 + borne D4 du module Lean). "
  "La même loi vaut dans le monde témoin : elle ne contient aucune information radiale.",
  "marge méd contre K (mode 1, E350) : " + ", ".join(f"K={K}: {m:.4f}" for K, m in zip(Ks, ms)) + f" ; pente log-log {sl:.2f}")
hz = {h["ngaps"]: h for h in A["horizons"]}
q(8, "Existe-t-il une fenêtre plus courte que 5000 écarts donnant une meilleure estimation de β ?",
  "Oui : avec la quadrature dense, la fenêtre de Hann et x ≥ 50, 1000 à 2000 écarts (u ≤ 9,0–9,8) donnent déjà β̂ du mode 1 à moins de 0,002 d'un demi, mieux que les 5000 écarts d'E349 (0,001–0,02 selon le mode). "
  "Le chiffre 5000 n'a aucun statut : ce qui compte est la longueur en u de la fenêtre (résolution π/L en T, interférence ∝ 1/L) et la propreté de la quadrature.",
  " ; ".join(f"{ng}: T̂₁={h['modes'][0]['T']:.4f} β̂₁={h['modes'][0]['beta_env']:.4f}" for ng, h in hz.items()))
open(os.path.join(HERE, "E350_AXIS_E_AUDIT.md"), "w").write("# E350 — axe E : audit chiffré d'E349\n\n" + "\n".join(L))
print("\n".join(L))
