# E352 — Projection sur les zéros connus et arrondi à (T_n, 1/2) : résultats et conclusions (2026-10-21)

## 1. Règle appliquée

L'arrêt à 5000 écarts, la précision du calcul et le fait qu'une somme infinie n'est pas calculable en soi interdisent de
lire une reconstruction (T̂, β̂) comme la valeur propre d'un zéro. Chaque reconstruction est donc projetée sur le zéro
connu le plus proche (5000 premiers zéros publiés) et arrondie à ses valeurs (T_n, 1/2). Statut de β_n = 1/2 : rangs
1 à 3 démontrés dans Lean (comptages N(15) = 1, N(22) = 2, N(28) = 3) ; rangs 4 à 5000 certificat externe.
Doublon : dans un même run, deux modes projetés sur le même zéro ne sont qu'un ; on garde le premier extrait (les
extractions sont successives, le mode dominant vient d'abord), les suivants sont des parasites de l'horizon fini.

## 2. Projection

| source | reconstructions | gardées | doublons |
|---|---|---|---|
| E345 (128 écarts, comptage, K = 1…5) | 24 | 24 | 0 |
| E349 (5000 écarts, lissé, 12 modes + convergence) | 36 | 21 | 15 |
| E350 (projections spectrales, horizons, variantes) | 166 | 73 | 93 |
| total zêta | 226 | 118 | 108 |

Sur les 118 gardées : |ΔT| médian 0,0057, soit 0,009 fois la résolution de Rayleigh π/L de l'horizon ; |Δβ| médian 0,0136.
Toutes les fréquences gardées tombent sur un zéro connu bien en deçà de la résolution ; les 108 doublons sont tous à moins de
0,5 d'un zéro déjà pris (E349 : 25,45 ; 25,52 ; 25,86 ; 25,35 ; 24,82 ; E350 : grappes à 13,4–14,5 et 24,8–25,2).
Les douze modes d'E349 à 5000 écarts se projettent sur six zéros (rangs 1 à 6) ; les cinq d'E350 et d'E345 sur les rangs 1 à 5.

## 3. Reconstructions refaites (canal lissé compilé, 5000 écarts, grille dense u ∈ [log 50, log 48619])

RMS du résidu g − modèle (signal : 8,58e−3 ; 5000 zéros connus : 6,89e−4, plancher de la grille dense aux puissances de premiers).

| run | K projeté | famille brute | famille projetée | zéros connus 1..K | projetée + queue connue |
|---|---|---|---|---|---|
| E349 zeta_5000 (12 modes) | 6 | 2,34e−3 | 2,18e−3 | 2,18e−3 | 6,89e−4 |
| E350 variants_5000_hann | 5 | 4,57e−2 | 2,38e−3 | 2,38e−3 | 6,89e−4 |
| E350 horizons_128_hann | 2 | 5,38e−3 | 3,91e−3 | 3,91e−3 | 6,89e−4 |
| E345 masked_all K = 5 (128 écarts) | 5 | 2,67e−3 | 2,38e−3 | 2,38e−3 | 6,89e−4 |

Troncature de la somme connue : N = 1 : 5,05e−3 ; 5 : 2,38e−3 ; 12 : 1,45e−3 ; 50 : 7,6e−4 ; 100 : 7,0e−4 ; ≥ 300 : 6,89e−4.

Demande de chaque écart (5000 écarts, part des écarts dont l'incrément est suivi à 50 %) : zéros connus N = 5 : 0,358 ;
12 : 0,434 ; 50 : 0,603 ; 300 : 0,768 ; 1000 : 0,869 ; 5000 : 0,966 (même signe : 0,73 → 0,99). Familles projetées : 0,358–0,376,
identiques aux zéros connus 1..K ; brutes : E349 0,373, E345 0,369, E350 variantes 0,055 et horizons 0,134.

## 4. Contrôle : le monde témoin ζ(s−δ)ζ(s+δ), δ = 0,1, sous la même projection

Cinq fréquences retrouvées (mêmes hauteurs que zêta), β̂ brute ≈ 0,62. RMS : signal 2,25e−2 ; famille brute 6,52e−3 ;
projetée sur (T_n, 1/2) 1,49e−2 (dégradée d'un facteur 2,3) ; projetée sur (T_n, 1/2 ± δ) 6,15e−3 (améliorée) ; vérité à
5000 paires 1,51e−3. La règle porte bien la position radiale du monde qu'elle projette : elle convient à zêta et contredit
le témoin.

## 5. Lecture de β à la fréquence projetée T_n (E350, translation, H = L = moitié de l'horizon, Hann)

| rang | β̂ brute E349 (T̂ libre) | β̂ à T_n sur le signal | β̂ à T_n, les 4999 autres zéros connus retirés |
|---|---|---|---|
| 1 | 0,5009 | 0,4996 | 0,4994 |
| 2 | 0,5046 | 0,4951 | 0,4980 |
| 3 | 0,5199 | 0,4902 | 0,4972 |
| 4 | 0,5049 | 0,4479 | 0,4951 |
| 5 | 0,4981 | 0,4347 | 0,4943 |
| 6 | 0,4875 | 0,4971 | 0,4966 |
| 7–12 | — | 0,33–0,53 | 0,485–0,501 |

## 6. E346 : cellules admissibles projetées

Les cellules admissibles d'E346 (régions de (T, β) à seuil 5 %) se projettent sur les rangs 1 (régimes I, II), 3 à 7
(régime III « engaged_given ») et sur le rang suivant exact (III « levels », rangs 2 à 5) ; leurs intervalles de β
(0,35–0,55) sont remplacés par 1/2. La projection ne lit plus une région admissible ; elle désigne le rang.

## 7. Conclusions

1. Les fréquences retrouvées depuis les seuls premiers sont celles de zêta : après élimination des doublons de
   l'horizon fini, 118 reconstructions sur 118 tombent sur un zéro connu à 0,9 % de la résolution de leur horizon.
2. Une famille projetée reconstruit la courbe des premiers AU MOINS AUSSI BIEN que la famille brute ajustée (E349, E345) et
   bien mieux que les lectures spectrales à enveloppe libre (E350 : 4,6e−2 → 2,4e−3) ; elle coïncide exactement avec la
   somme tronquée des zéros connus 1..K, et son résidu est la queue au-delà de K (6,89e−4 une fois la queue connue ajoutée).
   Les écarts β̂ − 1/2 des reconstructions brutes étaient donc des erreurs de méthode (troncature de la somme, fuite des
   autres fréquences, précision), non une information sur la position radiale.
3. La demande de chaque écart est suivie par la famille projetée exactement comme par les zéros connus de même rang ;
   elle n'est saturée que par la queue (0,36 à K = 5, 0,97 à N = 5000) : aucune famille finie ne porte un écart.
4. La règle n'est pas neutre : elle introduit β_n = 1/2 des zéros connus comme donnée. Après projection, β n'est plus une
   mesure ; le contrôle du témoin le montre (la projection sur (T_n, 1/2) dégrade le témoin, la projection sur ses propres
   valeurs l'améliore). La lecture de β à T_n avec les autres zéros connus retirés (0,485–0,501) repose elle aussi sur
   les zéros connus.
5. Portée pour la chaîne Lean : aucune. L'expérience vérifie la cohérence des reconstructions avec la famille des
   zéros publiés et la nature de leur résidu (queue non calculable) ; elle ne dérive ni β = 1/2 à un rang ≥ 4 ni la
   conservation du régime au passage authentique (`:854`). Rangs 1–3 : théorèmes ; rangs 4–5000 : certificat externe.
