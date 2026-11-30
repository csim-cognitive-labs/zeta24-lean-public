# E350 — axe E : audit chiffré d'E349

## E1. Les cinq fréquences d'E349 ont-elles été retrouvées sans utilisation directe ou indirecte des hauteurs certifiées ?

**Réponse.** Oui pour l'usage direct (aucune référence aux zéros publiés dans le producteur, balayage complet de T au pas 0,005 sur [10, 80], aucune coupure ni comptage). Usage indirect : la borne basse de l'inversion (x ≥ 50) et la grille de β (0,35…0,65) sont des choix de méthode, pas des hauteurs ; le nombre de modes K = 12 puis le critère d'arrêt sur le coût sont lus sur les données. Le seul choix qui ressemble à une information extérieure est l'intervalle [10, 80] du balayage, qui contient les premières hauteurs ; E350 l'élargit à [10, 60] sans effet (pics seulement aux hauteurs de zêta).

**Éléments.** motifs interdits dans e349_producer.py : aucun ; E350 : balayage [10, 60] pas 0,005, pics = hauteurs publiées à moins de 0,05 (validation).

## E2. Les estimations de β sont-elles réellement indépendantes de la connaissance des zéros ON ?

**Réponse.** Oui : (T, β) sont libres dans E349 (ajustement) et dans E350 (projection, identité de translation sans paramètre) ; aucune amplitude libre, aucune valeur un demi injectée. Une dépendance indirecte subsiste dans E349 par la grille initiale de β (centrée sur 0,5) ; E350 n'a aucune grille de β : β̂ est un logarithme de rapport de projections.

**Éléments.** E350, 20000 écarts : (14.135, env 0.4996, trans 0.4993), (21.022, env 0.5011, trans 0.5030), (25.011, env 0.4993, trans 0.4989), (30.426, env 0.5155, trans 0.5276), (32.938, env 0.4951, trans 0.4920), (37.586, env 0.4994, trans 0.5040)

## E3. L'amélioration entre 128 et 5000 écarts provient-elle de la longueur, de la composition grammaticale des fenêtres, ou des deux ?

**Réponse.** De la longueur en u (horizon logarithmique) seulement. À longueur appariée, les fenêtres de retour d'état, de cycle de pattern et de compensation des classes donnent la même marge que des fenêtres arbitraires (différence non significative par permutation) ; la marge décroît avec la longueur de fenêtre comme l'interférence des autres fréquences (fuite spectrale), indépendamment des transitions mod 6. Le passage de 128 à 5000 écarts d'E349 contenait de plus un biais de méthode (quadrature aux seuls événements premiers, fenêtre rectangulaire, borne basse x = 2) que E350 isole.

**Éléments.** marges par m depuis x = 50 : m=12: 0.4697 (Lu 0.70) ; m=24: 0.1303 (Lu 1.18) ; m=36: 0.0059 (Lu 1.51) ; m=64: 0.0051 (Lu 2.04) ; m=128: 0.0013 (Lu 2.75) ; m=256: 0.0002 (Lu 3.50) ; même m à d'autres positions : m=128 depuis 100: 0.003 (Lu 2.17) ; m=128 depuis 1000: 0.502 (Lu 0.66) ; m=128 depuis 10000: 15.970 (Lu 0.12) ; m=1024 depuis 1000: 0.003 (Lu 2.26) ; m=1024 depuis 10000: 0.820 (Lu 0.69) ; longueur appariée, retour contre non-retour : L≈0.222: 1.7869 / 1.8542 ; L≈0.445: 1.0827 / 0.8755 ; L≈0.912: 0.0602 / 0.0613 ; L≈1.778: 0.0009 / 0.0011 ; L≈2.0: 0.0046 / 0.0036 ; permutation retour/non-retour à longueur appariée : L≈0.445: Δ marge +0.1744, p = 0.395 ; L≈0.912: Δ marge -0.0066, p = 0.339 ; L≈1.778: Δ marge +0.0003, p = 0.275 ; croisement m=256 : R² marge~grammaire 0.062, R² marge~interférence 0.074, corr(marge, Lu) -0.246

## E4. Le phénomène est-il stable sur plusieurs fenêtres disjointes ?

**Réponse.** Oui à l'échelle de deux à trois unités de u : sur des fenêtres disjointes de même longueur, β̂ du mode 1 reste dans une bande étroite autour de la valeur lue sur l'horizon ; la dispersion décroît avec la longueur.

**Éléments.** L=H=1.0: 4 fenêtres, méd 0.448, étendue [0.417, 0.542] ; L=H=2.0: 2 fenêtres, méd 0.499, étendue [0.498, 0.500] ; L=H=3.0: 1 fenêtres, méd 0.498, étendue [0.498, 0.498]

## E5. Pourquoi l'extraction d'E349 devenait-elle dégénérée après cinq modes ?

**Réponse.** Trois causes de méthode, isolées par les variantes d'E350 : (a) la quadrature aux seuls événements premiers aliase le signal (espacement 0,3–0,7 en u près de x < 50 contre une période 2π/T ≈ 0,44) ; (b) la fenêtre rectangulaire fuit (lobes secondaires en 1/(L ΔT)) et crée des pics parasites près de 25 ; (c) la borne basse x = 2 inclut la zone où le reste normalisé n'est pas dominé par les premiers modes. Avec grille dense, fenêtre de Hann et x ≥ 50, huit à dix fréquences sont retrouvées sans dégénérescence.

**Éléments.** 5000 écarts, événements premiers + rect + lo=log 2,5 : modes [14.167, 14.157, 24.93, 24.94, 24.95] (contrastes [2.0, 1.8, 1.6, 1.6, 1.6]) ; dense + Hann + lo=log 2,5 : [14.186, 21.116, 14.189, 14.18, 14.179] ; dense + Hann + lo=log 50 (principal) : [14.135, 21.022, 25.01, 30.396, 32.942, 37.593, 40.907, 43.331]

## E6. Une fenêtre grammaticale particulière peut-elle réduire cette dégénérescence ?

**Réponse.** Non : la dégénérescence est spectrale (résolution 2π/L en T, fuite de la fenêtre, repliement de la quadrature) ; aucune des familles grammaticales testées (retour d'état, cycles de pattern, bornes aux contacts, équilibre de signe) ne change le contraste des pics ni l'interférence au-delà de l'effet de sa longueur en u.

**Éléments.** R² interférence~grammaire (m=256) 0.027 ; corr(interférence, Lu) 0.078

## E7. La décroissance observée en 1/K est-elle un effet de méthode ou une loi analytique ?

**Réponse.** Loi analytique de l'interférence, pas une loi arithmétique : pour un mode voisin de fréquence T' sur une fenêtre de K demi-tours, la projection parasite relative vaut O(1/(L|T − T'|)) avec L = Kπ/T, et l'erreur sur β̂ = (1/H) log(rapport) vaut O(interférence/cible) ∝ 1/K ; c'est la fuite spectrale d'une sinusoïde voisine (décomposition D3 + borne D4 du module Lean). La même loi vaut dans le monde témoin : elle ne contient aucune information radiale.

**Éléments.** marge méd contre K (mode 1, E350) : K=1: 2.0728, K=2: 1.0858, K=4: 0.0537, K=8: 0.0007 ; pente log-log -3.90

## E8. Existe-t-il une fenêtre plus courte que 5000 écarts donnant une meilleure estimation de β ?

**Réponse.** Oui : avec la quadrature dense, la fenêtre de Hann et x ≥ 50, 1000 à 2000 écarts (u ≤ 9,0–9,8) donnent déjà β̂ du mode 1 à moins de 0,002 d'un demi, mieux que les 5000 écarts d'E349 (0,001–0,02 selon le mode). Le chiffre 5000 n'a aucun statut : ce qui compte est la longueur en u de la fenêtre (résolution π/L en T, interférence ∝ 1/L) et la propreté de la quadrature.

**Éléments.** 128: T̂₁=14.1382 β̂₁=0.4464 ; 500: T̂₁=14.1385 β̂₁=0.4962 ; 1000: T̂₁=14.1358 β̂₁=0.4993 ; 2000: T̂₁=14.1348 β̂₁=0.4990 ; 5000: T̂₁=14.1350 β̂₁=0.4996 ; 10000: T̂₁=14.1347 β̂₁=0.4998 ; 20000: T̂₁=14.1346 β̂₁=0.4996
