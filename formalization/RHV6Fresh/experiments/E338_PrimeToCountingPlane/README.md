# E338 — Inversion aveugle : premiers → fréquences → comptage (18 octobre 2026)

**Expérience effectivement exécutée ; pas de preuve de RH.**

## Producteur, sans zéros en entrée
Crible des premiers et puissances jusqu'à X=2 000 000 : 148 933 premiers, 149 235 atomes. Signal distributionnel des poids Λ(n)/√n en u=log(n), soustraction du fond continu exp(u/2) du canal ψ, fenêtre gaussienne tronquée, transformée de Fourier complexe. Détection aveugle des trois premiers pics parmi les fréquences de 7 à 34, pas 0,04, sans utiliser de T ou β connus.

**Pics mesurés :** 14,12 ; 21,04 ; 25,00. Comparaison *seulement après mesure* : 14,134725 ; 21,022040 ; 25,010858.

## Retour au même plan que li(x)
J0(x)=Σ_{p^k<x}1/k (demi-poids aux sauts) ; F(x)=li(x)−log2+∫_x^∞dt/[t(t²−1)log(t)]. Sur x∈[2,2000], 750 points logarithmiques, ajustement non linéaire simultané de trois contributions −2a_j Re Ei((β_j+iT_j)log x), avec (T_j,β_j,a_j) **libres** et fréquences initialisées par les pics aveugles. Résultats :
- Z1 : T=14,14920656 ; β=0,46232799 ; a=1,11729167
- Z2 : T=21,04188136 ; β=0,54140503 ; a=0,91175757
- Z3 : T=25,00494000 ; β=0,41210972 ; a=1,37234334

RMSE brute du comptage = 0,46819577. **Ces β ne sont PAS des mesures authentiques de zéros OFF** : ils sont des paramètres effectifs d'un ajustement tronqué, biaisés par les autres zéros et par la fenêtre.

## Résultat négatif important
Le programme récupère des fréquences sans injection des hauteurs de référence, mais **n'identifie pas correctement β dans le plan du comptage**. Cela interdit de conclure à la sélection radiale depuis un ajustement de trois contributions. Une détection par horizon fini n'est pas une « arrivée » mathématique ; les contacts Ei ne sont pas automatiquement les contacts tangentiels C_k ; x=1 est singulier et aucune extrapolation arbitraire vers (0,0) n'est admise.

## Reproduction
Le script exécutable complet est disponible en pièce jointe de la conversation comme `run_e338.py`, avec les figures et les données numériques. Environnement : Python, numpy, scipy, sympy, mpmath, matplotlib. Aucun appel à ζ, zetazero, Odlyzko, ou hauteur certifiée n'est utilisé par le producteur. La comparaison avec les hauteurs certifiées est externe.

## Prochaine exigence
1. Extraire les contributions individuelles du champ complet en contrôlant rigoureusement le reste spectral.
2. Calculer les intersections réelles de chaque contribution Ei avec le fond F et prouver (ou réfuter) la relation aux contacts tangentiels de Lean.
3. Répéter sur fenêtres complètes de méta-patterns et horizons croissants, en séparant identifiabilité, détection et « arrivée ».
4. Ne pas présupposer β=1/2, ne pas remplacer l'unicité spectrale par une borne radiale, ne pas revendiquer RH sans le lemme indépendant.
