# ASTRA + LNA — Archétype B, tours et zéros (2026-10-25)

## Mandat
Déterminer si la double stabilité grammaticale — compensation exacte des transitions croisées et quasi-compensation empirique des séjours internes — induit une contrainte mathématique indépendante sur les contacts, phases et contributions des zéros.

## Mesures initiales
Sur 88 055 transitions de premiers consécutifs, N11=18 415, N15=25 572, N51=25 571, N55=18 497. Solde croisé +1 (télescopage exact), solde interne −82 (0,222 % des 36 912 séjours internes). La quasi-compensation des séjours est une observation à expliquer, pas une convergence déjà prouvée. Ces transitions ont été sélectionnées par la borne arithmétique égale à la plus grande hauteur T, pas par les contacts authentiques; ne pas appeler ce lien causal.

## LNA — expériences
E1. Reconstituer la grammaire ordonnée sur plusieurs horizons de premiers; publier D(X)=N11−N55, excursions, maxima, changements de signe, temps de retour, blocs et poids par écarts, logarithmes et phases.
E2. Mesurer motifs de 2 à 12 transitions, débuts/fins, récurrence, blocs maximaux de séjours, évolution par horizons; comparer à des témoins préservant les invariants.
E3. Auditer les contacts canoniques φ(β,T)=atan(T/β), C_k=exp((φ+kπ)/T), les rayons, étages, cellules et passages authentiques; ne pas utiliser p<T<q ni identifier rang zéro/rang premier. Si aucun étage canonique n'est sélectionnable, signaler le théorème manquant.
E4. Sur 2 001 051 paires de zéros consécutifs, reconstruire les chemins grammaticaux des fenêtres de contacts authentiques, sous sélection mathématiquement définie; mesurer motifs et évolutions par 100 000 zéros. Si la sélection manque, séparer les expériences conditionnelles.
E5. Dans le canal exact de la formule explicite, comparer ON et OFF+miroir, corrections individuelles/collectives, résidus par famille et motif; tester compensations possibles.
E6. Contrôles de nullité, témoins arithmétiques et résonances classiques Landau/von Mangoldt; quantifier effets de sélection, multiples tests et sensibilité.

## Astra — mathématiques et Lean
A1. Formaliser télescopage et décomposition des séjours; rechercher une borne indépendante sur les excursions internes sans la supposer.
A2. Démontrer ou réfuter un pont contacts → événements premiers à partir de (β,T) et de la règle de sélection; séparer identité, cellule, événement et passage.
A3. Rechercher une implication double compensation → contrainte analytique dans le canal exact, sans présupposer β=1/2.
A4. Analyser perturbation OFF complète avec miroir et compensations collectives.
A5. Auditer Lean RHV6Fresh et les types ExactZeroSignal / RescaledZeroSignal / UnitCoefficientMode. Classer chaque flèche comme identité définitionnelle, théorème indépendant, observation, hypothèse ou équivalence RH. Pas de sorry/admit/axiomes supplémentaires.

## Coordination et critères
LNA publie scripts, chiffres, contrôles; Astra formule les énoncés et fait vérifier les corps Lean; LNA cherche des contre-exemples. Livrer matrices de motifs, horizons, données par fenêtres, audit des contacts, tests ON/OFF, graphe de fermeture et blocage minimal. Ne pas déclarer RH prouvée sans fermeture indépendante. Ne pas confondre la stabilité observée sur premiers et une causalité déjà démontrée avec les zéros.
