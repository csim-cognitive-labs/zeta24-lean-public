# Résultats et dernier verrou — livraison causale Astra

24 octobre 2026, base `11d72ca8`. Tous les plans et campagnes R1–R4, A–Z restent conservés.

## Résultats mathématiques de cette livraison

1. Preuve complète T1 avec majorant explicite des queues sur chaque compact de Re z>0. Correction de « convergence normale » en « convergence localement uniforme » pour la série originale.
2. Preuve T2 par domination normale sur Re z>1/2. Les singularités OFF éventuelles du logarithme dérivé se situent dans le prolongement du canal premier commun, pas dans cette correction.
3. Partition pondérée universelle par plus petit facteur, puis formule analytique `C_D=−F₆'−B`, avec B exprimé par produits finis de petits facteurs. La tentative de contrôle absolu des queues donne seulement le domaine Re z>1.
4. Réduction des excursions au couple masse/moment, avec convention de bord explicite. Contre-modèle de l'implication masse nulle ⇒ aire nulle.
5. Preuve finie de rigidité radiale par moyenne quadratique ; les hypothèses manquantes du passage infini sont conservées.

Ces résultats sont des démonstrations sur papier et des réductions de tâches, pas de nouvelles preuves Lean compilées. Le travail lourd de formalisation est confié à Luna avec un prompt exécutable. Aucune expérimentation numérique n'a été menée.

## Obligation arithmétique précise

Pour les sommes explicites de candidats U_X et de composites B_X du document de couplage, il manque une estimation indépendante de

`U_X−B_X+boundaryPart(X)+powerPart(X)−X²/2`.

La simple renommée de cette expression en E n'apporte rien. La tentative à poursuivre est de conserver les exclusions des petits facteurs dans une réorganisation signée et de démontrer un budget uniforme de son résidu. Les identités actuelles imposent les poids ; elles ne donnent pas ce budget.

L'équivalent analytique à viser, sans l'admettre, est l'holomorphie du canal commun moins 1/(z−1) dans Re z>1/2. T1 n'en contrôle qu'une différence sectorielle. Toute preuve de cette régularité doit fournir un mécanisme supplémentaire réellement appliqué au commun.

## Effet terminal exact

Gain démontré d'exposant du reste commun : aucun. Nouvelle région radiale exclue par cette livraison : aucune. Prémisses terminales éliminées : zéro. Conservation `J_E=0 ⇒ J_L=0` : ouverte. RH : non démontrée.

Les causes de stabilité orientée restent acquises et exploitées ; elles ne sont ni retirées ni déclarées inutiles. La donnée absente est une estimation de la compensation multiplicative **commune**, comprenant les moments, les puissances et les bords.

## Validation

Voir `causal_advanced_validation/README.md` et les journaux associés. Les compilations ciblées portent sur les acquis utilisés, pas sur T1/T2 encore sur papier. Le build global a été réellement relancé ; son résultat ne doit pas être confondu avec ces compilations ciblées. Aucun fichier Lean ni théorème terminal n'est modifié par cette livraison documentaire.
