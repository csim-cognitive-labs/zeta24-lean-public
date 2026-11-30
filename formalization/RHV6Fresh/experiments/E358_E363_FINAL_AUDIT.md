# Audit final E358–E363

## Périmètre et correspondance

Les mêmes 100 fenêtres consécutives de 5 000 écarts ont été utilisées, soit 500 000
écarts, avec indices globaux et 99 frontières. E358 reconstruit exhaustivement les mots
de classes de longueur 2 à 12; les positions sont stockées exactement, par deltas
varint, dans `e358_positions.dat`, référencées depuis `e358_results.json`.

La définition canonique disponible est `GoodMod6`, `state6`, `gapClass6` et la transition
par paire d'états dans `Grammar/Mod6Rigidity.lean`. Les familles et méta-patterns plus
riches ne possèdent pas de définition Lean canonique retrouvée; ils sont donc des couches
expérimentales et ne sont jamais assimilés aux classes modulo six.

## Résultats

- E358: 994 971 mots distincts sur les longueurs 2–12, comptages, première/dernière
  position, extensions, prédécesseurs/successeurs et positions exactes encodées.
- E359: 7 compositions de longueur deux et 30 méta-patterns répétés sont présents dans
  les 100 fenêtres. C'est une universalité de l'échantillon, pas une interdiction de
  contre-exemple à l'infini.
- E360: matrices toutes paires pour supports, familles, méta-patterns et transitions,
  avec Jaccard, Jensen–Shannon et variation totale. Les distances de fréquence ne sont
  pas interprétées comme des changements de règle.
- E361: 99 raccords reconstruits avec contextes de 12 symboles et 64 témoins de
  réordonnement par frontière. Aucun invariant supplémentaire au-delà de modulo six
  n'est démontré; les témoins ne sont pas des suites de premiers authentiques.
- E362: horizons cumulés de 5 000 à 500 000, graphes et supports recalculés, sans simple
  addition aveugle des fréquences.
- Contrôle secondaire: longueurs 2 500, 5 000 et 10 000, sans remplacer l'expérience
  principale à 5 000.

## Statut logique

Les deux règles suivantes sont des théorèmes indépendants et compilés: toute classe
d'écart entre premiers supérieurs à trois vaut zéro, deux ou quatre; deux transitions
non nulles consécutives ont des classes différentes. L'additivité du reste aux raccords
est également compilée. Les supports, similarités, cycles et absences mesurés sont des
observations finies. Aucune nouvelle borne uniforme sur le reste n'est obtenue.

## Conséquence RH

La stabilité de la grammaire modulo six ne contrôle ni les signes, ni les poids, ni les
termes croisés du résidu arithmétique. Elle ne produit donc pas la borne critique de
l'exposant et ne ferme pas RH. Le maillon manquant reste une contrainte arithmétique
collective uniforme sur le reste; aucune condition équivalente à RH n'est présentée
comme acquise.

## Addendum du 24 octobre 2026 — correction de portée et de représentation

Voir [E359_SEVEN_VS_EIGHT_COMPOSITION_AUDIT_20261024.md](E359_SEVEN_VS_EIGHT_COMPOSITION_AUDIT_20261024.md). Les sept compositions d'E359 sont des couples de classes d'écarts ; les huit chemins de trois états se projettent sur ces sept objets, les deux maintiens constants donnant 0→0. Aucune composition arithmétique supplémentaire interdite n'est établie par cette différence de nombres. Le code historique `meta_graph` omet le dernier couple et le dernier triplet de chaque liste ; les comptages correspondants ne sont pas exhaustifs. Les données historiques restent conservées.

La phrase ci-dessus « ne contrôle ni les signes » doit être restreinte aux quantités centrées non maîtrisées : la grammaire contrôle bien les orientations et leur somme cumulée. Aucun gain sur le reste commun n'était démontré. Des définitions de familles ordonnées existent dans le module historique `RhGapCriterion/SemanticGrammarHierarchy.lean` ; leur raccord à la bibliothèque active reste à vérifier.

## Compilation

`TDD_CanonicalGrammarStability.lean`, `TDD_InterWindowComposition.lean` et
`TDD_FixedWindowGrammar.lean` compilent individuellement. Leurs axiomes imprimés sont
uniquement `propext`, `Quot.sound` et, pour les sommes finies/noncalculables,
`Classical.choice`; aucun `sorryAx` n'apparaît dans ces TDD.

Le build global `lake build RHV6Fresh` échoue toujours au but historique
`Terminal/DemonstrationChain.lean:854:39`. Le rapport de build indique aussi que
`riemannHypothesis_terminal` dépend de `sorryAx`; ce fait n'est pas masqué et aucun
nouveau fichier ne l'utilise pour déclarer RH.
