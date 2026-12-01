# Rapport — contraintes entre Tours successives lues aux contacts (2026-11-03, directive « stratégie des contacts réels »)

> **Correction de démarche (2026-11-03, après lecture de l'auteur).** E425(b) (premier de même rang comparé aux contacts) et
> les instanciations sur le porteur OFF de `SuccessiveContactConstraints` sont **hors route** : elles sautent les étapes
> « points de rencontre entre Tours » et « succession des rencontres » de la chaîne corrigée. Elles restent consignées comme
> mesures et identités, mais ne doivent pas être lues comme des étapes du raccordement. La suite est `E426_TowerMeetings/`
> (rencontres entre Tours successives : coïncidences de contacts, rencontres de valeurs, succession, raccordement aux écarts)
> et le module isolé `Terminal/TowerMeetings.lean` (§19.40).

## 0. Ce que la directive demandait et où en est chaque point
| point de la directive (§3) | état | où |
|---|---|---|
| 1. reconstruire exactement la hauteur | compilé (E420) ; **nouveau** : hauteur du prédécesseur lue dans la phase relative aux contacts du successeur, sans ambiguïté modulaire | `towerValue_step_at_contacts`, E424 |
| 2. reconstruire exactement la partie réelle | compilé (E420) ; **nouveau** : position radiale de toute Tour lue dans son rapport croisé sur la grille d'une autre | `radial_of_crossAmplitudeRatio`, E424 |
| 3. rapports d'amplitudes | **nouveau** : différence radiale de deux Tours = (T/π)·log du quotient des rapports croisés ; égalité ⟺ même position radiale | `radial_difference_of_crossRatios`, `crossRatios_eq_iff_same_radial` |
| 4. phases relatives entre Tours | **nouveau** : pas de phase d'une Tour entre deux contacts d'une autre = T_e·π/T_l (aveugle au radial) ; phase relative du miroir = arctan(T/β) − arctan(T/(1−β)), nulle ⟺ β = ½ | `mirrorRelativePhase_*`, E424, E425(a) |
| 5. contacts miroirs | **nouveau** : la somme de la paire miroir est réelle au contact d'un membre ⟺ β = ½ | `pair_axis_at_contact_iff`, E425(a) |
| 6. contraintes entre Tours successives | **nouveau, porteur OFF** : rapport croisé d'arrivée ≠ rapport du zéro OFF ; décalage radial lu exactement ; paire non réelle aux contacts du zéro OFF | `OffCarrier.arrival_crossRatio_ne`, `radialShift_read_at_contacts`, `pair_not_on_axis_at_zero_contact` |
| 7. raccordement aux écarts premiers | mesuré, négatif : le premier de même rang tombe uniformément dans la cellule de contact (0,8 % d'écart à l'uniforme sur 2 M), sans préférence de signe ; cran OFF/ON nul | E425(b) |

## 1. Compilé (`Terminal/SuccessiveContactConstraints.lean`, isolé, 24 déclarations, axiomes standards)
Cinq passes de compilation (journaux conservés) : erreurs de typage de la hauteur (dépliée en partie imaginaire) corrigées en
nommant les hypothèses ; forme module–phase prouvée après une sonde hors dépôt ; nom de lemme Mathlib corrigé
(`im_ofReal_mul`) ; doublon `zeroPoint_ne_zero` supprimé (déjà dans `ExplicitFormulaLink`). Cible par défaut verte (9 064).

## 2. Mesuré (E424–E425, pré-enregistrées, 2 001 052 zéros, jumeaux mpmath, synthétique séparé)
Voir `E424_E425_SuccessiveContacts/RESULTS.md`. Toutes les identités à l'arrondi ; critère 10⁻¹⁰ non tenu à la hauteur
75 000 en E425(a) (bruit T·ε, consigné) ; prédiction compilée du cran {−1, 0} tenue (cran toujours 0).

## 3. Ce que cette géométrie dit, et ne dit pas
Elle dit : la position radiale d'un zéro et celle de son prédécesseur sont **lisibles** aux seuls contacts du zéro ; un zéro OFF
est **visible** à ses propres contacts (amplitudes croisées, paire non réelle). Elle ne dit pas : qu'une telle lecture soit
interdite. Chaque énoncé compilé est une identité ou une équivalence ; la seule proposition qui transforme la visibilité en
interdiction — « la différence radiale lue aux contacts est nulle » — équivaut à la position sur la ligne par construction.
**Aucune contrainte nouvelle n'oblige β = ½.** La loi de raccordement cherchée par la directive (§5, §7) n'apparaît ni dans
les rapports croisés ni dans la position du premier de même rang.

## 4. Ce qui reste, pour la suite de la stratégie
La cible utile est une relation **non tautologique** entre la grille de contacts du successeur et une donnée extérieure
déjà fixée (le prédécesseur, ou un premier) qui ne soit pas une identité d'évaluation. E425(b) écarte la position brute du
premier de même rang. Candidats non encore mesurés : la position des premiers **suivants** (p_{m+1}, p_{m+2}) relativement
aux contacts du zéro de rang m ; les contacts communs (coïncidences exactes) entre prédécesseur et successeur. Aucun de ces
candidats n'est présumé porteur.
