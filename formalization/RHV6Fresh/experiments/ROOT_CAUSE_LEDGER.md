# Registre causal — première tranche vérifiée, 23 octobre 2026

Base auditée : `09e843d6` sur main. Complément du plan §§1–16, sans remplacement.
Ce registre couvre les mécanismes prioritaires, **pas un audit exhaustif de toutes les déclarations**. Les maîtres sont des guides ; les signatures et leurs preuves font autorité. L'ancienne prescription de prémisse unique dans CLAUDE.md n'autorise pas son utilisation comme fait indépendant.

| Propriété / source exacte | Hypothèses et mécanisme | Cause indépendante acquise | Ce qui reste libre / circularité |
|---|---|---|---|
| `CanonicalEnumeration.explicitIndex_infinite` (nom Lean sans préfixe de module) | Supposer le support fini ; prolongement holomorphe de la formule complète ; identité analytique | La somme lissée de Mangoldt est nulle avant le premier événement puis non nulle ; incompatible avec ce prolongement fini | Infinitude, pas conservation ON ni loi de saut |
| `RootCause.arithmetic_frequencies_unbounded` (nouveau) | Infinitude précédente + `nontrivialZetaZerosByHeight_finite` + `arithmeticFrequency_of_zero` | Les poids premiers authentiques exigent des fréquences dépassant tout seuil dans les représentations admissibles | Pas un nouveau mode par premier, pas une borne bilatérale du prochain saut |
| `GeneratedFrequency.arithmeticFrequency_iff` | `PrimeSignalRepresentation` : localement finie, poids sommables, reconstruction exacte pour tout x>1 ; `contains_member` | Unicité de Mellin, support imposé par le reste arithmétique | Ne prédit pas indépendamment une hauteur à partir d'un seul événement |
| `passage_height_le` (`InterTowerExcess`) | `TZeroPassage`, ordre lexicographique hauteur/radial | Ordre des membres | Non-décroissance, pas besoin arithmétique de stricte croissance |
| `cascade_step_rises_iff` | Passage, deux hauteurs positives ; différence des espacements π/T | Identité d'entrelacement | La stricte décroissance des offsets est équivalente à la montée |
| `engaged_cascade_continues` | Passage entrant vertical et **arrivée ON**, jonction, hauteurs positives | Théorèmes d'ordre et de régime | Ne déduit pas l'arrivée ON depuis le départ ON |
| `towerRoomAtInfinity` | Tous vrais membres ; ordre et arctangente | Enroulement éventuel par profondeur, ou translation radiale à même hauteur | Ne refuse pas une fibre multiple ; aucun budget de fréquence suivant |
| `towerRoom_of_riemannHypothesis` | RH explicite pour enroulement à tout étage | Conséquence de RH | Interdit comme entrée indépendante |
| `passage_span_eq_log_occurrences` (`TwoClocks`) | Passage authentique, hauteurs positives, succession des occurrences | Succession + identité logarithmique | L'identité r/v ne contraint pas la phase absolue |
| `mirror_reverses_same_height` (nouveau) | Même hauteur, βE<βL | Réflexion β↦1−β et ordre lexicographique | Le miroir ne préserve pas l'orientation dans une fibre |
| `consecutive_successor_unique` (`Direct/Raccords`) | Deux successeurs consécutifs du même membre | Totalité de l'ordre et absence d'interposé | Détermination acquise ; admissibilité du successeur réfléchi non acquise |
| `mirrored_successor_iff_on` (nouveau) | Passage consécutif, départ ON | Unicité précédente + point fixe miroir | L'admissibilité réfléchie est exactement ON de l'arrivée ; aucun gain d'hypothèse de fermeture |
| `every_real_in_unique_cell`, `inversion_height`, `inversion_radial` | Tour paramétrée, domaines de hauteur/branche/positivité | Géométrie exponentielle et trigonométrie | Cellule unique pour chaque Tour ≠ Tour sélectionnée par les premiers |
| `cell_span_bounds` (nouveau) | v>0, deux positions η dans ]0,1], identité de déplacement | Bornes strictes des parties fractionnaires | Nombre de cellules encore dépendant de la Tour ; pas un budget indépendant |
| `energyRatio_const_iff` | Vrais membres ; constance pour toutes abscisses positives | Injectivité des puissances | Constance équivalente à égalité radiale ; reste à la déduire |
| `Mod6Rigidity` et métapattern | Premiers >3 ; exclusions des diviseurs 2 et 3 ; états binaires | Factorisation élémentaire, télescopage des changements | Durées, multiples de 6, masses communes non bornés par l'alphabet |
| `prime_gap_joint_synchronization` | Tous les vrais zéros, séries sommables | Formule explicite complète, différence de deux sommes convergentes | Le complément infini ne peut pas être omis |
| `primePart_four_transitions`, `primeMass_split`, `powerPart_le` | Sommes arithmétiques, bords et puissances conservés | Partition exacte et majoration des puissances | Compensation croisée ≠ contrôle commun |
| Excursions / aires, plan §13 | Conventions d'extrémités et consécutivité authentique | Identités de sommes/intégrales à raccorder au code | Budgets d'aires encore ouverts ; ne pas marquer le plan « compilé » |
| `compensation_closure_verdict` | Véritable membre OFF ; représentation admissible | Unicité et Mellin | Non-effacement acquis ; ne fournit pas la borne opposée |
| `RemainderExponent` | Exposants admissibles du reste lissé exact | Borne linéaire indépendante ; paire miroir impose un minorant | Aucun gain indépendant nouveau sur θ* dans cette livraison |

Les noms de module dans la première colonne servent à localiser les fichiers, pas à inventer des namespaces Lean.

## Résultat de la réduction

Détermination du successeur : réutilisée, pas à redémontrer. Besoin global de fréquences non bornées : nouveau raccord compilé de résultats existants, avec cause arithmétique identifiée. Équivariance canonique depuis ON : diagnostic exact d'équivalence, non prémisse déchargée. **Nombre de prémisses terminales éliminées : zéro.**

Les nouveaux TDD exposent chaque hypothèse et impriment les axiomes. Voir les journaux associés. Ne pas déduire de l'échec global que les nouveaux lemmes échouent ; ne pas déduire de leur compilation que le terminal est fermé.
