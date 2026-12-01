/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZeroPrimeCompleteGrammarBridge
import RhGapCriterion.ZeroPrimeCompleteGrammarOccurrences
import RhGapCriterion.ZeroPrimeExperimentRecovery
import RhGapCriterion.PrimeDeterminedZeroCompleteGrammar
import RhGapCriterion.PrimeDeterminedZeroRecovery
import RhGapCriterion.ZeroPrimeIntruderExclusion

/-!
# Index canonique de traçabilité — Tours 10S et 10T

Ce module ne crée aucun nouvel objet mathématique. Il rend les deux tours terminaux
immédiatement retrouvables depuis un seul fichier Lean et vérifie que leurs
théorèmes principaux sont bien présents dans l'environnement compilé.

## Tour 10S — zéros vers histoire première

Le Tour 10S établit universellement :

```text
M^Z = M
```

c'est-à-dire l'égalité du bloc grammatical premier reconstruit depuis l'ensemble
complet des zéros avec le bloc grammatical premier canonique, pour toute position
et toute longueur.

Son application aux expériences formalise :

```text
15 premières positions : préfixe expérimental exact jusqu'au premier 47 ;
46 positions expérimentales : positions canoniques ;
45 écarts correspondants : écarts canoniques ;
bloc grammatical complet de longueur 46 : bloc canonique.
```

La valeur `47` vient du contrôle numérique
`research/five_zero_local_to_global_order_experiment_20260801/results/predicted_events.csv` :
les quinze premiers événements reconstruits sont `2,3,5,...,47`; la première
proposition suivante est `52` au lieu de `53` et elle est rejetée par la grammaire.
Le théorème universel du Tour 10S ne s'arrête évidemment pas à cette borne finie.

## Tour 10T — histoire première vers zéros

Le Tour 10T établit universellement que l'histoire des nombres premiers détermine
la source canonique des zéros et toute sa grammaire interne `G^Z`, pour toute
borne, toute position et toute longueur.

Ses corollaires formels couvrent les fenêtres des cinq et cent premiers membres.
Le contrôle numérique indépendant
`research/tour10t_prime_to_zero_recovery_20260806/` retrouve effectivement `5/5`
puis `100/100` premières hauteurs depuis le seul census premier.

Aucun énoncé de ce module ne revendique RH. `rh_claimed = false`.
-/

namespace RhGap

/-! ## Tour 10S — pont universel, occurrences et application expérimentale -/

#check zero_completeGrammarBlock_eq_prime_completeGrammarBlock
#check zero_prime_complete_grammar_bridge
#check zero_prime_complete_grammar_occurrence_bridge
#check zero_reconstructed_first_fifteen_positions_eq_canonical
#check zero_reconstructed_experiment_positions_eq_canonical
#check zero_reconstructed_experiment_gaps_eq_canonical
#check zero_reconstructed_experiment_complete_grammar_eq

/-! ## Tour 10T — source, grammaire universelle et fenêtres 5/100 -/

#check primeDeterminedZeroSource_eq_canonical
#check prime_determined_zero_complete_grammar_eq_canonical
#check prime_determined_zero_grammar_bridge
#check prime_determined_first_five_zero_members_eq_canonical
#check prime_determined_first_five_zero_heights_eq_canonical
#check prime_determined_first_five_zero_grammar_eq_canonical
#check prime_determined_first_hundred_zero_members_eq_canonical
#check prime_determined_first_hundred_zero_heights_eq_canonical
#check prime_determined_first_hundred_zero_grammar_eq_canonical
#check prime_determined_zero_window_eq_canonical_any_length

/-! ## Tour 10U — capture canonique entre `G^Z` et `M`, et portée de l'intrus

Le Tour 10U ne reconstruit ni le Tour 10S ni le Tour 10T : il les CONSOMME. Les
théorèmes consommés sont exactement, et uniquement :

```text
Tour 10S : zero_completeGrammarBlock_eq_prime_completeGrammarBlock
Tour 10T : primeDeterminedZeroSource_eq_canonical
           prime_determined_any_zero_source_object_eq
           zeroOrderedMembers_canonical
```

Il ajoute l'encodeur `encodeZeroGrammar`, qui consomme la source de zéros par le canal
de la formule explicite, l'objet typé unique `ZeroPrimeGrammarCapture`, et le théorème
central `encodeZeroGrammar_canonical_eq_prime_grammar`.

La chaîne de l'intrus s'arrête sur une unique propriété non
dérivée, `CapturePreservesIntruderDefect`, dont le module d'exclusion prouve qu'elle
est EXACTEMENT équivalente à la ligne critique tronquée
(`capture_defect_preservation_iff_critical_line`) et qu'aucun encodeur satisfaisant
l'égalité de capture ne peut la satisfaire (`no_encoder_transports_the_defect`). -/

-- capture : objet, instance canonique, indexation
#check encodeZeroGrammar
#check ZeroPrimeGrammarCapture
#check canonicalCapture
#check encodeZeroGrammar_canonical_eq_prime_grammar
#check zeroConstellationWindowGaps_length
#check zeroConstellationWindowGaps_getElem
#check prime_completeGrammarBlock_gaps_getElem
#check zeroConstellationWindowGaps_canonical_full

-- capture : compatibilité avec les deux tours consommés
#check capture_compatible_with_MZ_eq_M
#check capture_compatible_with_prime_determined_zero_grammar

-- défaut : les deux faits inconditionnels
#check canonical_prime_grammar_has_no_captured_zero_gap_defect
#check intruder_gives_captured_zero_gap_defect

-- portée exacte de la rupture, et son universalité en l'encodeur
#check capture_defect_preservation_iff_critical_line
#check no_encoder_transports_the_defect
#check bounded_critical_line_gives_global

end RhGap
