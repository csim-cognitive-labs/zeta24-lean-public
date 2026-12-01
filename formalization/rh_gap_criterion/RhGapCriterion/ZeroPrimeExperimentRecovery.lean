/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.ZeroPrimeCompleteGrammarOccurrences

/-!
# Tour 10S — application du pont complet aux rangs des expériences

Ce module n'ajoute aucune hypothèse et ne calcule aucun nombre premier. Il applique
les théorèmes universels du pont complet aux rangs effectivement utilisés dans
l'expérience à cinq paires de zéros. Les valeurs numériques des premiers sont
contrôlées séparément par le test déterministe
`tests/test_tour10s_real_prime_recovery.py`.
-/

noncomputable section

namespace RhGap

/-- Le préfixe expérimental exact de quinze positions est exactement le préfixe
canonique de l'histoire des nombres premiers. -/
theorem zero_reconstructed_first_fifteen_positions_eq_canonical :
    (List.range 15).map zerosPrimePosition = (List.range 15).map p := by
  exact congrArg (fun f : ℕ → ℕ => (List.range 15).map f)
    (funext zeros_prime_positions_eq_prime_positions)

/-- Les quarante-six positions premières présentes dans le fichier expérimental
`predicted_events.csv` sont exactement les quarante-six positions canoniques. -/
theorem zero_reconstructed_experiment_positions_eq_canonical :
    (List.range 46).map zerosPrimePosition = (List.range 46).map p := by
  exact congrArg (fun f : ℕ → ℕ => (List.range 46).map f)
    (funext zeros_prime_positions_eq_prime_positions)

/-- Les quarante-cinq écarts entre ces quarante-six positions sont exactement les
écarts canoniques de l'histoire des nombres premiers. -/
theorem zero_reconstructed_experiment_gaps_eq_canonical :
    (List.range 45).map zerosPrimeGap = (List.range 45).map gnat := by
  exact congrArg (fun f : ℕ → ℕ => (List.range 45).map f)
    (funext zeros_prime_gaps_eq_prime_gaps)

/-- L'objet de grammaire complète couvrant les quarante-six positions de
l'expérience est exactement l'objet canonique premier correspondant. -/
theorem zero_reconstructed_experiment_complete_grammar_eq :
    completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap 0 46
      = completeGrammarBlockOf piCount p gnat 0 46 :=
  zero_completeGrammarBlock_eq_prime_completeGrammarBlock 0 46

end RhGap
