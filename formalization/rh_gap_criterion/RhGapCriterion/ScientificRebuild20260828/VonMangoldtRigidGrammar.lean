/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ZeroPrimeTerminalReconstruction
import RhGapCriterion.ZeroPrimeCompleteGrammarBridge
import RhGapCriterion.E44VonMangoldtGrammarBridge

/-!
# Scientific rebuild — von Mangoldt determines the prime grammar

This module removes a recurring modelling ambiguity: the prime grammar is NOT a free object.
It is a deterministic object of the actual arithmetic history, and the complete zero channel
recovers that same history exactly through the Riemann/von-Mangoldt reconstruction.

No OFF/ON distinction appears in the definitions below.  An off-critical nontrivial zeta zero,
if assumed for contradiction, is still a genuine member of the SAME canonical zero source.
Nothing here mutates the primes or their grammar.
-/

open Real Complex Finset BigOperators

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-- The actual canonical prime grammar.  No field is supplied by a user. -/
noncomputable def canonicalPrimeGrammar (n k : ℕ) : RhGap.CompleteGrammarBlock n k :=
  RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat n k

/-- The same prime grammar reconstructed through the complete canonical zero/von-Mangoldt
channel.  This is a deterministic reconstruction, not a second free grammar. -/
noncomputable def vonMangoldtReconstructedGrammar (n k : ℕ) : RhGap.CompleteGrammarBlock n k :=
  RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
    RhGap.zerosPrimeGap n k

/-- Exact zero-channel -> arithmetic weighted count lock. -/
theorem vonMangoldt_weighted_count_lock {x : ℝ} (hx : 2 ≤ x) :
    RhGap.zerosWeightedCount x =
      RhGap.PiWeighted x (RhGap.canonicalPiCutoff x) :=
  RhGap.zeros_weighted_count_eq_arithmetic_weighted_count hx

/-- Exact zero-channel -> real prime counting lock. -/
theorem vonMangoldt_real_prime_count_lock {x : ℝ} (hx : 2 ≤ x) :
    RhGap.zerosPrimeCountReal x = RhGap.piReal x :=
  RhGap.zerosPrimeCountReal_eq_piReal hx

/-- Exact zero-channel -> integer prime count lock. -/
theorem vonMangoldt_prime_count_lock (n : ℕ) :
    RhGap.zerosPrimeCount n = RhGap.piCount n :=
  RhGap.zeros_prime_count_eq_prime_count n

/-- Exact zero-channel -> prime position lock. -/
theorem vonMangoldt_prime_position_lock (n : ℕ) :
    RhGap.zerosPrimePosition n = RhGap.p n :=
  RhGap.zeros_prime_positions_eq_prime_positions n

/-- Exact zero-channel -> prime gap lock. -/
theorem vonMangoldt_prime_gap_lock (n : ℕ) :
    RhGap.zerosPrimeGap n = RhGap.gnat n :=
  RhGap.zeros_prime_gaps_eq_prime_gaps n

/-- THE grammar lock: the object reconstructed through the zero/von-Mangoldt channel is
exactly the actual canonical prime grammar, as a structure equality. -/
theorem vonMangoldt_grammar_lock (n k : ℕ) :
    vonMangoldtReconstructedGrammar n k = canonicalPrimeGrammar n k := by
  exact RhGap.zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k

/-- Positions are therefore fixed by the actual prime history. -/
theorem vonMangoldt_grammar_positions_lock (n k : ℕ) (i : Fin k) :
    (vonMangoldtReconstructedGrammar n k).positions i
      = (canonicalPrimeGrammar n k).positions i :=
  RhGap.zero_prime_positions_eq_all_positions n k i

/-- Gaps are fixed by the actual prime history. -/
theorem vonMangoldt_grammar_gaps_lock (n k : ℕ) (i : Fin k) :
    (vonMangoldtReconstructedGrammar n k).gaps i
      = (canonicalPrimeGrammar n k).gaps i :=
  RhGap.zero_prime_gaps_eq_all_positions n k i

/-- Transform6 transitions are fixed by the actual prime history. -/
theorem vonMangoldt_grammar_transitions_lock (n k : ℕ) (i : Fin k) :
    (vonMangoldtReconstructedGrammar n k).transitions i
      = (canonicalPrimeGrammar n k).transitions i :=
  RhGap.zero_prime_transitions_eq_all_positions n k i

/-- Pattern is fixed by the actual prime history. -/
theorem vonMangoldt_grammar_pattern_lock (n k : ℕ) :
    (vonMangoldtReconstructedGrammar n k).pattern
      = (canonicalPrimeGrammar n k).pattern :=
  RhGap.zero_prime_pattern_object_eq_all_positions_all_lengths n k

/-- Family is fixed by the actual prime history. -/
theorem vonMangoldt_grammar_family_lock (n k : ℕ) (i : Fin k) :
    (vonMangoldtReconstructedGrammar n k).family i
      = (canonicalPrimeGrammar n k).family i :=
  RhGap.zero_prime_family_eq_all_positions_all_lengths n k i

/-- Entry and exit are fixed, not tunable parameters. -/
theorem vonMangoldt_grammar_boundary_lock (n k : ℕ) :
    (vonMangoldtReconstructedGrammar n k).entry
        = (canonicalPrimeGrammar n k).entry
      ∧ (vonMangoldtReconstructedGrammar n k).exitState
        = (canonicalPrimeGrammar n k).exitState :=
  ⟨RhGap.zero_prime_entry_eq n k, RhGap.zero_prime_exit_eq n k⟩

/-- Ordered transition/pattern/family history is fixed. -/
theorem vonMangoldt_grammar_order_lock (n k : ℕ) :
    (vonMangoldtReconstructedGrammar n k).transitionOrder
        = (canonicalPrimeGrammar n k).transitionOrder
      ∧ (vonMangoldtReconstructedGrammar n k).patternOrder
        = (canonicalPrimeGrammar n k).patternOrder
      ∧ (vonMangoldtReconstructedGrammar n k).familyOrder
        = (canonicalPrimeGrammar n k).familyOrder :=
  ⟨RhGap.zero_prime_transition_order_eq n k,
    RhGap.zero_prime_pattern_order_eq n k,
    RhGap.zero_prime_family_order_eq n k⟩

/-- Exact Chebyshev/von-Mangoldt increment lock on a real cell. -/
theorem vonMangoldt_cell_lock {L R : ℝ} (hL : 2 ≤ L) (hR : 2 ≤ R) :
    RhGap.e44RecoveredDeltaPsi L R = (RhGap.e44DeltaPsi L R : ℂ) :=
  RhGap.e44RecoveredDeltaPsi_eq_deltaPsi hL hR

/-- The canonical prime grammar admits no mutation parameter at all in this rebuild. -/
theorem prime_grammar_is_not_free (n k : ℕ) :
    vonMangoldtReconstructedGrammar n k =
      RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat n k :=
  vonMangoldt_grammar_lock n k

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.vonMangoldt_weighted_count_lock
#print axioms RhGap.ScientificRebuild20260828.vonMangoldt_real_prime_count_lock
#print axioms RhGap.ScientificRebuild20260828.vonMangoldt_prime_count_lock
#print axioms RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock
#print axioms RhGap.ScientificRebuild20260828.vonMangoldt_prime_gap_lock
#print axioms RhGap.ScientificRebuild20260828.vonMangoldt_grammar_lock
#print axioms RhGap.ScientificRebuild20260828.vonMangoldt_cell_lock
