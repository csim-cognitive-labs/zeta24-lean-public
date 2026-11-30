/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# CHEBYSHEV ET VON MANGOLDT — RIGIDITÉ DE M

Chebyshev/von Mangoldt rigidifient l'histoire première canonique et la reconstruction EncZ.
Ils ne sélectionnent ni zéro, ni contact, ni centre, ni étage.
-/
import RiemannHypothesisProof.PrimeHistory
import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar

namespace RiemannHypothesisProof

open Finset

noncomputable def ChebyshevRelation (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (x + 1), VonMangoldtWeight n

noncomputable def VonMangoldtRelation (n : ℕ) : ℝ := VonMangoldtWeight n

/-- Détection exacte des puissances premières dans la comptabilité von Mangoldt. -/
theorem VonMangoldtRelationDeterminesPrimePresence (n : ℕ) :
    VonMangoldtRelation n ≠ 0 ↔ IsPrimePow n :=
  ArithmeticFunction.vonMangoldt_ne_zero_iff

/-- Sur un premier canonique le poids est `log p`. -/
theorem VonMangoldtRelationDeterminesPrimePosition (n : ℕ) :
    VonMangoldtRelation (PrimeAtIndex n) = Real.log (PrimeAtIndex n) :=
  ArithmeticFunction.vonMangoldt_apply_prime (PrimeAtIndexIsPrime n)

/-- Variation locale exacte de Chebyshev. -/
theorem ChebyshevRelationDeterminesLocalArithmeticVariation (x : ℕ) :
    ChebyshevRelation (x + 1) - ChebyshevRelation x = VonMangoldtWeight (x + 1) := by
  unfold ChebyshevRelation
  rw [Finset.sum_range_succ]
  ring

/-- Le canal zéro reconstruit exactement le comptage premier. -/
theorem VonMangoldtReconstructsPrimeCount (n : ℕ) :
    RhGap.zerosPrimeCount n = PrimeCount n := by
  exact RhGap.ScientificRebuild20260828.vonMangoldt_prime_count_lock n

/-- Le canal zéro reconstruit exactement les positions premières. -/
theorem VonMangoldtReconstructsPrimePosition (n : ℕ) :
    RhGap.zerosPrimePosition n = PrimeAtIndex n := by
  exact RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock n

/-- Le canal zéro reconstruit exactement chaque gap grammatical. -/
theorem VonMangoldtReconstructsGapForPrime (n : ℕ) :
    RhGap.zerosPrimeGap n = GapForPrime n := by
  exact RhGap.ScientificRebuild20260828.vonMangoldt_prime_gap_lock n

/-- EncZ/M : égalité de structure complète, pas façade `rfl`. -/
theorem VonMangoldtReconstructsWholePrimeGrammar (n k : ℕ) :
    RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar n k = PrimeGrammarAt n k :=
  RhGap.ScientificRebuild20260828.vonMangoldt_grammar_lock n k

/-- Projections exactes de la même égalité de structure. -/
theorem VonMangoldtReconstructsPrimeGrammarGap (n k : ℕ) (i : Fin k) :
    (RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar n k).gaps i
      = (PrimeGrammarAt n k).gaps i :=
  RhGap.ScientificRebuild20260828.vonMangoldt_grammar_gaps_lock n k i

theorem VonMangoldtReconstructsPrimeGrammarTransition (n k : ℕ) (i : Fin k) :
    (RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar n k).transitions i
      = (PrimeGrammarAt n k).transitions i :=
  RhGap.ScientificRebuild20260828.vonMangoldt_grammar_transitions_lock n k i

theorem VonMangoldtReconstructsPrimeGrammarPattern (n k : ℕ) :
    (RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar n k).pattern
      = (PrimeGrammarAt n k).pattern :=
  RhGap.ScientificRebuild20260828.vonMangoldt_grammar_pattern_lock n k

theorem VonMangoldtReconstructsPrimeGrammarFamily (n k : ℕ) (i : Fin k) :
    (RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar n k).family i
      = (PrimeGrammarAt n k).family i :=
  RhGap.ScientificRebuild20260828.vonMangoldt_grammar_family_lock n k i

/-- Von Mangoldt ne permet aucune autre suite de premiers portant les mêmes poids. -/
theorem VonMangoldtRelationRigidifiesPrimeHistory (f : ℕ → ℕ)
    (hf : ∀ n, Nat.Prime (f n))
    (hw : ∀ n, VonMangoldtRelation (f n) = VonMangoldtRelation (PrimeHistory n)) :
    f = PrimeHistory := by
  funext n
  have hlog : Real.log (f n) = Real.log (PrimeAtIndex n) := by
    have h1 : VonMangoldtRelation (f n) = Real.log (f n) :=
      ArithmeticFunction.vonMangoldt_apply_prime (hf n)
    have h2 : VonMangoldtRelation (PrimeHistory n) = Real.log (PrimeAtIndex n) :=
      ArithmeticFunction.vonMangoldt_apply_prime (PrimeAtIndexIsPrime n)
    rw [← h1, ← h2]
    exact hw n
  have hp1 : (0 : ℝ) < (f n : ℝ) := by exact_mod_cast (hf n).pos
  have hp2 : (0 : ℝ) < (PrimeAtIndex n : ℝ) := by exact_mod_cast (PrimeAtIndexIsPrime n).pos
  have heq : (f n : ℝ) = (PrimeAtIndex n : ℝ) := by
    rw [← Real.exp_log hp1, ← Real.exp_log hp2, hlog]
  exact_mod_cast heq

end RiemannHypothesisProof
