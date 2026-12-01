/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# RECONSTRUCTION EXACTE DEPUIS LES VRAIS ZÉROS — EncZ = M

Le canal zéro→premier existe déjà dans le corpus et part de la source complète des vrais zéros.
Ce fichier ne redéfinit pas ce canal : il réexpose positions, gaps et grammaire complète.
-/
import RiemannHypothesisProof.PrimeGrammarStrictPositivity
import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar
import RhGapCriterion.ZeroPrimeTerminalReconstruction

noncomputable section

namespace RiemannHypothesisProof

noncomputable def PrimeHistoryFromZeros (n : ℕ) : ℕ := RhGap.zerosPrimePosition n
noncomputable def WeightedPrimeCountFromZeros (x : ℝ) : ℝ := RhGap.zerosWeightedCount x
noncomputable def PrimeCountFromZeros (n : ℕ) : ℕ := RhGap.zerosPrimeCount n
noncomputable def GapForPrimeFromZeros (n : ℕ) : ℕ := RhGap.zerosPrimeGap n

/-- EncZ complet sur un bloc : objet canonique déjà construit depuis `zerosPrime*`. -/
noncomputable def PrimeGrammarFromZeros (n k : ℕ) : RhGap.CompleteGrammarBlock n k :=
  RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar n k

theorem ZerosReconstructWeightedPrimeCount {x : ℝ} (hx : 2 ≤ x) :
    WeightedPrimeCountFromZeros x = RhGap.PiWeighted x (RhGap.canonicalPiCutoff x) :=
  RhGap.zeros_weighted_count_eq_arithmetic_weighted_count hx

theorem ZerosReconstructPrimeCount (n : ℕ) : PrimeCountFromZeros n = PrimeCount n :=
  RhGap.zeros_prime_count_eq_prime_count n

theorem ZerosReconstructPrimePositions (n : ℕ) : PrimeHistoryFromZeros n = PrimeAtIndex n :=
  RhGap.zeros_prime_positions_eq_prime_positions n

theorem ZerosReconstructGapForPrime (n : ℕ) :
    GapForPrimeFromZeros n = GapForPrime n :=
  RhGap.zeros_prime_gaps_eq_prime_gaps n

/-- EncZ=M, égalité de structure complète et inconditionnelle. -/
theorem ZerosReconstructWholePrimeGrammar (n k : ℕ) :
    PrimeGrammarFromZeros n k = PrimeGrammarAt n k :=
  RhGap.ScientificRebuild20260828.vonMangoldt_grammar_lock n k

theorem PrimeHistoryFromZerosEqualsPrimeHistory : PrimeHistoryFromZeros = PrimeHistory :=
  funext ZerosReconstructPrimePositions

/-- Projections de la même égalité, pas de nouvelles définitions. -/
theorem ZerosReconstructTransitionForPrime (n k : ℕ) (i : Fin k) :
    (PrimeGrammarFromZeros n k).transitions i = TransitionForPrime n k i := by
  rw [ZerosReconstructWholePrimeGrammar]
  rfl

theorem ZerosReconstructPatternForPrime (n k : ℕ) :
    (PrimeGrammarFromZeros n k).pattern = PatternForPrime n k := by
  rw [ZerosReconstructWholePrimeGrammar]
  rfl

theorem ZerosReconstructFamilyForPrime (n k : ℕ) (i : Fin k) :
    (PrimeGrammarFromZeros n k).family i = FamilyForPrime n k i := by
  rw [ZerosReconstructWholePrimeGrammar]
  rfl

theorem ZerosReconstructTransitionOrderForPrime (n k : ℕ) :
    (PrimeGrammarFromZeros n k).transitionOrder = TransitionOrderForPrime n k := by
  rw [ZerosReconstructWholePrimeGrammar]
  rfl

/-- La lecture issue des zéros ne peut fusionner deux positions premières distinctes. -/
theorem PrimeHistoryFromZerosPreservesDistinctPrimePositions {m n : ℕ} (h : m ≠ n) :
    PrimeHistoryFromZeros m ≠ PrimeHistoryFromZeros n := by
  rw [ZerosReconstructPrimePositions, ZerosReconstructPrimePositions]
  exact fun hc => h (PrimeAtIndexIsInjective hc)

/-- Chaque gap EncZ est strictement positif parce qu'il est exactement le gap M correspondant. -/
theorem PrimeHistoryFromZerosInheritsStrictPositivity (n : ℕ) :
    0 < GapForPrimeFromZeros n := by
  rw [ZerosReconstructGapForPrime]
  exact GapForPrime_pos n

end RiemannHypothesisProof
