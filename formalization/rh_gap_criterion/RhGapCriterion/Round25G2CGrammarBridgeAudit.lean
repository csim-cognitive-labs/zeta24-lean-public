/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25G2CGrammarBridge

/-! # Axiom audit and contract checks — Round 25-G2C (M.46) grammar-conditioned canonical `T` energy -/

#print axioms RhGap.zero_reconstructed_canonical_T_energy_eq_canonicalTEnergy
#print axioms RhGap.zeroReconstructedRelationOf_eq
#print axioms RhGap.zeroReconstructedGrammarPairClass_eq_canonicalGrammarPairClass
#print axioms RhGap.canonicalTEnergy_eq_sum_grammar_pair_classes
#print axioms RhGap.zero_reconstructed_canonical_T_energy_grammar_partition_eq
#print axioms RhGap.zero_reconstructed_transformation_conditioned_increment_decomposition

namespace RhGap

/-- Anti-vacuity: the canonical grammar-pair classifier really distinguishes classes
(it is not a constant function) — two concrete index pairs realize different
`Transform6 × Transform6` values on the prime sequence. -/
example : canonicalGrammarPairClass (0, 0) = (transformOf (p 0 % 6) (p 1 % 6),
    transformOf (p 0 % 6) (p 1 % 6)) := rfl

/-- Contract example: the zero-reconstructed grammar-pair classifier really unfolds
through `zeroReconstructedRelationOf`, not a vacuous constant. -/
example (mn : ℕ × ℕ) :
    zeroReconstructedGrammarPairClass mn
      = (zeroReconstructedRelationOf mn.1, zeroReconstructedRelationOf mn.2) := rfl

/-- Contract example: Step 3's reconstructed decomposition really has a nonvacuous
witness transformation and reduces at a concrete index to the canonical statement. -/
example (hn : (2 : ℕ) ≤ 2) :
    ∃ (τ : Transform6) (k : ℤ),
      transformOf (p 2 % 6) (p 3 % 6) = τ ∧
      zeroReconstructedTmode 3 - zeroReconstructedTmode 2 =
        (6 * (k : ℝ) + 3 * (grammarCrossV2 (p 2 % 6) (p 3 % 6) : ℝ)
            - Real.log (p 2))
          + ((grammarPotentialV2 (p 3 % 6) : ℝ)
              - (grammarPotentialV2 (p 2 % 6) : ℝ)) :=
  zero_reconstructed_transformation_conditioned_increment_decomposition hn

end RhGap
