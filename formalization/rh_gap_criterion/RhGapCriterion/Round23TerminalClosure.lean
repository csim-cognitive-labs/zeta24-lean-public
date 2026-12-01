/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroPrimeTerminalReconstruction
import RhGapCriterion.PrimeDeterminesZetaAndZeros

/-!
# Round 23 terminal closure
-/

noncomputable section

namespace RhGap

theorem round23_zero_prime_gap_reconstruction :
  (
    ∀ x : ℝ, 2 ≤ x →
      zerosWeightedCount x =
        PiWeighted x (canonicalPiCutoff x)
  )
  ∧
  (
    ∀ n : ℕ,
      zerosPrimeCount n = piCount n
  )
  ∧
  (
    ∀ n : ℕ,
      zerosPrimePosition n = p n
  )
  ∧
  (
    ∀ n : ℕ,
      zerosPrimeGap n = gnat n
  )
  ∧
  (
    ∀ F : ℂ → ℂ,
      IsPrimeDeterminedZetaContinuation F →
        Set.EqOn F riemannZeta
          (({1} : Set ℂ)ᶜ)
  )
  ∧
  (
    ∀ F : ℂ → ℂ,
      IsPrimeDeterminedZetaContinuation F →
        SameNontrivialZeroMultiset F
  ) := by
  constructor
  · intro x hx
    exact zeros_weighted_count_eq_arithmetic_weighted_count hx
  constructor
  · intro n
    exact zeros_prime_count_eq_prime_count n
  constructor
  · intro n
    exact zeros_prime_positions_eq_prime_positions n
  constructor
  · intro n
    exact zeros_prime_gaps_eq_prime_gaps n
  constructor
  · intro F hF
    exact primes_determine_zeta_meromorphic_continuation F hF
  · intro F hF
    exact primes_determine_nontrivial_zero_multiset F hF

end RhGap

