/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round23TerminalClosure

/-!
# Contract checks for Round 23 terminal closure
-/

noncomputable section

namespace RhGap

example :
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
  ) :=
  round23_zero_prime_gap_reconstruction

end RhGap

