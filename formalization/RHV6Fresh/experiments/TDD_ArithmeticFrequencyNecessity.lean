/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.GeneratedFrequency
import RHV6Fresh.Terminal.CanonicalEnumeration

/-! Global frequency demand from the existing arithmetic non-analyticity proof.
No strict growth assertion for each member, no ON selection. -/
namespace RHV6Fresh.RootCause
open RHV3Lean

theorem explicit_frequencies_unbounded (B : ℝ) :
    ∃ σ : ExplicitIndex, B < |(σ : ℂ).im| := by
  by_contra h
  push Not at h
  have hf : (Set.univ : Set ExplicitIndex).Finite := by
    apply Set.Finite.of_finite_image (f := fun σ : ExplicitIndex => (σ : ℂ))
      ((nontrivialZetaZerosByHeight_finite (B + 1)).subset ?_)
      (Set.injOn_of_injective Subtype.coe_injective)
    rintro _ ⟨σ, _, rfl⟩
    exact ⟨σ.property, lt_of_le_of_lt (h σ) (by linarith)⟩
  haveI : Finite ExplicitIndex := Set.finite_univ_iff.mp hf
  haveI : Infinite ExplicitIndex := explicitIndex_infinite
  exact not_finite ExplicitIndex

/-- The arithmetic remainder requires frequencies beyond every cutoff in every
admissible representation, by spectral uniqueness and the arithmetic proof of
infinite support. This is not a per-prime or per-successor growth law. -/
theorem arithmetic_frequencies_unbounded (B : ℝ) :
    ∃ T : ℝ, B < T ∧ ArithmeticFrequency T := by
  obtain ⟨σ, hσ⟩ := explicit_frequencies_unbounded B
  refine ⟨rZeroHeight (indexUpper σ).1, ?_, arithmeticFrequency_of_zero _⟩
  rwa [(explicitIndex_upper_readings σ).1]

end RHV6Fresh.RootCause
#print axioms RHV6Fresh.RootCause.explicit_frequencies_unbounded
#print axioms RHV6Fresh.RootCause.arithmetic_frequencies_unbounded
