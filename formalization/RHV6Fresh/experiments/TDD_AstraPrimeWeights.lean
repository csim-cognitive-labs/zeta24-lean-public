/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.GeneratedFrequency

/-! Exact coefficient recovery for every representation of the complete prime signal.
This records support and weights; it makes no radial claim. -/
namespace RHV6Fresh.AstraPrimeWeights

open RHV3Lean

theorem nonzero_weight_is_exact_zero_residue {ι : Type*}
    (Rep : PrimeSignalRepresentation ι) (i : ι) (hweight : Rep.weight i ≠ 0) :
    IsNontrivialZetaZero (Rep.point i) ∧
      ∃ ρ : ExplicitIndex, Rep.point i = (ρ : ℂ) ∧
        Rep.weight i = -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) := by
  let S := Rep.toSpectral
  have hzero : IsNontrivialZetaZero (Rep.point i) := by
    by_contra h
    exact hweight (S.no_intruder i h)
  let ρ : ExplicitIndex := ⟨Rep.point i, hzero⟩
  obtain ⟨j, hpoint, hcoeff⟩ := S.contains_member ρ
  have hij : j = i := Rep.injective (hpoint.trans rfl)
  subst j
  exact ⟨hzero, ρ, hpoint, hcoeff⟩

/-- The active support of a complete arithmetic representation is exactly the
nontrivial zero set.  This eliminates arbitrary extra support and zero-weight
choices, but does not constrain the real part of a point already in that set. -/
theorem active_support_iff_zero {ι : Type*}
    (Rep : PrimeSignalRepresentation ι) (i : ι) :
    Rep.weight i ≠ 0 ↔ IsNontrivialZetaZero (Rep.point i) := by
  constructor
  · intro hw
    exact (nonzero_weight_is_exact_zero_residue Rep i hw).1
  · intro hz
    let ρ : ExplicitIndex := ⟨Rep.point i, hz⟩
    obtain ⟨j, hpoint, hcoeff⟩ := Rep.toSpectral.contains_member ρ
    have hij : j = i := Rep.injective (hpoint.trans rfl)
    subst j
    change Rep.weight i = -(zetaZeroMultiplicity (Rep.point i) : ℂ) at hcoeff
    have hcoeff' : Rep.weight i = -(zetaZeroMultiplicity (Rep.point i) : ℂ) := by
      simpa [ρ] using hcoeff
    rw [hcoeff', neg_ne_zero]
    exact_mod_cast (zetaZeroMultiplicity_pos hz.1).ne'

#print axioms nonzero_weight_is_exact_zero_residue
#print axioms active_support_iff_zero

end RHV6Fresh.AstraPrimeWeights
