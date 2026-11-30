/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26B4ConstellationReflectionInvolution
import RhGapCriterion.P4Port.IEANTN.KadiriZeroCounting
import RhGapCriterion.Round26CLMonotoneDefectGate

/-!
# Round 26-CM — the Hardy-Z defect as the existing right-half `N'` counter

No new semantic observable is introduced here.  The carrier is exactly the existing
`riemannZeta.zeroes_rect` and the counter is exactly the existing
`riemannZeta.N' (1/2) T`.

The goal of this file is only to remove the formerly abstract status of the positive-height
off-line defect: by the already compiled reflection-conjugation involution, every off-line
positive-height zero has exactly one representative on the strict right half of the critical
strip, with the same height and multiplicity.

This file must not be interpreted as a proof that this counter vanishes.  In particular it does
not assume `W = 0`, `N = N0`, bounded/sublinear defect, cofinal resets, or any critical-line
statement.
-/

open Complex Finset
open scoped BigOperators

noncomputable section

namespace RhGap

/-- Exact alias of the already existing right-half positive-height zeta rectangle. -/
abbrev rightHalfPositiveZeros (T : ℝ) : Set ℂ :=
  riemannZeta.zeroes_rect (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)

/-- The strict right-half positive-height rectangle is finite, by restriction from the already
compiled finite critical-strip rectangle. -/
theorem rightHalfPositiveZeros_finite (T : ℝ) :
    (rightHalfPositiveZeros T).Finite := by
  apply Set.Finite.subset (Kadiri.zeroes_rect_Ioo_critical_positive_height_finite T)
  intro z hz
  rcases hz with ⟨hre, him, hzeta⟩
  exact ⟨⟨by linarith [hre.1], hre.2⟩, him, hzeta⟩

/-- The finite support of the existing right-half positive-height zeta rectangle. -/
noncomputable def rightHalfPositiveZerosFinset (T : ℝ) : Finset ℂ :=
  (rightHalfPositiveZeros_finite T).toFinset

/-- Every member of the right-half rectangle has strictly positive analytic order. -/
theorem rightHalfPositiveZero_order_pos {T : ℝ}
    (ρ : rightHalfPositiveZeros T) :
    0 < riemannZeta.order (ρ : ℂ) := by
  let ρall : riemannZeta.zeroes_rect (.univ : Set ℝ) (Set.Ioo 0 T) :=
    ⟨(ρ : ℂ), Set.mem_univ _, ρ.property.2.1, ρ.property.2.2⟩
  exact Kadiri.riemannZeta_order_pos_positiveHeightZero ρall

/-- `N'(1/2,T)` is literally the finite sum of the positive integer zero orders in the
right-half rectangle. -/
theorem nprime_half_eq_finite_order_sum (T : ℝ) :
    riemannZeta.N' (1 / 2) T =
      ∑ ρ ∈ rightHalfPositiveZerosFinset T, (riemannZeta.order ρ : ℝ) := by
  classical
  haveI : Finite (rightHalfPositiveZeros T) :=
    Set.finite_coe_iff.mpr (rightHalfPositiveZeros_finite T)
  letI : Fintype (rightHalfPositiveZeros T) := Fintype.ofFinite (rightHalfPositiveZeros T)
  unfold riemannZeta.N' riemannZeta.zeroes_sum rightHalfPositiveZerosFinset
  rw [tsum_fintype]
  simp only [Pi.one_apply, one_mul]
  trans ∑ ρ ∈ (rightHalfPositiveZeros T).toFinset, (riemannZeta.order ρ : ℝ)
  · exact Finset.sum_set_coe (rightHalfPositiveZeros T)
      (f := fun ρ => (riemannZeta.order ρ : ℝ))
  · rw [Set.Finite.toFinset_eq_toFinset]

/-- The existing right-half counter is non-negative unconditionally. -/
theorem nprime_half_nonneg (T : ℝ) :
    0 ≤ riemannZeta.N' (1 / 2) T := by
  classical
  rw [nprime_half_eq_finite_order_sum]
  apply Finset.sum_nonneg
  intro ρ hρ
  have hρrect : ρ ∈ rightHalfPositiveZeros T := by
    simpa [rightHalfPositiveZerosFinset] using
      (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
  exact_mod_cast (le_of_lt (rightHalfPositiveZero_order_pos ⟨ρ, hρrect⟩))

/-- Since every zero order in the finite right-half rectangle is strictly positive, the
existing `N'` counter vanishes exactly when that rectangle has empty support. -/
theorem nprime_half_eq_zero_iff_isEmpty (T : ℝ) :
    riemannZeta.N' (1 / 2) T = 0 ↔ IsEmpty (rightHalfPositiveZeros T) := by
  classical
  haveI : Finite (rightHalfPositiveZeros T) :=
    Set.finite_coe_iff.mpr (rightHalfPositiveZeros_finite T)
  letI := Fintype.ofFinite (rightHalfPositiveZeros T)
  constructor
  · intro hzero
    refine ⟨?_⟩
    intro ρ
    have hsum_pos :
        0 < ∑ η ∈ rightHalfPositiveZerosFinset T,
          (riemannZeta.order η : ℝ) := by
      apply Finset.sum_pos
      · intro η hη
        have hηrect : η ∈ rightHalfPositiveZeros T := by
          simpa [rightHalfPositiveZerosFinset] using
            (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := η)).mp hη
        exact_mod_cast rightHalfPositiveZero_order_pos ⟨η, hηrect⟩
      · exact ⟨(ρ : ℂ), by
          change (ρ : ℂ) ∈ (rightHalfPositiveZeros_finite T).toFinset
          exact (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := (ρ : ℂ))).mpr
            ρ.property⟩
    have hcounter_pos : 0 < riemannZeta.N' (1 / 2) T := by
      rw [nprime_half_eq_finite_order_sum]
      exact hsum_pos
    linarith
  · intro hempty
    haveI : IsEmpty (rightHalfPositiveZeros T) := hempty
    rw [nprime_half_eq_finite_order_sum]
    apply Finset.sum_eq_zero
    intro ρ hρ
    have hρrect : ρ ∈ rightHalfPositiveZeros T := by
      simpa [rightHalfPositiveZerosFinset] using
        (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
    exfalso
    exact isEmptyElim (⟨ρ, hρrect⟩ : rightHalfPositiveZeros T)

/-- Every positive-height off-line non-trivial zero has a representative in the strict
right-half rectangle: itself if it is on the right, its reflection-conjugate if it is on the
left. -/
theorem offline_positive_zero_yields_rightHalf
    {T : ℝ} {ρ : ℂ}
    (hρ : IsNontrivialZetaZero ρ)
    (hIm0 : 0 < ρ.im) (hImT : ρ.im < T)
    (hoff : ρ.re ≠ 1 / 2) :
    Nonempty (rightHalfPositiveZeros T) := by
  let z : {ρ : ℂ // IsNontrivialZetaZero ρ} := ⟨ρ, hρ⟩
  have hstrip := isNontrivialZetaZero_re_mem_Ioo hρ
  rcases lt_or_gt_of_ne hoff with hleft | hright
  · let rz := reflectConjZero z
    have hre_rz : (1 / 2 : ℝ) < (rz : ℂ).re := by
      rw [reflectConjZero_re]
      dsimp [z]
      linarith
    have hstrip_rz := isNontrivialZetaZero_re_mem_Ioo rz.property
    have him_rz : (rz : ℂ).im ∈ Set.Ioo (0 : ℝ) T := by
      rw [reflectConjZero_im]
      dsimp [z]
      exact ⟨hIm0, hImT⟩
    exact ⟨⟨(rz : ℂ), ⟨hre_rz, hstrip_rz.2⟩, him_rz, rz.property.1⟩⟩
  · exact ⟨⟨ρ, ⟨hright, hstrip.2⟩, ⟨hIm0, hImT⟩, hρ.1⟩⟩

/-- Empty right-half support is exactly the bounded positive-height critical-line property.
This is an equivalence/bridge, not a premise allowed for a later proof. -/
theorem rightHalf_isEmpty_iff_bounded_critical_line (T : ℝ) :
    IsEmpty (rightHalfPositiveZeros T) ↔
      ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
        0 < ρ.im → ρ.im < T → ρ.re = 1 / 2 := by
  constructor
  · intro hempty ρ hρ hIm0 hImT
    by_contra hoff
    obtain ⟨η⟩ := offline_positive_zero_yields_rightHalf hρ hIm0 hImT hoff
    exact hempty.false η
  · intro hline
    refine ⟨?_⟩
    intro η
    have hstrip : (η : ℂ).re ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [η.property.1.1], η.property.1.2⟩
    have hnon : IsNontrivialZetaZero (η : ℂ) := by
      exact (canonicalNontrivialZeroEquivKadiri.symm
        ⟨(η : ℂ), hstrip, Set.mem_univ _, η.property.2.2⟩).property
    have hηline := hline (η : ℂ) hnon η.property.2.1.1 η.property.2.1.2
    linarith [η.property.1.1]

/-- Exact collapse of the previous two bridges: the existing analytic counter
`N'(1/2,T)` vanishes iff all positive-height non-trivial zeros below `T` lie on the critical
line.  This theorem is target-equivalent on the bounded window and therefore must never be used
as an unproved hypothesis. -/
theorem nprime_half_eq_zero_iff_bounded_critical_line (T : ℝ) :
    riemannZeta.N' (1 / 2) T = 0 ↔
      ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
        0 < ρ.im → ρ.im < T → ρ.re = 1 / 2 := by
  exact (nprime_half_eq_zero_iff_isEmpty T).trans
    (rightHalf_isEmpty_iff_bounded_critical_line T)

/-- Exact natural-valued wrapper over the same right-half rectangle.  This is not a new
observable: its real cast is immediately proved to be the existing `riemannZeta.N' (1/2,T)`. -/
noncomputable def rightHalfMultiplicityNat (T : ℝ) : ℕ :=
  ∑ ρ ∈ rightHalfPositiveZerosFinset T, Int.toNat (riemannZeta.order ρ)

/-- The natural wrapper is exactly the existing right-half analytic counter. -/
theorem rightHalfMultiplicityNat_cast_eq_nprime_half (T : ℝ) :
    (rightHalfMultiplicityNat T : ℝ) = riemannZeta.N' (1 / 2) T := by
  classical
  rw [nprime_half_eq_finite_order_sum, rightHalfMultiplicityNat, Nat.cast_sum]
  symm
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hρrect : ρ ∈ rightHalfPositiveZeros T := by
    simpa [rightHalfPositiveZerosFinset] using
      (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
  have hnonneg : 0 ≤ riemannZeta.order ρ :=
    le_of_lt (rightHalfPositiveZero_order_pos ⟨ρ, hρrect⟩)
  exact_mod_cast (Int.toNat_of_nonneg hnonneg).symm

/-- Strict-height support is monotone in the upper boundary. -/
theorem rightHalfPositiveZerosFinset_mono {T U : ℝ} (hTU : T ≤ U) :
    rightHalfPositiveZerosFinset T ⊆ rightHalfPositiveZerosFinset U := by
  intro ρ hρ
  have hρrect : ρ ∈ rightHalfPositiveZeros T := by
    simpa [rightHalfPositiveZerosFinset] using
      (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite T) (a := ρ)).mp hρ
  rcases hρrect with ⟨hre, him, hzeta⟩
  have hρrectU : ρ ∈ rightHalfPositiveZeros U :=
    ⟨hre, ⟨him.1, lt_of_lt_of_le him.2 hTU⟩, hzeta⟩
  simpa [rightHalfPositiveZerosFinset] using
    (Set.Finite.mem_toFinset (rightHalfPositiveZeros_finite U) (a := ρ)).mpr hρrectU

/-- The exact natural multiplicity wrapper is monotone in the height cutoff. -/
theorem rightHalfMultiplicityNat_mono {T U : ℝ} (hTU : T ≤ U) :
    rightHalfMultiplicityNat T ≤ rightHalfMultiplicityNat U := by
  classical
  unfold rightHalfMultiplicityNat
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (rightHalfPositiveZerosFinset_mono hTU)
    (fun ρ _ _ => Nat.zero_le (Int.toNat (riemannZeta.order ρ)))

/-- Natural-height right-half defect is a monotone integer sequence. -/
theorem rightHalfMultiplicityNat_natHeight_monotone :
    Monotone (fun n : ℕ => rightHalfMultiplicityNat ((n : ℕ) : ℝ)) := by
  intro m n hmn
  exact rightHalfMultiplicityNat_mono (by exact_mod_cast hmn)

/-- CL instantiated on the actual zeta-defined right-half `N'` defect at natural heights.
This is only the abstract lower-bound gate applied to the exact wrapper; it does not assert that
the defect is zero. -/
theorem nprime_natHeight_positive_forces_linear_cumulative_lower_bound
    (n0 L : ℕ)
    (hpos : 1 ≤ rightHalfMultiplicityNat ((n0 : ℕ) : ℝ)) :
    2 * L ≤
      ∑ j ∈ Finset.range L,
        2 * rightHalfMultiplicityNat (((n0 + j : ℕ) : ℝ)) :=
  monotone_positive_defect_forces_linear_cumulative_lower_bound
    (fun n : ℕ => rightHalfMultiplicityNat ((n : ℕ) : ℝ))
    rightHalfMultiplicityNat_natHeight_monotone n0 L hpos

end RhGap

#check RhGap.rightHalfPositiveZeros_finite
#check RhGap.rightHalfPositiveZero_order_pos
#check RhGap.nprime_half_eq_finite_order_sum
#check RhGap.nprime_half_nonneg
#check RhGap.nprime_half_eq_zero_iff_isEmpty
#check RhGap.offline_positive_zero_yields_rightHalf
#check RhGap.rightHalf_isEmpty_iff_bounded_critical_line
#check RhGap.nprime_half_eq_zero_iff_bounded_critical_line
#check RhGap.rightHalfMultiplicityNat
#check RhGap.rightHalfMultiplicityNat_cast_eq_nprime_half
#check RhGap.rightHalfPositiveZerosFinset_mono
#check RhGap.rightHalfMultiplicityNat_mono
#check RhGap.rightHalfMultiplicityNat_natHeight_monotone
#check RhGap.nprime_natHeight_positive_forces_linear_cumulative_lower_bound

#print axioms RhGap.rightHalfPositiveZeros_finite
#print axioms RhGap.rightHalfPositiveZero_order_pos
#print axioms RhGap.nprime_half_eq_finite_order_sum
#print axioms RhGap.nprime_half_nonneg
#print axioms RhGap.nprime_half_eq_zero_iff_isEmpty
#print axioms RhGap.offline_positive_zero_yields_rightHalf
#print axioms RhGap.rightHalf_isEmpty_iff_bounded_critical_line
#print axioms RhGap.nprime_half_eq_zero_iff_bounded_critical_line
#print axioms RhGap.rightHalfMultiplicityNat_cast_eq_nprime_half
#print axioms RhGap.rightHalfPositiveZerosFinset_mono
#print axioms RhGap.rightHalfMultiplicityNat_mono
#print axioms RhGap.rightHalfMultiplicityNat_natHeight_monotone
#print axioms RhGap.nprime_natHeight_positive_forces_linear_cumulative_lower_bound
