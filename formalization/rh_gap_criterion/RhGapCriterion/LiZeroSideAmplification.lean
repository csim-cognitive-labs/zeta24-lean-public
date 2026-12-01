/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import RhGapCriterion.P4Port.Analysis.SpecialFunctions.CompletedXi
import RhGapCriterion.Round26B4ConstellationGapPattern

open scoped ComplexConjugate
open Complex Filter

noncomputable section

namespace RhGap

/-!
# Zero-side Li amplification mechanism

This module isolates the local mechanism behind the zero-side Li criterion.
It does not prove the global non-compensation theorem and does not prove RH.
It must be compiled and audited locally before any theorem is promoted.
-/

/-- The Möbius base appearing in the zero-side representation of the Li coefficients. -/
def liBase (ρ : ℂ) : ℂ := 1 - 1 / ρ

/-- Algebraic quotient form of the Li base away from zero. -/
theorem liBase_eq_sub_div {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    liBase ρ = (ρ - 1) / ρ := by
  unfold liBase
  field_simp [hρ0]

/-- Exact closed formula for the squared modulus of the Li base. -/
theorem liBase_normSq_formula {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    Complex.normSq (liBase ρ)
      = ((ρ.re - 1) * (ρ.re - 1) + ρ.im * ρ.im)
          / (ρ.re * ρ.re + ρ.im * ρ.im) := by
  rw [liBase_eq_sub_div hρ0, Complex.normSq_div]
  simp [Complex.normSq_apply]

/-- The Li base lies on the unit circle exactly on the critical line. -/
theorem liBase_normSq_eq_one_iff {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    Complex.normSq (liBase ρ) = 1 ↔ ρ.re = (1 : ℝ) / 2 := by
  rw [liBase_normSq_formula hρ0]
  have hden : 0 < ρ.re * ρ.re + ρ.im * ρ.im := by
    simpa [Complex.normSq_apply] using (Complex.normSq_pos.mpr hρ0)
  rw [div_eq_one_iff_eq hden.ne']
  constructor
  · intro h
    nlinarith
  · intro hre
    rw [hre]
    ring

/-- Norm-one form of the exact critical-line criterion. -/
theorem liBase_norm_eq_one_iff {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    ‖liBase ρ‖ = 1 ↔ ρ.re = (1 : ℝ) / 2 := by
  rw [← liBase_normSq_eq_one_iff hρ0, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith [norm_nonneg (liBase ρ)]

/-- The Li base is strictly outside the unit circle exactly on the left of the critical line. -/
theorem one_lt_liBase_normSq_iff {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    1 < Complex.normSq (liBase ρ) ↔ ρ.re < (1 : ℝ) / 2 := by
  rw [liBase_normSq_formula hρ0]
  have hden : 0 < ρ.re * ρ.re + ρ.im * ρ.im := by
    simpa [Complex.normSq_apply] using (Complex.normSq_pos.mpr hρ0)
  rw [lt_div_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- Norm form of strict Li-base expansion. -/
theorem one_lt_liBase_norm_iff {ρ : ℂ} (hρ0 : ρ ≠ 0) :
    1 < ‖liBase ρ‖ ↔ ρ.re < (1 : ℝ) / 2 := by
  exact (Complex.one_lt_normSq_iff (x := liBase ρ)).symm.trans
    (one_lt_liBase_normSq_iff hρ0)

/-- Every off-critical reflected pair contains a strictly expanding Li base. -/
theorem reflected_pair_has_expanding_liBase
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hoff : ρ.re ≠ (1 : ℝ) / 2) :
    1 < ‖liBase ρ‖ ∨ 1 < ‖liBase (1 - ρ)‖ := by
  by_cases hleft : ρ.re < (1 : ℝ) / 2
  · exact Or.inl ((one_lt_liBase_norm_iff hρ0).2 hleft)
  · have hright : (1 : ℝ) / 2 < ρ.re :=
      lt_of_le_of_ne (not_lt.mp hleft) (Ne.symm hoff)
    have hreflect0 : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ1)
    have hreflectLeft : ((1 : ℂ) - ρ).re < (1 : ℝ) / 2 := by
      simp
      nlinarith
    exact Or.inr ((one_lt_liBase_norm_iff hreflect0).2 hreflectLeft)

/-- The functional-equation reflection `1 - ρ` preserves nontrivial zeta zeros. -/
theorem isNontrivialZetaZero_one_sub {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    IsNontrivialZetaZero (1 - ρ) := by
  have hconj : IsNontrivialZetaZero (conj ρ) :=
    (isNontrivialZetaZero_conj_iff ρ).mpr hρ
  have hstrip := isNontrivialZetaZero_re_mem_Ioo hρ
  have hreflect := isNontrivialZetaZero_reflectConj hconj
    (by simpa using hstrip.1) (by simpa using hstrip.2)
  simpa using hreflect

/-- A nontrivial zeta zero is never zero. -/
theorem nontrivialZetaZero_ne_zero {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) : ρ ≠ 0 := by
  intro h
  have hre : 0 < ρ.re := (isNontrivialZetaZero_re_mem_Ioo hρ).1
  have hz : ρ.re = 0 := by simp [h]
  linarith

/-- A nontrivial zeta zero is never one. -/
theorem nontrivialZetaZero_ne_one {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) : ρ ≠ 1 := by
  intro h
  have hre : ρ.re < 1 := (isNontrivialZetaZero_re_mem_Ioo hρ).2
  have hone : ρ.re = 1 := by simp [h]
  linarith

/-- An off-critical nontrivial zero forces an actual nontrivial zero with expanding Li base. -/
theorem off_critical_zero_has_expanding_liBase
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hoff : (ρ : ℂ).re ≠ (1 : ℝ) / 2) :
    ∃ σ : {σ : ℂ // IsNontrivialZetaZero σ}, 1 < ‖liBase (σ : ℂ)‖ := by
  have hρ0 : (ρ : ℂ) ≠ 0 := nontrivialZetaZero_ne_zero ρ.property
  have hρ1 : (ρ : ℂ) ≠ 1 := nontrivialZetaZero_ne_one ρ.property
  rcases reflected_pair_has_expanding_liBase hρ0 hρ1 hoff with hρ | hreflect
  · exact ⟨ρ, hρ⟩
  · exact ⟨⟨1 - (ρ : ℂ), isNontrivialZetaZero_one_sub ρ.property⟩, hreflect⟩

/-- The expanding Li base supplied by an off-critical zero has geometrically divergent powers. -/
theorem off_critical_zero_has_divergent_liBase_powers
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hoff : (ρ : ℂ).re ≠ (1 : ℝ) / 2) :
    ∃ σ : {σ : ℂ // IsNontrivialZetaZero σ},
      Tendsto (fun n : ℕ => ‖liBase (σ : ℂ)‖ ^ n) atTop atTop := by
  obtain ⟨σ, hσ⟩ := off_critical_zero_has_expanding_liBase ρ hoff
  exact ⟨σ, tendsto_pow_atTop_atTop_of_one_lt hσ⟩

/-- Complex conjugation commutes with the Li base. -/
theorem liBase_conj (ρ : ℂ) :
    liBase (conj ρ) = conj (liBase ρ) := by
  simp [liBase]

/-- On the critical line, reflection through `s ↦ 1 - s` is complex conjugation. -/
theorem one_sub_eq_conj_of_re_eq_half
    {ρ : ℂ} (hre : ρ.re = (1 : ℝ) / 2) :
    (1 : ℂ) - ρ = conj ρ := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, hre]
    norm_num
  · simp

/-- The Li bases of a reflected pair are exact multiplicative inverses. -/
theorem liBase_reflection_eq_inv
    {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    liBase (1 - ρ) = (liBase ρ)⁻¹ := by
  unfold liBase
  have h1mρ : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ1)
  have hρm1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
  field_simp [hρ0, h1mρ, hρm1]
  ring

/-- On the critical line, the inverse Li base equals its complex conjugate. -/
theorem liBase_inv_eq_conj_of_re_eq_half
    {ρ : ℂ} (hre : ρ.re = (1 : ℝ) / 2)
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    (liBase ρ)⁻¹ = conj (liBase ρ) := by
  rw [← liBase_reflection_eq_inv hρ0 hρ1]
  rw [one_sub_eq_conj_of_re_eq_half hre]
  exact liBase_conj ρ

/-- The individual zero contribution used in the Li sum. -/
def liZeroTerm (n : ℕ) (ρ : ℂ) : ℂ := 1 - liBase ρ ^ n

/-- Exact algebraic form of the contribution of a reflected pair. -/
theorem liZeroTerm_reflected_pair
    (n : ℕ) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    liZeroTerm n ρ + liZeroTerm n (1 - ρ)
      = 2 - liBase ρ ^ n - ((liBase ρ)⁻¹) ^ n := by
  rw [liZeroTerm, liZeroTerm, liBase_reflection_eq_inv hρ0 hρ1]
  ring

/-- On the critical line, a reflected-pair contribution is a conjugate-pair contribution. -/
theorem liZeroTerm_reflected_pair_on_critical_line
    (n : ℕ) {ρ : ℂ} (hre : ρ.re = (1 : ℝ) / 2)
    (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    liZeroTerm n ρ + liZeroTerm n (1 - ρ)
      = liZeroTerm n ρ + conj (liZeroTerm n ρ) := by
  rw [one_sub_eq_conj_of_re_eq_half hre]
  simp [liZeroTerm, liBase_conj]

end RhGap
