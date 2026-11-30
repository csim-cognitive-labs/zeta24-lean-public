/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import RHV2Fresh.Prime.ExplicitFormula.PerronPrincipalParts

/-!
# RHV2 Fresh — rectangle contour and simple-pole residue theorem

This module rebuilds, inside the active Fresh tree and using Mathlib only, the
rectangle contour machinery required by M9a.  It is not an import of an old RH
corpus.

The main theorem is

  thm_freshRectangleIntegral_simplePole

which turns a local principal-part estimate

  f(s) - A/(s-p) = O(1)

plus holomorphy away from p into the normalized rectangle integral

  (1 / (2*pi*i)) * integral_boundary f = A.

The unsmoothed Perron zero contribution is then consumed directly in
thm_M9a_rectangleIntegral_singleGenuineZero.

No sorry, no admit, no axiom.
-/

namespace RHV2Fresh

open Complex BigOperators Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval

/-! ## Rectangle border API

Mathlib provides `Complex.Rectangle`, but not its border.  The four closed
sides, their parametrizations and their relation to the interior are rebuilt
here from Mathlib primitives only. -/

/-- The four closed sides of the rectangle with opposite corners `z` and `w`:
bottom, left, top, right, in that order. -/
def RectangleBorder (z w : ℂ) : Set ℂ :=
  ([[z.re, w.re]] ×ℂ {z.im}) ∪ ({z.re} ×ℂ [[z.im, w.im]]) ∪
    ([[z.re, w.re]] ×ℂ {w.im}) ∪ ({w.re} ×ℂ [[z.im, w.im]])

theorem rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ Set.uIoo z.re w.re ×ℂ Set.uIoo z.im w.im := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, interior_reProdIm,
    Set.uIoo, uIcc, interior_Icc]

theorem mapsTo_rectangleBorder_left_im (z w : ℂ) :
    Set.MapsTo (fun x : ℝ => (x : ℂ) + z.im * I)
      [[z.re, w.re]] (RectangleBorder z w) := by
  intro x hx
  exact Or.inl (Or.inl (Or.inl ⟨by simpa using hx, by simp⟩))

theorem mapsTo_rectangleBorder_right_im (z w : ℂ) :
    Set.MapsTo (fun x : ℝ => (x : ℂ) + w.im * I)
      [[z.re, w.re]] (RectangleBorder z w) := by
  intro x hx
  exact Or.inl (Or.inr ⟨by simpa using hx, by simp⟩)

theorem mapsTo_rectangleBorder_left_re (z w : ℂ) :
    Set.MapsTo (fun y : ℝ => (z.re : ℂ) + y * I)
      [[z.im, w.im]] (RectangleBorder z w) := by
  intro y hy
  exact Or.inl (Or.inl (Or.inr ⟨by simp, by simpa using hy⟩))

theorem mapsTo_rectangleBorder_right_re (z w : ℂ) :
    Set.MapsTo (fun y : ℝ => (w.re : ℂ) + y * I)
      [[z.im, w.im]] (RectangleBorder z w) := by
  intro y hy
  exact Or.inr ⟨by simp, by simpa using hy⟩

theorem rectangleBorder_subset_rectangle (z w : ℂ) :
    RectangleBorder z w ⊆ Rectangle z w := by
  rintro s (((⟨hre, him⟩ | ⟨hre, him⟩) | ⟨hre, him⟩) | ⟨hre, him⟩) <;>
    constructor <;> simp_all

private theorem fresh_ne_of_mem_uIoo {a b c : ℝ}
    (hc : c ∈ Set.uIoo a b) : c ≠ a ∧ c ≠ b := by
  rw [Set.uIoo, Set.mem_Ioo] at hc
  constructor
  · rintro rfl
    rcases le_total c b with hab | hab
    · simp [inf_eq_left.mpr hab] at hc
    · simp [sup_eq_left.mpr hab] at hc
  · rintro rfl
    rcases le_total a c with hab | hab
    · simp [sup_eq_right.mpr hab] at hc
    · simp [inf_eq_right.mpr hab] at hc

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (h : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm] at h
  obtain ⟨hReNeLeft, hReNeRight⟩ := fresh_ne_of_mem_uIoo h.1
  obtain ⟨hImNeLeft, hImNeRight⟩ := fresh_ne_of_mem_uIoo h.2
  rintro (((⟨-, him⟩ | ⟨hre, -⟩) | ⟨-, him⟩) | ⟨hre, -⟩)
  · exact hImNeLeft (by simpa using him)
  · exact hReNeLeft (by simpa using hre)
  · exact hImNeRight (by simpa using him)
  · exact hReNeRight (by simpa using hre)

noncomputable def cFreshHIntegral
    (f : ℂ → ℂ) (x₁ x₂ y : ℝ) : ℂ :=
  ∫ x in x₁..x₂, f (x + y * I)

noncomputable def cFreshVIntegral
    (f : ℂ → ℂ) (x y₁ y₂ : ℝ) : ℂ :=
  I * ∫ y in y₁..y₂, f (x + y * I)

/-- Counterclockwise boundary integral of a rectangle. -/
noncomputable def cFreshRectangleIntegral
    (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  cFreshHIntegral f z.re w.re z.im -
    cFreshHIntegral f z.re w.re w.im +
    cFreshVIntegral f w.re z.im w.im -
    cFreshVIntegral f z.re z.im w.im

/-- Rectangle boundary integral normalized by 2*pi*i. -/
noncomputable def cFreshRectangleIntegralNormalized
    (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (1 / (2 * Real.pi * I)) * cFreshRectangleIntegral f z w

abbrev PFreshHolomorphicOn
    (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  DifferentiableOn ℂ f S

def PFreshRectangleBorderIntegrable
    (f : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
  IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem thm_freshRectangleIntegral_congr
    {f g : ℂ → ℂ} {z w : ℂ}
    (h : Set.EqOn f g (RectangleBorder z w)) :
    cFreshRectangleIntegral f z w =
      cFreshRectangleIntegral g z w := by
  unfold cFreshRectangleIntegral cFreshHIntegral cFreshVIntegral
  congrm ?_ - ?_ + I * ?_ - I * ?_
  all_goals refine integral_congr fun _ _ => h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

theorem thm_freshRectangleIntegralNormalized_congr
    {f g : ℂ → ℂ} {z w : ℂ}
    (h : Set.EqOn f g (RectangleBorder z w)) :
    cFreshRectangleIntegralNormalized f z w =
      cFreshRectangleIntegralNormalized g z w := by
  unfold cFreshRectangleIntegralNormalized
  rw [thm_freshRectangleIntegral_congr h]

theorem thm_freshRectangleIntegral_constMul
    (f : ℂ → ℂ) (z w c : ℂ) :
    cFreshRectangleIntegral (fun s => c * f s) z w =
      c * cFreshRectangleIntegral f z w := by
  simp [cFreshRectangleIntegral, cFreshHIntegral, cFreshVIntegral,
    intervalIntegral.integral_const_mul]
  ring

theorem thm_freshRectangleIntegralNormalized_constMul
    (f : ℂ → ℂ) (z w c : ℂ) :
    cFreshRectangleIntegralNormalized (fun s => c * f s) z w =
      c * cFreshRectangleIntegralNormalized f z w := by
  unfold cFreshRectangleIntegralNormalized
  rw [thm_freshRectangleIntegral_constMul]
  ring

theorem thm_freshRectangleIntegral_translate
    (f : ℂ → ℂ) (z w p : ℂ) :
    cFreshRectangleIntegral (fun s => f (s - p)) z w =
      cFreshRectangleIntegral f (z - p) (w - p) := by
  simp_rw [cFreshRectangleIntegral, cFreshHIntegral, cFreshVIntegral,
    sub_re, sub_im, ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem thm_freshRectangleIntegralNormalized_translate
    (f : ℂ → ℂ) (z w p : ℂ) :
    cFreshRectangleIntegralNormalized (fun s => f (s - p)) z w =
      cFreshRectangleIntegralNormalized f (z - p) (w - p) := by
  unfold cFreshRectangleIntegralNormalized
  rw [thm_freshRectangleIntegral_translate]

private lemma fresh_inv_re_add_im {x y : ℝ} :
    (x + y * I)⁻¹ =
      (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

private lemma fresh_sq_add_sq_ne_zero {x y : ℝ}
    (hy : y ≠ 0) :
    x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

private lemma fresh_continuous_self_div_sq_add_sq {y : ℝ}
    (hy : y ≠ 0) :
    Continuous fun x : ℝ => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div
    (continuous_id.pow 2 |>.add continuous_const)
    (fun _ => fresh_sq_add_sq_ne_zero hy)

private lemma fresh_integral_self_div_sq_add_sq
    {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
      Real.log (x₂ ^ 2 + y ^ 2) / 2 -
        Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let F (x : ℝ) : ℝ :=
    Real.log (x ^ 2 + y ^ 2) / 2
  have hAdd {x : ℝ} :=
    HasDerivAt.add_const (y ^ 2)
      (by simpa using hasDerivAt_pow 2 x)
  have hDeriv {x : ℝ} :
      HasDerivAt F (x / (x ^ 2 + y ^ 2)) x := by
    convert! (hAdd.log (fresh_sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have hEq :
      deriv F =
        fun x => x / (x ^ 2 + y ^ 2) :=
    funext fun _ => hDeriv.deriv
  have hCont : Continuous (deriv F) := by
    simpa only [hEq] using
      fresh_continuous_self_div_sq_add_sq hy
  simp_rw [← hDeriv.deriv]
  exact integral_deriv_eq_sub
    (fun _ _ => hDeriv.differentiableAt)
    (hCont.intervalIntegrable _ _)

private lemma fresh_integral_const_div_sq_add_sq
    {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) =
      arctan (x₂ / y) - arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right,
    ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

set_option backward.isDefEq.respectTransparency false in
private lemma fresh_integral_const_div_self_add_im
    {x₁ x₂ y : ℝ} {A : ℂ} (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
      A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 -
        Real.log (x₁ ^ 2 + y ^ 2) / 2) -
      A * I * (arctan (x₂ / y) - arctan (x₁ / y)) := by
  have hPoint {x : ℝ} :
      A / (x + y * I) =
        A * x / (x ^ 2 + y ^ 2) -
          A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [fresh_inv_re_add_im]
    ring
  have hOne :
      IntervalIntegrable
        (fun x : ℝ => A * x / (x ^ 2 + y ^ 2))
        volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul
      (continuous_ofReal.comp
        (fresh_continuous_self_div_sq_add_sq hy))
  have hTwo :
      IntervalIntegrable
        (fun x : ℝ => A * I * y / (x ^ 2 + y ^ 2))
        volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact fresh_sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => hPoint),
    integral_sub hOne hTwo, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,
    fresh_integral_self_div_sq_add_sq hy,
    fresh_integral_const_div_sq_add_sq hy]

private lemma fresh_integral_const_div_re_add_self
    {y₁ y₂ x : ℝ} {A : ℂ} (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
      A / I *
          (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 -
            Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
        A / I * I *
          (arctan (y₂ / -x) - arctan (y₁ / -x)) := by
  have hPoint {y : ℝ} :
      A / (x + y * I) =
        A / I / (y + ↑(-x) * I) := by
    have hOne : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have hTwo : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have hNeg : -x ≠ 0 := by
    rwa [neg_ne_zero]
  simp_rw [hPoint,
    fresh_integral_const_div_self_add_im hNeg]

/-- Direct evaluation of A/s around an oriented rectangle containing 0. -/
theorem thm_freshResidueAtOrigin
    {z w A : ℂ}
    (hLeft : z.re < 0)
    (hBottom : z.im < 0)
    (hRight : 0 < w.re)
    (hTop : 0 < w.im) :
    cFreshRectangleIntegral (fun s => A / s) z w =
      2 * I * Real.pi * A := by
  simp only [cFreshRectangleIntegral, cFreshHIntegral,
    cFreshVIntegral]
  rw [fresh_integral_const_div_re_add_self hLeft.ne,
    fresh_integral_const_div_re_add_self hRight.ne.symm]
  rw [fresh_integral_const_div_self_add_im hBottom.ne,
    fresh_integral_const_div_self_add_im hTop.ne.symm]
  have h1 :
      z.im * w.re⁻¹ =
        (w.re * z.im⁻¹)⁻¹ := by group
  have h2 :=
    arctan_inv_of_neg <|
      mul_neg_of_pos_of_neg hRight <|
        inv_lt_zero.mpr hBottom
  have h3 :
      w.im * z.re⁻¹ =
        (z.re * w.im⁻¹)⁻¹ := by group
  have h4 :=
    arctan_inv_of_neg <|
      mul_neg_of_neg_of_pos hLeft <|
        inv_pos.mpr hTop
  have h5 :
      z.im * z.re⁻¹ =
        (z.re * z.im⁻¹)⁻¹ := by group
  have h6 :=
    arctan_inv_of_pos <|
      mul_pos_of_neg_of_neg hLeft <|
        inv_lt_zero.mpr hBottom
  have h7 :
      w.im * w.re⁻¹ =
        (w.re * w.im⁻¹)⁻¹ := by group
  have h8 :=
    arctan_inv_of_pos <|
      mul_pos hRight <| inv_pos.mpr hTop
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq,
    neg_neg, arctan_neg, ofReal_neg, sub_neg_eq_add]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat,
    ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

/-- Normalized integral of A/(s-p) on a rectangle whose interior contains p. -/
theorem thm_freshResidueInRectangle
    {z w p A : ℂ}
    (hRe : z.re ≤ w.re)
    (hIm : z.im ≤ w.im)
    (hInterior : Rectangle z w ∈ 𝓝 p) :
    cFreshRectangleIntegralNormalized
        (fun s => A / (s - p)) z w = A := by
  simp only [rectangle_mem_nhds_iff,
    uIoo_of_le hRe, uIoo_of_le hIm,
    mem_reProdIm, mem_Ioo] at hInterior
  rw [thm_freshRectangleIntegralNormalized_translate]
  unfold cFreshRectangleIntegralNormalized
  have hNorm :
      1 / (2 * ↑Real.pi * I) *
          (2 * I * ↑Real.pi * A) = A := by
    field_simp
  rwa [thm_freshResidueAtOrigin]
  all_goals simp [*]

theorem thm_freshHolomorphic_vanishesOnRectangle
    {f : ℂ → ℂ} {z w : ℂ}
    (hf : PFreshHolomorphicOn f (Rectangle z w)) :
    cFreshRectangleIntegral f z w = 0 := by
  exact
    integral_boundary_rect_eq_zero_of_differentiableOn
      f z w hf

theorem thm_freshRectangleBorderIntegrable_add
    {f g : ℂ → ℂ} {z w : ℂ}
    (hf : PFreshRectangleBorderIntegrable f z w)
    (hg : PFreshRectangleBorderIntegrable g z w) :
    cFreshRectangleIntegral (f + g) z w =
      cFreshRectangleIntegral f z w +
        cFreshRectangleIntegral g z w := by
  dsimp [cFreshRectangleIntegral, cFreshHIntegral,
    cFreshVIntegral]
  have h1 := intervalIntegral.integral_add hf.1 hg.1
  have h2 := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h3 := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h4 := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h1, h2, h3, h4]
  ring

theorem thm_freshContinuousOn_rectangleBorder_integrable
    {f : ℂ → ℂ} {z w : ℂ}
    (hf : ContinuousOn f (RectangleBorder z w)) :
    PFreshRectangleBorderIntegrable f z w := by
  exact
    ⟨(hf.comp (by fun_prop)
        (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
      (hf.comp (by fun_prop)
        (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
      (hf.comp (by fun_prop)
        (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
      (hf.comp (by fun_prop)
        (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

theorem thm_freshHolomorphic_rectangleBorderIntegrable
    {f : ℂ → ℂ} {z w : ℂ}
    (hf : PFreshHolomorphicOn f (Rectangle z w)) :
    PFreshRectangleBorderIntegrable f z w :=
  thm_freshContinuousOn_rectangleBorder_integrable
    (hf.continuousOn.mono
      (rectangleBorder_subset_rectangle z w))

/-- Removable-singularity extension used by the Big-O principal-part theorem. -/
theorem thm_fresh_existsDifferentiableOn_of_bddAbove
    {f : ℂ → ℂ} {S : Set ℂ} {p : ℂ}
    (hp : S ∈ 𝓝 p)
    (hf : PFreshHolomorphicOn f (S \ {p}))
    (hBound : BddAbove (norm ∘ f '' (S \ {p}))) :
    ∃ g : ℂ → ℂ,
      PFreshHolomorphicOn g S ∧
        Set.EqOn f g (S \ {p}) :=
  ⟨Function.update f p
      (limUnder (𝓝[{p}ᶜ] p) f),
    differentiableOn_update_limUnder_of_bddAbove
      hp hf hBound,
    fun z hz =>
      if h : z = p then
        (hz.2 h).elim
      else by simp [h]⟩

theorem thm_fresh_bigO_to_bddAbove
    {f : ℂ → ℂ} {p : ℂ}
    (hBig :
      f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p,
      BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one] at hBig
  obtain ⟨c, hc⟩ := hBig
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨hOpen, hpU⟩⟩ :=
    mem_nhds_iff.mp hc
  refine ⟨U, ?_, ?_⟩
  · exact IsOpen.mem_nhds hOpen hpU
  · refine bddAbove_def.mpr ?_
    refine ⟨c, ?_⟩
    intro y hy
    simp only [Function.comp_apply, mem_image,
      Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨hxU, hxNe⟩, rfl⟩ := hy
    simpa [hxNe] using hU hxU

theorem thm_fresh_bddAbove_on_rectangle_of_bdd_near
    {f : ℂ → ℂ} {z w p : ℂ}
    (hCont :
      ContinuousOn f (Rectangle z w \ {p}))
    (hNear :
      f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove
      (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, hVNhd, hVBound⟩ :=
    thm_fresh_bigO_to_bddAbove hNear
  rw [mem_nhds_iff] at hVNhd
  obtain ⟨W, hWSub, hWOpen, hpW⟩ := hVNhd
  let U : Set ℂ := Rectangle z w
  have hSplit :
      U \ {p} =
        (U \ W) ∪ ((U ∩ W) \ {p}) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff,
      mem_union, mem_inter_iff]
    constructor
    · intro hx
      by_cases hxW : x ∈ W
      · exact Or.inr ⟨⟨hx.1, hxW⟩, hx.2⟩
      · exact Or.inl ⟨hx.1, hxW⟩
    · rintro (hx | hx)
      · refine ⟨hx.1, ?_⟩
        intro hxp
        subst x
        exact hx.2 hpW
      · exact ⟨hx.1.1, hx.2⟩
  rw [hSplit, image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · exact
        IsCompact.diff
          (IsCompact.reProdIm isCompact_uIcc isCompact_uIcc)
          hWOpen
    · apply hCont.norm.mono
      apply Set.sdiff_subset_sdiff_right
      simpa [U]
  · exact hVBound.mono
      (image_mono <|
        Set.sdiff_subset_sdiff_left <|
          subset_trans inter_subset_right hWSub)

/-- Main Fresh simple-pole rectangle theorem from an O(1) principal part. -/
theorem thm_freshRectangleIntegral_simplePole
    {f : ℂ → ℂ} {z w p A : ℂ}
    (hRe : z.re ≤ w.re)
    (hIm : z.im ≤ w.im)
    (hInterior : Rectangle z w ∈ 𝓝 p)
    (hHolo :
      PFreshHolomorphicOn f
        (Rectangle z w \ {p}))
    (hPrincipal :
      (f - fun s => A / (s - p))
        =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    cFreshRectangleIntegralNormalized f z w = A := by
  let g : ℂ → ℂ :=
    f - fun s => A / (s - p)
  have hgHolo :
      PFreshHolomorphicOn g
        (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub hHolo
    intro s hs
    have hsp : s - p ≠ 0 :=
      sub_ne_zero.mpr hs.2
    exact DifferentiableWithinAt.div
      (by fun_prop) (by fun_prop) hsp
  have hBound :
      BddAbove
        (norm ∘ g '' (Rectangle z w \ {p})) :=
    thm_fresh_bddAbove_on_rectangle_of_bdd_near
      hgHolo.continuousOn hPrincipal
  obtain ⟨gExt, hgExtHolo, hgExtEq⟩ :=
    thm_fresh_existsDifferentiableOn_of_bddAbove
      hInterior hgHolo hBound

  have hDecomp :
      Set.EqOn
        f
        (gExt + fun s => A / (s - p))
        (Rectangle z w \ {p}) := by
    intro s hs
    have hEq := hgExtEq hs
    dsimp [g] at hEq
    simp only [Pi.add_apply]
    rw [← hEq]
    simp

  have hBorder :
      Set.EqOn
        f
        (gExt + fun s => A / (s - p))
        (RectangleBorder z w) := by
    apply hDecomp.mono
    exact Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds
            hInterior)⟩

  rw [thm_freshRectangleIntegralNormalized_congr hBorder]
  unfold cFreshRectangleIntegralNormalized
  have hgInt :=
    thm_freshHolomorphic_rectangleBorderIntegrable
      hgExtHolo
  have hPoleHolo :
      PFreshHolomorphicOn
        (fun s => A / (s - p))
        (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub
          differentiableOn_id
          (differentiableOn_const _)
      · intro s hs
        exact sub_ne_zero.mpr hs
    · intro s hs
      exact hs.2
  have hPoleBorder :
      PFreshRectangleBorderIntegrable
        (fun s => A / (s - p)) z w := by
    apply thm_freshContinuousOn_rectangleBorder_integrable
    apply hPoleHolo.continuousOn.mono
    exact Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds
            hInterior)⟩

  rw [thm_freshRectangleBorderIntegrable_add
    hgInt hPoleBorder]
  have hgZero :
      cFreshRectangleIntegral gExt z w = 0 :=
    thm_freshHolomorphic_vanishesOnRectangle hgExtHolo
  rw [hgZero]
  simp only [zero_add]
  exact thm_freshResidueInRectangle
    hRe hIm hInterior

/-- Actual M9a contour contribution of one genuine zero: the local Perron
principal part is consumed by the Fresh rectangle theorem. -/
theorem thm_M9a_rectangleIntegral_singleGenuineZero
    {x : ℝ} (hx : 0 < x)
    (zZero : TNonTrivialZetaZero)
    {z w : ℂ}
    (hRe : z.re ≤ w.re)
    (hIm : z.im ≤ w.im)
    (hInterior :
      Rectangle z w ∈
        𝓝 (cNonTrivialZetaZero zZero))
    (hHolo :
      PFreshHolomorphicOn
        (cUnsmoothedZetaPerronIntegrand x)
        (Rectangle z w \
          {cNonTrivialZetaZero zZero})) :
    cFreshRectangleIntegralNormalized
        (cUnsmoothedZetaPerronIntegrand x) z w =
      -(nZetaZeroMultiplicity zZero : ℂ) *
        ((x : ℂ) ^ cNonTrivialZetaZero zZero /
          cNonTrivialZetaZero zZero) := by
  apply thm_freshRectangleIntegral_simplePole
    hRe hIm hInterior hHolo
  exact thm_M9a_unsmoothedPerron_sub_zeroPrincipal_isBigO
    hx zZero


/-- Actual M9a contour contribution of the zeta pole s=1. -/
theorem thm_M9a_rectangleIntegral_zetaPoleOne
    {x : ℝ} (hx : 0 < x)
    {z w : ℂ}
    (hRe : z.re ≤ w.re)
    (hIm : z.im ≤ w.im)
    (hInterior : Rectangle z w ∈ 𝓝 (1 : ℂ))
    (hHolo :
      PFreshHolomorphicOn
        (cUnsmoothedZetaPerronIntegrand x)
        (Rectangle z w \ {(1 : ℂ)})) :
    cFreshRectangleIntegralNormalized
        (cUnsmoothedZetaPerronIntegrand x) z w =
      (x : ℂ) := by
  apply thm_freshRectangleIntegral_simplePole
    hRe hIm hInterior hHolo
  exact thm_M9a_unsmoothedPerron_sub_onePrincipal_isBigO hx

/-- Actual M9a contour contribution of the Perron pole s=0. -/
theorem thm_M9a_rectangleIntegral_perronPoleZero
    {x : ℝ} (hx : 0 < x)
    {z w : ℂ}
    (hRe : z.re ≤ w.re)
    (hIm : z.im ≤ w.im)
    (hInterior : Rectangle z w ∈ 𝓝 (0 : ℂ))
    (hHolo :
      PFreshHolomorphicOn
        (cUnsmoothedZetaPerronIntegrand x)
        (Rectangle z w \ {(0 : ℂ)})) :
    cFreshRectangleIntegralNormalized
        (cUnsmoothedZetaPerronIntegrand x) z w =
      -(Real.log (2 * Real.pi) : ℂ) := by
  apply thm_freshRectangleIntegral_simplePole
    hRe hIm hInterior hHolo
  simpa using
    thm_M9a_unsmoothedPerron_sub_zeroConstantPrincipal_isBigO hx


/-! ## Finite family of simple poles

The explicit formula never consists of applying the one-pole theorem to the
same rectangle several times.  A finite contour contains all of its enclosed
poles simultaneously.  The theorem below is the correct linear finite-pole
form: subtract the complete finite principal part, prove that the remainder is
holomorphic on the rectangle, and the normalized boundary integral is the sum
of the coefficients.
-/

/-- One principal-part term is continuous on the rectangle border when its
pole is strictly in the interior. -/
theorem thm_freshPrincipalPart_borderIntegrable
    {z w p A : ℂ}
    (hInterior : Rectangle z w ∈ 𝓝 p) :
    PFreshRectangleBorderIntegrable
      (fun s => A / (s - p)) z w := by
  apply thm_freshContinuousOn_rectangleBorder_integrable
  have hDiff :
      DifferentiableOn ℂ
        (fun s => A / (s - p))
        (Rectangle z w \ {p}) := by
    apply DifferentiableOn.div
    · exact differentiableOn_const _
    · exact DifferentiableOn.sub differentiableOn_id
        (differentiableOn_const _)
    · intro s hs
      exact sub_ne_zero.mpr hs.2
  apply hDiff.continuousOn.mono
  exact Set.subset_sdiff.mpr
    ⟨rectangleBorder_subset_rectangle z w,
      disjoint_singleton_right.mpr
        (not_mem_rectangleBorder_of_rectangle_mem_nhds hInterior)⟩

/-- Finite sums preserve border integrability. -/
theorem thm_freshPrincipalPart_finset_borderIntegrable
    {z w : ℂ} (S : Finset ℂ) (A : ℂ → ℂ)
    (hInterior : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p) :
    PFreshRectangleBorderIntegrable
      (fun s => ∑ p ∈ S, A p / (s - p)) z w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [PFreshRectangleBorderIntegrable]
  | @insert p S hp ih =>
      have hpInt :=
        thm_freshPrincipalPart_borderIntegrable
          (A := A p) (hInterior p (by simp))
      have hSInt :
          PFreshRectangleBorderIntegrable
            (fun s => ∑ q ∈ S, A q / (s - q)) z w :=
        ih (fun q hq => hInterior q (by simp [hq]))
      have hEq :
          (fun s => ∑ q ∈ insert p S, A q / (s - q)) =
            (fun s => A p / (s - p)) +
              (fun s => ∑ q ∈ S, A q / (s - q)) := by
        funext s
        simp [Finset.sum_insert, hp]
      rw [hEq]
      exact
        ⟨hpInt.1.add hSInt.1,
          hpInt.2.1.add hSInt.2.1,
          hpInt.2.2.1.add hSInt.2.2.1,
          hpInt.2.2.2.add hSInt.2.2.2⟩

/-- Normalized rectangle integration is additive for two border-integrable
functions. -/
theorem thm_freshRectangleIntegralNormalized_add
    {f g : ℂ → ℂ} {z w : ℂ}
    (hf : PFreshRectangleBorderIntegrable f z w)
    (hg : PFreshRectangleBorderIntegrable g z w) :
    cFreshRectangleIntegralNormalized (f + g) z w =
      cFreshRectangleIntegralNormalized f z w +
        cFreshRectangleIntegralNormalized g z w := by
  unfold cFreshRectangleIntegralNormalized
  rw [thm_freshRectangleBorderIntegrable_add hf hg]
  ring

/-- The normalized integral of a finite sum of principal parts is the finite
sum of their coefficients. -/
theorem thm_freshRectangleIntegralNormalized_finsetPrincipalParts
    {z w : ℂ}
    (S : Finset ℂ) (A : ℂ → ℂ)
    (hRe : z.re ≤ w.re)
    (hIm : z.im ≤ w.im)
    (hInterior : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p) :
    cFreshRectangleIntegralNormalized
        (fun s => ∑ p ∈ S, A p / (s - p)) z w =
      ∑ p ∈ S, A p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [cFreshRectangleIntegralNormalized,
        cFreshRectangleIntegral, cFreshHIntegral, cFreshVIntegral]
  | @insert p S hp ih =>
      have hpInterior : Rectangle z w ∈ 𝓝 p :=
        hInterior p (by simp)
      have hSInterior :
          ∀ q ∈ S, Rectangle z w ∈ 𝓝 q :=
        fun q hq => hInterior q (by simp [hq])
      have hpBorder :=
        thm_freshPrincipalPart_borderIntegrable
          (A := A p) hpInterior
      have hSBorder :=
        thm_freshPrincipalPart_finset_borderIntegrable
          S A hSInterior
      have hEq :
          (fun s => ∑ q ∈ insert p S, A q / (s - q)) =
            (fun s => A p / (s - p)) +
              (fun s => ∑ q ∈ S, A q / (s - q)) := by
        funext s
        simp [Finset.sum_insert, hp]
      rw [hEq,
        thm_freshRectangleIntegralNormalized_add hpBorder hSBorder,
        thm_freshResidueInRectangle hRe hIm hpInterior,
        ih hSInterior,
        Finset.sum_insert hp]

/-- Correct finite-pole rectangle theorem.

All poles are handled simultaneously.  The only analytic obligation is that
after subtracting the complete finite principal part, the remainder is
holomorphic on the whole rectangle. -/
theorem thm_freshRectangleIntegral_finiteSimplePoles
    {f : ℂ → ℂ} {z w : ℂ}
    (S : Finset ℂ) (A : ℂ → ℂ)
    (hRe : z.re ≤ w.re)
    (hIm : z.im ≤ w.im)
    (hInterior : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (hRemainderHolo :
      PFreshHolomorphicOn
        (f - fun s => ∑ p ∈ S, A p / (s - p))
        (Rectangle z w)) :
    cFreshRectangleIntegralNormalized f z w =
      ∑ p ∈ S, A p := by
  classical
  let principal : ℂ → ℂ :=
    fun s => ∑ p ∈ S, A p / (s - p)
  let remainder : ℂ → ℂ := f - principal

  have hPrincipalBorder :
      PFreshRectangleBorderIntegrable principal z w := by
    simpa [principal] using
      thm_freshPrincipalPart_finset_borderIntegrable S A hInterior
  have hRemainderBorder :
      PFreshRectangleBorderIntegrable remainder z w := by
    apply thm_freshHolomorphic_rectangleBorderIntegrable
    simpa [remainder, principal] using hRemainderHolo

  have hPointwise :
      f = remainder + principal := by
    funext s
    simp [remainder, principal]

  rw [hPointwise,
    thm_freshRectangleIntegralNormalized_add
      hRemainderBorder hPrincipalBorder]

  have hRemainderZero :
      cFreshRectangleIntegralNormalized remainder z w = 0 := by
    unfold cFreshRectangleIntegralNormalized
    rw [thm_freshHolomorphic_vanishesOnRectangle]
    · simp
    · simpa [remainder, principal] using hRemainderHolo

  rw [hRemainderZero, zero_add]
  simpa [principal] using
    thm_freshRectangleIntegralNormalized_finsetPrincipalParts
      S A hRe hIm hInterior

/-! ## Finite-pole rectangle theorem from *local* Big-O principal parts

The theorems above already prove that a finite complete principal part
subtracted off `f` and holomorphic on the *whole* rectangle gives the residue
sum.  The remaining representational gap is: an `O(1)` local estimate at each
pole against its *own* single principal-part term (as produced by the actual
M9a analytic estimates) never automatically holomorphically extends across
*several* simultaneous poles by naively invoking the one-pole removable
singularity theorem at a point where the raw sum `∑ p ∈ S, A p / (s - p)` is
already ill-defined (Lean's `1/0 = 0` convention silently "fills in" the other
poles).  The theorems in this section build the correct finite removable
extension directly, and then re-derive the residue sum from a purely local
hypothesis at each pole. -/

/-- A function that is `O(1)` near a point differs there from its value at
that point by `o((z - p)⁻¹)`: the exact hypothesis needed to invoke Mathlib's
removable-singularity theorem. -/
theorem lem_fresh_isLittleO_sub_self_inv_of_isBigO_one
    {f : ℂ → ℂ} {p : ℂ} (h : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    (fun z => f z - f p) =o[𝓝[≠] p] fun z => (z - p)⁻¹ := by
  have hconst : (fun _ : ℂ => f p) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    isBigO_const_const (f p) one_ne_zero (𝓝[≠] p)
  have hsub : (fun z => f z - f p) =O[𝓝[≠] p] (1 : ℂ → ℂ) := h.sub hconst
  exact hsub.isBoundedUnder_le.isLittleO_sub_self_inv

/-- Induction-friendly auxiliary form of the finite removable extension
theorem, with `f` and `U` fully generalized so `Finset.induction_on` can be
applied directly to `S`. -/
private theorem fresh_existsDifferentiableOn_finsetRemovable_aux
    (S : Finset ℂ) :
    ∀ {f : ℂ → ℂ} {U : Set ℂ},
      (∀ p ∈ S, U ∈ 𝓝 p) →
      PFreshHolomorphicOn f (U \ (S : Set ℂ)) →
      (∀ p ∈ S, f =O[𝓝[≠] p] (1 : ℂ → ℂ)) →
      ∃ g : ℂ → ℂ, PFreshHolomorphicOn g U ∧ Set.EqOn f g (U \ (S : Set ℂ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro f U _ hHoloOff _
      refine ⟨f, ?_, fun x _ => rfl⟩
      simpa using hHoloOff
  | @insert p S hp ih =>
      intro f U hInterior hHoloOff hLocal
      have hpU : U ∈ 𝓝 p := hInterior p (Finset.mem_insert_self p S)
      have hpNotS : p ∉ (S : Set ℂ) := by simpa using hp
      have hSClosed : IsClosed (S : Set ℂ) := S.finite_toSet.isClosed
      have hSCompl : (S : Set ℂ)ᶜ ∈ 𝓝 p := hSClosed.isOpen_compl.mem_nhds hpNotS
      have hsNhds : (U \ (S : Set ℂ)) ∈ 𝓝 p := by
        rw [Set.diff_eq]
        exact Filter.inter_mem hpU hSCompl
      have hEqSets :
          (U \ (S : Set ℂ)) \ {p} = U \ (↑(insert p S) : Set ℂ) := by
        ext x
        simp only [Finset.coe_insert, Set.mem_diff, Set.mem_singleton_iff,
          Set.mem_insert_iff]
        tauto
      have hd : DifferentiableOn ℂ f ((U \ (S : Set ℂ)) \ {p}) := by
        rw [hEqSets]; exact hHoloOff
      have hOne : f =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
        hLocal p (Finset.mem_insert_self p S)
      have ho := lem_fresh_isLittleO_sub_self_inv_of_isBigO_one hOne
      set g₁ : ℂ → ℂ := Function.update f p (limUnder (𝓝[≠] p) f) with hg₁def
      have hg₁Holo : DifferentiableOn ℂ g₁ (U \ (S : Set ℂ)) := by
        rw [hg₁def]
        exact differentiableOn_update_limUnder_of_isLittleO hsNhds hd ho
      have hg₁eq : Set.EqOn g₁ f ((U \ (S : Set ℂ)) \ {p}) := by
        intro z hz
        have hzne : z ≠ p := by simpa using hz.2
        rw [hg₁def]
        exact Function.update_of_ne hzne _ f
      have hg₁Local : ∀ q ∈ S, g₁ =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
        intro q hq
        have hqne : q ≠ p := fun h => hp (h ▸ hq)
        have hpCompl : ({p} : Set ℂ)ᶜ ∈ 𝓝 q :=
          isOpen_compl_singleton.mem_nhds hqne
        have hpComplWithin : ({p} : Set ℂ)ᶜ ∈ 𝓝[≠] q :=
          mem_nhdsWithin_of_mem_nhds hpCompl
        have hEqNear : g₁ =ᶠ[𝓝[≠] q] f := by
          filter_upwards [hpComplWithin] with z hz
          rw [hg₁def]
          exact Function.update_of_ne hz _ f
        have hLocalP : f =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
          hLocal q (Finset.mem_insert_of_mem hq)
        exact hLocalP.congr' hEqNear.symm (Filter.EventuallyEq.refl _ _)
      have hInterior' : ∀ q ∈ S, U ∈ 𝓝 q :=
        fun q hq => hInterior q (Finset.mem_insert_of_mem hq)
      obtain ⟨g, hgHolo, hgEq⟩ := ih hInterior' hg₁Holo hg₁Local
      refine ⟨g, hgHolo, ?_⟩
      intro x hx
      have hx' : x ∈ (U \ (S : Set ℂ)) \ {p} := by rw [hEqSets]; exact hx
      have hxUS : x ∈ U \ (S : Set ℂ) := hx'.1
      calc f x = g₁ x := (hg₁eq hx').symm
        _ = g x := hgEq hxUS

/-- Finite removable-singularity extension: a function holomorphic away from a
finite set `S`, and locally `O(1)` (in the punctured-neighbourhood sense) at
every point of `S`, extends to a function holomorphic on the whole ambient
set `U`.  This is the correct multi-pole strengthening of
`thm_fresh_existsDifferentiableOn_of_bddAbove`: no naive evaluation of the raw
finite sum of principal parts at a pole is ever used. -/
theorem thm_fresh_existsDifferentiableOn_finsetRemovable
    {f : ℂ → ℂ} {U : Set ℂ} (S : Finset ℂ)
    (hInterior : ∀ p ∈ S, U ∈ 𝓝 p)
    (hHoloOff : PFreshHolomorphicOn f (U \ (S : Set ℂ)))
    (hLocal : ∀ p ∈ S, f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ g : ℂ → ℂ, PFreshHolomorphicOn g U ∧ Set.EqOn f g (U \ (S : Set ℂ)) :=
  fresh_existsDifferentiableOn_finsetRemovable_aux S hInterior hHoloOff hLocal

/-- If `f` minus its principal part at `p` is `O(1)` near `p`, then `f` minus
the *complete* finite principal part over a finset `S ∋ p` is still `O(1)`
near `p`: the other finitely many principal-part terms are analytic (hence
continuous, hence bounded) at `p` since their own poles are the distinct
points of `S.erase p`. -/
theorem thm_fresh_completeRemainder_isBigO_one_at_pole
    {f : ℂ → ℂ} (S : Finset ℂ) (A : ℂ → ℂ) {p : ℂ} (hp : p ∈ S)
    (hLocalPrincipal :
      (f - fun s => A p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    (f - fun s => ∑ q ∈ S, A q / (s - q)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  classical
  have hErasedAnalytic :
      AnalyticAt ℂ (fun s => ∑ q ∈ S.erase p, A q / (s - q)) p := by
    apply Finset.analyticAt_fun_sum
    intro q hq
    have hqne : q ≠ p := Finset.ne_of_mem_erase hq
    have hden : AnalyticAt ℂ (fun s : ℂ => s - q) p :=
      analyticAt_id.sub analyticAt_const
    have hdenne : p - q ≠ 0 := sub_ne_zero.mpr hqne.symm
    exact analyticAt_const.fun_div hden hdenne
  have hErasedCont :
      ContinuousAt (fun s => ∑ q ∈ S.erase p, A q / (s - q)) p :=
    hErasedAnalytic.continuousAt
  have hErasedTendsto :
      Filter.Tendsto (fun s => ∑ q ∈ S.erase p, A q / (s - q))
        (𝓝[≠] p) (𝓝 (∑ q ∈ S.erase p, A q / (p - q))) :=
    hErasedCont.tendsto.mono_left nhdsWithin_le_nhds
  have hErasedBigO :
      (fun s => ∑ q ∈ S.erase p, A q / (s - q)) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    hErasedTendsto.isBigO_one ℂ
  have hEq :
      (f - fun s => ∑ q ∈ S, A q / (s - q)) =
        (f - fun s => A p / (s - p)) -
          fun s => ∑ q ∈ S.erase p, A q / (s - q) := by
    funext s
    simp only [Pi.sub_apply]
    rw [← Finset.add_sum_erase S (fun q => A q / (s - q)) hp]
    ring
  rw [hEq]
  exact hLocalPrincipal.sub hErasedBigO

/-- Corrected finite-pole rectangle theorem from purely *local* `O(1)`
principal-part estimates at each pole (rather than a single global holomorphy
hypothesis on the complete remainder, which is what
`thm_freshRectangleIntegral_finiteSimplePoles` demands).  This is the form
actually produced by M9a-style analytic estimates: one local estimate per
pole, never a hand-assembled global remainder holomorphy fact. -/
theorem thm_freshRectangleIntegral_finiteSimplePoles_of_localBigO
    {f : ℂ → ℂ} {z w : ℂ} (S : Finset ℂ) (A : ℂ → ℂ)
    (hRe : z.re ≤ w.re) (hIm : z.im ≤ w.im)
    (hInterior : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (hHoloOff : PFreshHolomorphicOn f (Rectangle z w \ (S : Set ℂ)))
    (hLocalPrincipal :
      ∀ p ∈ S, (f - fun s => A p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    cFreshRectangleIntegralNormalized f z w = ∑ p ∈ S, A p := by
  classical
  let principal : ℂ → ℂ := fun s => ∑ p ∈ S, A p / (s - p)
  let remainder : ℂ → ℂ := f - principal
  have hPrincipalHolo :
      PFreshHolomorphicOn principal (Rectangle z w \ (S : Set ℂ)) := by
    show DifferentiableOn ℂ (fun s => ∑ p ∈ S, A p / (s - p))
      (Rectangle z w \ (S : Set ℂ))
    apply DifferentiableOn.fun_sum
    intro p hp
    apply DifferentiableOn.div
    · exact differentiableOn_const _
    · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
    · intro s hs
      have hsp : s ≠ p := by
        intro heq
        apply hs.2
        rw [heq]
        exact Finset.mem_coe.mpr hp
      exact sub_ne_zero.mpr hsp
  have hRemainderHolo :
      PFreshHolomorphicOn remainder (Rectangle z w \ (S : Set ℂ)) :=
    DifferentiableOn.sub hHoloOff hPrincipalHolo
  have hRemainderLocal :
      ∀ p ∈ S, remainder =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    intro p hp
    exact thm_fresh_completeRemainder_isBigO_one_at_pole S A hp
      (hLocalPrincipal p hp)
  obtain ⟨g, hgHolo, hgEq⟩ :=
    thm_fresh_existsDifferentiableOn_finsetRemovable
      (U := Rectangle z w) S hInterior hRemainderHolo hRemainderLocal
  have hBorderSub :
      RectangleBorder z w ⊆ Rectangle z w \ (S : Set ℂ) := by
    intro x hx
    refine ⟨rectangleBorder_subset_rectangle z w hx, ?_⟩
    intro hxS
    exact not_mem_rectangleBorder_of_rectangle_mem_nhds
      (hInterior x (Finset.mem_coe.mp hxS)) hx
  have hBorderEq :
      Set.EqOn f (g + principal) (RectangleBorder z w) := by
    intro x hx
    have hxD := hBorderSub hx
    have hgx : remainder x = g x := hgEq hxD
    show f x = g x + principal x
    have hrw : f x = remainder x + principal x := by
      show f x = (f x - principal x) + principal x
      ring
    rw [hrw, hgx]
  rw [thm_freshRectangleIntegralNormalized_congr hBorderEq]
  have hgBorder := thm_freshHolomorphic_rectangleBorderIntegrable hgHolo
  have hPrincipalBorder : PFreshRectangleBorderIntegrable principal z w := by
    show PFreshRectangleBorderIntegrable
      (fun s => ∑ p ∈ S, A p / (s - p)) z w
    exact thm_freshPrincipalPart_finset_borderIntegrable S A hInterior
  rw [thm_freshRectangleIntegralNormalized_add hgBorder hPrincipalBorder]
  have hgZero : cFreshRectangleIntegralNormalized g z w = 0 := by
    unfold cFreshRectangleIntegralNormalized
    rw [thm_freshHolomorphic_vanishesOnRectangle hgHolo]
    simp
  rw [hgZero, zero_add]
  exact thm_freshRectangleIntegralNormalized_finsetPrincipalParts S A hRe hIm hInterior

#check thm_freshResidueAtOrigin
#check thm_freshResidueInRectangle
#check thm_freshRectangleIntegral_simplePole
#check thm_M9a_rectangleIntegral_singleGenuineZero
#check lem_fresh_isLittleO_sub_self_inv_of_isBigO_one
#check thm_fresh_existsDifferentiableOn_finsetRemovable
#check thm_fresh_completeRemainder_isBigO_one_at_pole
#check thm_freshRectangleIntegral_finiteSimplePoles_of_localBigO

end RHV2Fresh
