/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedGlobalDefectWeld
import RhGapCriterion.Round26CHTwoLockAlgebra
import RhGapCriterion.ZetaZeroHeightSummability

/-!
# Fully aligned integer-lift weld

This file implements the remaining S9 provenance required by the active semantic strategy.
The semantic content precedes the Lean encoding:

* at one fixed positive-height cutoff `T`, every non-trivial zero is partitioned into
  LEFT / CRITICAL-LINE / RIGHT according to its real part;
* reflection-conjugation is an involution LEFT <-> RIGHT, preserves positive height and
  preserves analytic multiplicity;
* therefore the actual total positive-height multiplicity is

      N(T) = N0(T) + 2 W(T),

  where `N0` is the actual critical-line multiplicity and `W` is the actual right-half
  multiplicity, i.e. one representative of every off-line reflected pair;
* `W` is then identified with the already existing `rightHalfMultiplicityNat`, whose real cast
  is the existing analytic counter `riemannZeta.N' (1/2) T`;
* the abstract CH identity `discreteArgumentLift` is instantiated on THESE actual counters.

No boundedness, reset, boundary vanishing, naturality, criticality, or RH statement is assumed.
-/

open Complex Finset Set
open scoped BigOperators

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-! ## A. Actual positive-height LEFT / LINE / RIGHT supports -/

noncomputable def alignedPositiveZeroFinset (T : ℝ) :
    Finset {z : ℂ // RhGap.IsNontrivialZetaZero z} :=
  (RhGap.heightConstellation T).filter (fun rho => 0 < (rho : ℂ).im)

noncomputable def alignedLeftZeroFinset (T : ℝ) :
    Finset {z : ℂ // RhGap.IsNontrivialZetaZero z} :=
  (alignedPositiveZeroFinset T).filter (fun rho => (rho : ℂ).re < (1 / 2 : ℝ))

noncomputable def alignedLineZeroFinset (T : ℝ) :
    Finset {z : ℂ // RhGap.IsNontrivialZetaZero z} :=
  (alignedPositiveZeroFinset T).filter (fun rho => (rho : ℂ).re = (1 / 2 : ℝ))

noncomputable def alignedRightZeroFinset (T : ℝ) :
    Finset {z : ℂ // RhGap.IsNontrivialZetaZero z} :=
  (alignedPositiveZeroFinset T).filter (fun rho => (1 / 2 : ℝ) < (rho : ℂ).re)

noncomputable def alignedTotalMultiplicityNat (T : ℝ) : ℕ :=
  ∑ rho ∈ alignedPositiveZeroFinset T, RhGap.zetaZeroMultiplicity (rho : ℂ)

noncomputable def alignedLeftMultiplicityNat (T : ℝ) : ℕ :=
  ∑ rho ∈ alignedLeftZeroFinset T, RhGap.zetaZeroMultiplicity (rho : ℂ)

noncomputable def alignedLineMultiplicityNat (T : ℝ) : ℕ :=
  ∑ rho ∈ alignedLineZeroFinset T, RhGap.zetaZeroMultiplicity (rho : ℂ)

noncomputable def alignedRightMultiplicityNat (T : ℝ) : ℕ :=
  ∑ rho ∈ alignedRightZeroFinset T, RhGap.zetaZeroMultiplicity (rho : ℂ)

@[simp] theorem mem_alignedPositiveZeroFinset {T : ℝ}
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} :
    rho ∈ alignedPositiveZeroFinset T ↔
      |(rho : ℂ).im| < T ∧ 0 < (rho : ℂ).im := by
  simp [alignedPositiveZeroFinset, RhGap.mem_heightConstellation]

@[simp] theorem mem_alignedLeftZeroFinset {T : ℝ}
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} :
    rho ∈ alignedLeftZeroFinset T ↔
      |(rho : ℂ).im| < T ∧ 0 < (rho : ℂ).im ∧ (rho : ℂ).re < (1 / 2 : ℝ) := by
  simp [alignedLeftZeroFinset, and_assoc]

@[simp] theorem mem_alignedLineZeroFinset {T : ℝ}
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} :
    rho ∈ alignedLineZeroFinset T ↔
      |(rho : ℂ).im| < T ∧ 0 < (rho : ℂ).im ∧ (rho : ℂ).re = (1 / 2 : ℝ) := by
  simp [alignedLineZeroFinset, and_assoc]

@[simp] theorem mem_alignedRightZeroFinset {T : ℝ}
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} :
    rho ∈ alignedRightZeroFinset T ↔
      |(rho : ℂ).im| < T ∧ 0 < (rho : ℂ).im ∧ (1 / 2 : ℝ) < (rho : ℂ).re := by
  simp [alignedRightZeroFinset, and_assoc]

/-! ## B. Exact partition and reflection pairing -/

/-- The positive-height total is the disjoint trichotomy LEFT / LINE / RIGHT, counted with
actual zeta multiplicity. -/
theorem alignedTotalMultiplicityNat_eq_left_add_line_add_right (T : ℝ) :
    alignedTotalMultiplicityNat T =
      alignedLeftMultiplicityNat T + alignedLineMultiplicityNat T
        + alignedRightMultiplicityNat T := by
  classical
  unfold alignedTotalMultiplicityNat alignedLeftMultiplicityNat
    alignedLineMultiplicityNat alignedRightMultiplicityNat
  rw [alignedLeftZeroFinset, alignedLineZeroFinset, alignedRightZeroFinset]
  calc
    (∑ rho ∈ alignedPositiveZeroFinset T, RhGap.zetaZeroMultiplicity (rho : ℂ)) =
        ∑ rho ∈ alignedPositiveZeroFinset T,
          ((if (rho : ℂ).re < (1 / 2 : ℝ) then RhGap.zetaZeroMultiplicity (rho : ℂ) else 0)
          + (if (rho : ℂ).re = (1 / 2 : ℝ) then RhGap.zetaZeroMultiplicity (rho : ℂ) else 0)
          + (if (1 / 2 : ℝ) < (rho : ℂ).re then RhGap.zetaZeroMultiplicity (rho : ℂ) else 0)) := by
            apply Finset.sum_congr rfl
            intro rho hrho
            rcases lt_trichotomy (rho : ℂ).re (1 / 2 : ℝ) with hlt | heq | hgt
            · have hlt' : (rho : ℂ).re < (2 : ℝ)⁻¹ := by
                simpa only [one_div] using hlt
              have hne' : (rho : ℂ).re ≠ (2 : ℝ)⁻¹ := ne_of_lt hlt'
              have hnright : ¬ (2 : ℝ)⁻¹ < (rho : ℂ).re :=
                not_lt.mpr (le_of_lt hlt')
              simp [hlt', hne', hnright]
            · simp [heq]
            · have hgt' : (2 : ℝ)⁻¹ < (rho : ℂ).re := by
                simpa only [one_div] using hgt
              have hne' : (rho : ℂ).re ≠ (2 : ℝ)⁻¹ := ne_of_gt hgt'
              have hnleft : ¬ (rho : ℂ).re < (2 : ℝ)⁻¹ :=
                not_lt.mpr (le_of_lt hgt')
              simp [hgt', hne', hnleft]
    _ = alignedLeftMultiplicityNat T + alignedLineMultiplicityNat T
        + alignedRightMultiplicityNat T := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [alignedLeftMultiplicityNat, alignedLineMultiplicityNat,
            alignedRightMultiplicityNat, alignedLeftZeroFinset, alignedLineZeroFinset,
            alignedRightZeroFinset]
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]

/-- Reflection-conjugation sends the actual positive LEFT support bijectively onto the actual
positive RIGHT support at the same cutoff. -/
theorem alignedLeftZeroFinset_image_reflect_eq_right (T : ℝ) :
    (alignedLeftZeroFinset T).image RhGap.reflectConjZero = alignedRightZeroFinset T := by
  classical
  ext rho
  constructor
  · intro hrho
    rw [Finset.mem_image] at hrho
    obtain ⟨sigma, hsigma, rfl⟩ := hrho
    have hs := (mem_alignedLeftZeroFinset (T := T) (rho := sigma)).mp hsigma
    apply (mem_alignedRightZeroFinset (T := T) (rho := RhGap.reflectConjZero sigma)).mpr
    constructor
    · simpa [RhGap.reflectConjZero_im] using hs.1
    constructor
    · simpa [RhGap.reflectConjZero_im] using hs.2.1
    · rw [RhGap.reflectConjZero_re]
      linarith [hs.2.2]
  · intro hrho
    have hs := (mem_alignedRightZeroFinset (T := T) (rho := rho)).mp hrho
    rw [Finset.mem_image]
    refine ⟨RhGap.reflectConjZero rho, ?_, RhGap.reflectConjZero_involutive rho⟩
    apply (mem_alignedLeftZeroFinset (T := T)
      (rho := RhGap.reflectConjZero rho)).mpr
    constructor
    · simpa [RhGap.reflectConjZero_im] using hs.1
    constructor
    · simpa [RhGap.reflectConjZero_im] using hs.2.1
    · rw [RhGap.reflectConjZero_re]
      linarith [hs.2.2]

/-- LEFT and RIGHT contain exactly the same total multiplicity, because reflection is injective
and preserves analytic multiplicity member by member. -/
theorem alignedLeftMultiplicityNat_eq_right (T : ℝ) :
    alignedLeftMultiplicityNat T = alignedRightMultiplicityNat T := by
  classical
  unfold alignedLeftMultiplicityNat alignedRightMultiplicityNat
  calc
    (∑ rho ∈ alignedLeftZeroFinset T, RhGap.zetaZeroMultiplicity (rho : ℂ)) =
        ∑ rho ∈ alignedLeftZeroFinset T,
          RhGap.zetaZeroMultiplicity ((RhGap.reflectConjZero rho :
            {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℂ) := by
              apply Finset.sum_congr rfl
              intro rho hrho
              exact (RhGap.reflectConjZero_multiplicity rho).symm
    _ = ∑ rho ∈ (alignedLeftZeroFinset T).image RhGap.reflectConjZero,
          RhGap.zetaZeroMultiplicity (rho : ℂ) := by
            rw [Finset.sum_image]
            exact fun a ha b hb hab => RhGap.reflectConjZero_injective hab
    _ = ∑ rho ∈ alignedRightZeroFinset T, RhGap.zetaZeroMultiplicity (rho : ℂ) := by
          rw [alignedLeftZeroFinset_image_reflect_eq_right T]

/-- **Exact counting identity S9.**  No abstract/free `N`, `N0`, or `W` remains:
`N` is the true positive-height multiplicity, `N0` is the actual critical-line multiplicity,
and `W` is the actual right-half multiplicity. -/
theorem alignedTotalMultiplicityNat_eq_line_add_two_right (T : ℝ) :
    alignedTotalMultiplicityNat T =
      alignedLineMultiplicityNat T + 2 * alignedRightMultiplicityNat T := by
  rw [alignedTotalMultiplicityNat_eq_left_add_line_add_right,
    alignedLeftMultiplicityNat_eq_right]
  omega

/-! ## C. Identification of W with the existing analytic right-half counter -/

/-- The coe image of the aligned RIGHT support is literally the existing right-half rectangle
finset used by `N'(1/2,T)`. -/
theorem alignedRightZeroFinset_coe_image_eq_rightHalf (T : ℝ) :
    (alignedRightZeroFinset T).image
        (fun rho : {z : ℂ // RhGap.IsNontrivialZetaZero z} => (rho : ℂ))
      = RhGap.rightHalfPositiveZerosFinset T := by
  classical
  ext z
  constructor
  · intro hz
    rw [Finset.mem_image] at hz
    obtain ⟨rho, hrho, rfl⟩ := hz
    have hr := (mem_alignedRightZeroFinset (T := T) (rho := rho)).mp hrho
    have hstrip := RhGap.isNontrivialZetaZero_re_mem_Ioo rho.property
    have hset : (rho : ℂ) ∈ RhGap.rightHalfPositiveZeros T := by
      refine ⟨⟨hr.2.2, hstrip.2⟩, ?_, rho.property.1⟩
      have habs : |(rho : ℂ).im| = (rho : ℂ).im := abs_of_pos hr.2.1
      exact ⟨hr.2.1, by linarith [hr.1, habs]⟩
    simpa [RhGap.rightHalfPositiveZerosFinset] using
      (Set.Finite.mem_toFinset (RhGap.rightHalfPositiveZeros_finite T)
        (a := (rho : ℂ))).mpr hset
  · intro hz
    have hset : z ∈ RhGap.rightHalfPositiveZeros T := by
      simpa [RhGap.rightHalfPositiveZerosFinset] using
        (Set.Finite.mem_toFinset (RhGap.rightHalfPositiveZeros_finite T) (a := z)).mp hz
    have hnon : RhGap.IsNontrivialZetaZero z := by
      refine ⟨hset.2.2, ?_, ?_⟩
      · intro htriv
        rcases htriv with ⟨n, hn⟩
        have hre := hset.1.1
        rw [hn] at hre
        norm_num at hre
        have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · intro hz1
        have hre := hset.1.2
        rw [hz1] at hre
        norm_num at hre
    let rho : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨z, hnon⟩
    have hrho : rho ∈ alignedRightZeroFinset T := by
      apply (mem_alignedRightZeroFinset (T := T) (rho := rho)).mpr
      have him : 0 < z.im ∧ z.im < T := hset.2.1
      have habs : |z.im| = z.im := abs_of_pos him.1
      exact ⟨by linarith [him.2, habs], him.1, hset.1.1⟩
    rw [Finset.mem_image]
    exact ⟨rho, hrho, rfl⟩

/-- The same right-half multiplicity W is exactly the existing natural wrapper of
`riemannZeta.N' (1/2,T)`. -/
theorem alignedRightMultiplicityNat_eq_rightHalfMultiplicityNat (T : ℝ) :
    alignedRightMultiplicityNat T = RhGap.rightHalfMultiplicityNat T := by
  classical
  unfold alignedRightMultiplicityNat RhGap.rightHalfMultiplicityNat
  calc
    (∑ rho ∈ alignedRightZeroFinset T, RhGap.zetaZeroMultiplicity (rho : ℂ)) =
        ∑ z ∈ (alignedRightZeroFinset T).image
            (fun rho : {z : ℂ // RhGap.IsNontrivialZetaZero z} => (rho : ℂ)),
          Int.toNat (riemannZeta.order z) := by
            rw [Finset.sum_image]
            · apply Finset.sum_congr rfl
              intro rho hrho
              rw [RhGap.riemannZeta_order_eq_zetaZeroMultiplicity rho.property]
              simp
            · intro a ha b hb hab
              exact Subtype.coe_injective hab
    _ = ∑ z ∈ RhGap.rightHalfPositiveZerosFinset T,
          Int.toNat (riemannZeta.order z) := by
            rw [alignedRightZeroFinset_coe_image_eq_rightHalf T]

/-- Real-cast bridge to the existing analytic `N'(1/2,T)` counter. -/
theorem alignedRightMultiplicityNat_cast_eq_nprime_half (T : ℝ) :
    (alignedRightMultiplicityNat T : ℝ) = riemannZeta.N' (1 / 2) T := by
  rw [alignedRightMultiplicityNat_eq_rightHalfMultiplicityNat,
    RhGap.rightHalfMultiplicityNat_cast_eq_nprime_half]

/-! ## D. Actual integer lift: CH specialized to the same zeta-defined counters -/

noncomputable def alignedTotalCountInt (T : ℝ) : ℤ := (alignedTotalMultiplicityNat T : ℤ)
noncomputable def alignedLineCountInt (T : ℝ) : ℤ := (alignedLineMultiplicityNat T : ℤ)
noncomputable def alignedOffLinePairCountInt (T : ℝ) : ℤ := (alignedRightMultiplicityNat T : ℤ)

/-- Integer form of `N-N0=2W` on the actual zeta-defined supports. -/
theorem alignedTotalCountInt_sub_line_eq_two_W (T : ℝ) :
    alignedTotalCountInt T - alignedLineCountInt T = 2 * alignedOffLinePairCountInt T := by
  unfold alignedTotalCountInt alignedLineCountInt alignedOffLinePairCountInt
  have h := alignedTotalMultiplicityNat_eq_line_add_two_right T
  omega

/-- The old abstract CH lift now has a same-object zeta instantiation. -/
theorem alignedDiscreteArgumentLift_gap_eq_two_W (T : ℝ) (n : ℤ) :
    RhGap.discreteArgumentLift (alignedTotalCountInt T) n
        - RhGap.discreteArgumentLift (alignedLineCountInt T) n
      = 2 * alignedOffLinePairCountInt T :=
  RhGap.discreteArgumentLift_gap_eq_two_w (alignedTotalCountInt_sub_line_eq_two_W T)

namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- The same off-line pair makes the actual W counter positive. -/
theorem alignedOffLinePairCount_pos
    (R : X.IdentifiedRightHalfRepresentative) :
    0 < alignedRightMultiplicityNat T := by
  classical
  unfold alignedRightMultiplicityNat
  have hmem : R.rep ∈ alignedRightZeroFinset T := by
    apply (mem_alignedRightZeroFinset (T := T) (rho := R.rep)).mpr
    have him := R.memRightHalf.2.1
    have habs : |(R.rep : ℂ).im| = (R.rep : ℂ).im := abs_of_pos him.1
    exact ⟨by linarith [him.2, habs], him.1, R.memRightHalf.1.1⟩
  have hle : RhGap.zetaZeroMultiplicity (R.rep : ℂ) ≤
      ∑ rho ∈ alignedRightZeroFinset T, RhGap.zetaZeroMultiplicity (rho : ℂ) := by
    exact Finset.single_le_sum
      (s := alignedRightZeroFinset T)
      (f := fun rho : {z : ℂ // RhGap.IsNontrivialZetaZero z} =>
        RhGap.zetaZeroMultiplicity (rho : ℂ))
      (fun rho hrho => Nat.zero_le _) hmem
  have hpos : 0 < RhGap.zetaZeroMultiplicity (R.rep : ℂ) :=
    RhGap.zetaZeroMultiplicity_pos R.rep.property.1
  exact lt_of_lt_of_le hpos hle

/-- Consequently the actual integer pair count is at least one. -/
theorem one_le_alignedOffLinePairCountInt
    (R : X.IdentifiedRightHalfRepresentative) :
    (1 : ℤ) ≤ alignedOffLinePairCountInt T := by
  unfold alignedOffLinePairCountInt
  exact_mod_cast X.alignedOffLinePairCount_pos R

/-- **S9 fully same-object.**  For every phase-cell index `n`, the actual total-vs-line
argument-lift discrepancy generated by this same off-line pair is at least two. -/
theorem sameObjectDiscreteArgumentLift_gap_ge_two
    (R : X.IdentifiedRightHalfRepresentative) (n : ℤ) :
    (2 : ℤ) ≤
      RhGap.discreteArgumentLift (alignedTotalCountInt T) n
        - RhGap.discreteArgumentLift (alignedLineCountInt T) n := by
  rw [alignedDiscreteArgumentLift_gap_eq_two_W]
  exact RhGap.two_w_ge_two_of_one_le (X.one_le_alignedOffLinePairCountInt R)

end FullyAlignedSameEventContext

#print axioms RhGap.SemanticTransportClosure20260821.alignedTotalMultiplicityNat_eq_line_add_two_right
#print axioms RhGap.SemanticTransportClosure20260821.alignedLeftMultiplicityNat_eq_right
#print axioms RhGap.SemanticTransportClosure20260821.alignedRightZeroFinset_coe_image_eq_rightHalf
#print axioms RhGap.SemanticTransportClosure20260821.alignedRightMultiplicityNat_eq_rightHalfMultiplicityNat
#print axioms RhGap.SemanticTransportClosure20260821.alignedTotalCountInt_sub_line_eq_two_W
#print axioms RhGap.SemanticTransportClosure20260821.alignedDiscreteArgumentLift_gap_eq_two_W
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.alignedOffLinePairCount_pos
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameObjectDiscreteArgumentLift_gap_ge_two

end RhGap.SemanticTransportClosure20260821
