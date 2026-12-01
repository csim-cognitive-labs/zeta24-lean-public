/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Audit.TrustedNativeZeta
import RhGapCriterion.SemanticTransportClosure20260821

/-!
# Bridge from project primitives to the Mathlib-only trusted layer

The trusted definitions live in `Audit/TrustedNativeZeta.lean` and import Mathlib only.  This
file is allowed to import the project proof development: its role is to prove that project
objects really denote the independently stated native objects.

The bridges are ordered from predicates, through exact supports, to finite counts and weighted
sums.  In particular, no count equality is obtained before the strict-cutoff supports have been
identified pointwise.
-/

open Complex Set

noncomputable section

namespace RhGap

/-- Every project nontrivial zero is a nontrivial zero in the independent Mathlib-only trusted
sense.  The strip bounds are derived, not stored in the project predicate. -/
theorem projectNontrivialZero_to_trusted
    {rho : ℂ} (h : IsNontrivialZetaZero rho) :
    RhGapTrusted.IsNontrivialZero rho := by
  have hstrip := isNontrivialZetaZero_re_mem_Ioo h
  exact ⟨h.1, hstrip.1, hstrip.2⟩

/-- Inside the open critical strip, the Mathlib-only predicate contains exactly the data needed
by the project predicate.  This is the converse bridge requested by the audit, not a change to
either predicate. -/
theorem trustedNontrivialZero_to_project
    {rho : ℂ} (h : RhGapTrusted.IsNontrivialZero rho) :
    IsNontrivialZetaZero rho := by
  refine ⟨h.1, ?_, ?_⟩
  · intro htriv
    rcases htriv with ⟨n, hn⟩
    have hre := h.2.1
    rw [hn] at hre
    norm_num at hre
    have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro hrho
    have hre := h.2.2
    rw [hrho] at hre
    norm_num at hre

/-- Exact equivalence of the two nontrivial-zero predicates. -/
theorem projectNontrivialZero_iff_trusted {rho : ℂ} :
    IsNontrivialZetaZero rho ↔ RhGapTrusted.IsNontrivialZero rho :=
  ⟨projectNontrivialZero_to_trusted, trustedNontrivialZero_to_project⟩

/-- The project multiplicity is definitionally the same Mathlib analytic-order multiplicity
used by the trusted layer. -/
theorem projectMultiplicity_eq_trusted (rho : ℂ) :
    zetaZeroMultiplicity rho = RhGapTrusted.zeroMult rho := by
  rfl

/-- The project functional mirror has exactly the independently specified complex value. -/
theorem projectMirror_coe_eq_trustedMirror
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    ((reflectConjZero rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
      = RhGapTrusted.mirror (rho : ℂ) := by
  rw [reflectConjZero_coe]
  rfl

namespace SemanticTransportClosure20260821

private def zeroCoeEmbedding :
    {z : ℂ // RhGap.IsNontrivialZetaZero z} ↪ ℂ :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-! ## Exact strict-cutoff support bridges -/

/-- The project positive support, coerced to complex numbers, is exactly the trusted support.
Both sides use `0 < im` and `im < T`; no endpoint convention is changed. -/
theorem alignedPositive_support_eq_trusted (T : ℝ) :
    ↑((alignedPositiveZeroFinset T).map zeroCoeEmbedding) =
      RhGapTrusted.zerosPosBelow T := by
  ext rho
  constructor
  · intro hrho
    simp only [Finset.coe_map, Set.mem_image] at hrho
    obtain ⟨z, hz, rfl⟩ := hrho
    have hm := (mem_alignedPositiveZeroFinset (T := T) (rho := z)).mp hz
    have habs : |(z : ℂ).im| = (z : ℂ).im := abs_of_pos hm.2
    have himT : (z : ℂ).im < T := by
      calc
        (z : ℂ).im = |(z : ℂ).im| := habs.symm
        _ < T := hm.1
    exact ⟨projectNontrivialZero_to_trusted z.property, hm.2, himT⟩
  · intro hrho
    have hp : RhGap.IsNontrivialZetaZero rho := trustedNontrivialZero_to_project hrho.1
    let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, hp⟩
    have habs : |rho.im| = rho.im := abs_of_pos hrho.2.1
    change rho ∈ (alignedPositiveZeroFinset T).map zeroCoeEmbedding
    apply Finset.mem_map.mpr
    refine ⟨z, ?_, rfl⟩
    apply (mem_alignedPositiveZeroFinset (T := T) (rho := z)).mpr
    exact ⟨by linarith [hrho.2.2, habs], hrho.2.1⟩

/-- Exact critical-line support bridge at the same strict positive cutoff. -/
theorem alignedLine_support_eq_trusted (T : ℝ) :
    ↑((alignedLineZeroFinset T).map zeroCoeEmbedding) =
      RhGapTrusted.zerosLinePosBelow T := by
  ext rho
  constructor
  · intro hrho
    simp only [Finset.coe_map, Set.mem_image] at hrho
    obtain ⟨z, hz, rfl⟩ := hrho
    have hm := (mem_alignedLineZeroFinset (T := T) (rho := z)).mp hz
    have habs : |(z : ℂ).im| = (z : ℂ).im := abs_of_pos hm.2.1
    exact ⟨⟨projectNontrivialZero_to_trusted z.property, hm.2.1,
      (by calc
        (z : ℂ).im = |(z : ℂ).im| := habs.symm
        _ < T := hm.1)⟩, hm.2.2⟩
  · intro hrho
    have hp : RhGap.IsNontrivialZetaZero rho := trustedNontrivialZero_to_project hrho.1.1
    let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, hp⟩
    have habs : |rho.im| = rho.im := abs_of_pos hrho.1.2.1
    change rho ∈ (alignedLineZeroFinset T).map zeroCoeEmbedding
    apply Finset.mem_map.mpr
    refine ⟨z, ?_, rfl⟩
    apply (mem_alignedLineZeroFinset (T := T) (rho := z)).mpr
    exact ⟨by linarith [hrho.1.2.2, habs], hrho.1.2.1, hrho.2⟩

/-- Exact strict-right support bridge at the same strict positive cutoff. -/
theorem alignedRight_support_eq_trusted (T : ℝ) :
    ↑((alignedRightZeroFinset T).map zeroCoeEmbedding) =
      RhGapTrusted.zerosRightPosBelow T := by
  ext rho
  constructor
  · intro hrho
    simp only [Finset.coe_map, Set.mem_image] at hrho
    obtain ⟨z, hz, rfl⟩ := hrho
    have hm := (mem_alignedRightZeroFinset (T := T) (rho := z)).mp hz
    have habs : |(z : ℂ).im| = (z : ℂ).im := abs_of_pos hm.2.1
    exact ⟨⟨projectNontrivialZero_to_trusted z.property, hm.2.1,
      (by calc
        (z : ℂ).im = |(z : ℂ).im| := habs.symm
        _ < T := hm.1)⟩, hm.2.2⟩
  · intro hrho
    have hp : RhGap.IsNontrivialZetaZero rho := trustedNontrivialZero_to_project hrho.1.1
    let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, hp⟩
    have habs : |rho.im| = rho.im := abs_of_pos hrho.1.2.1
    change rho ∈ (alignedRightZeroFinset T).map zeroCoeEmbedding
    apply Finset.mem_map.mpr
    refine ⟨z, ?_, rfl⟩
    apply (mem_alignedRightZeroFinset (T := T) (rho := z)).mpr
    exact ⟨by linarith [hrho.1.2.2, habs], hrho.1.2.1, hrho.2⟩

theorem trustedZerosPosBelow_finite (T : ℝ) :
    (RhGapTrusted.zerosPosBelow T).Finite := by
  rw [← alignedPositive_support_eq_trusted T]
  exact Finset.finite_toSet _

theorem trustedZerosLinePosBelow_finite (T : ℝ) :
    (RhGapTrusted.zerosLinePosBelow T).Finite := by
  rw [← alignedLine_support_eq_trusted T]
  exact Finset.finite_toSet _

theorem trustedZerosRightPosBelow_finite (T : ℝ) :
    (RhGapTrusted.zerosRightPosBelow T).Finite := by
  rw [← alignedRight_support_eq_trusted T]
  exact Finset.finite_toSet _

/-! ## Count and weighted-sum bridges -/

theorem alignedTotalMultiplicityNat_eq_trustedNcount (T : ℝ) :
    alignedTotalMultiplicityNat T = RhGapTrusted.Ncount T := by
  classical
  unfold alignedTotalMultiplicityNat RhGapTrusted.Ncount
  rw [finsum_mem_eq_finite_toFinset_sum _ (trustedZerosPosBelow_finite T)]
  have hfinset : (trustedZerosPosBelow_finite T).toFinset =
      (alignedPositiveZeroFinset T).map zeroCoeEmbedding := by
    ext rho
    simpa using (Set.ext_iff.mp (alignedPositive_support_eq_trusted T) rho).symm
  rw [hfinset, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro rho _
  exact projectMultiplicity_eq_trusted (rho : ℂ)

theorem alignedLineMultiplicityNat_eq_trustedNline (T : ℝ) :
    alignedLineMultiplicityNat T = RhGapTrusted.Nline T := by
  classical
  unfold alignedLineMultiplicityNat RhGapTrusted.Nline
  rw [finsum_mem_eq_finite_toFinset_sum _ (trustedZerosLinePosBelow_finite T)]
  have hfinset : (trustedZerosLinePosBelow_finite T).toFinset =
      (alignedLineZeroFinset T).map zeroCoeEmbedding := by
    ext rho
    simpa using (Set.ext_iff.mp (alignedLine_support_eq_trusted T) rho).symm
  rw [hfinset, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro rho _
  exact projectMultiplicity_eq_trusted (rho : ℂ)

theorem alignedRightMultiplicityNat_eq_trustedWright (T : ℝ) :
    alignedRightMultiplicityNat T = RhGapTrusted.Wright T := by
  classical
  unfold alignedRightMultiplicityNat RhGapTrusted.Wright
  rw [finsum_mem_eq_finite_toFinset_sum _ (trustedZerosRightPosBelow_finite T)]
  have hfinset : (trustedZerosRightPosBelow_finite T).toFinset =
      (alignedRightZeroFinset T).map zeroCoeEmbedding := by
    ext rho
    simpa using (Set.ext_iff.mp (alignedRight_support_eq_trusted T) rho).symm
  rw [hfinset, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro rho _
  exact projectMultiplicity_eq_trusted (rho : ℂ)

/-- The trusted weighted defect is exactly the project's finite aligned RIGHT sum. -/
theorem alignedRightWeightedDefect_eq_trustedDright (T : ℝ) :
    (∑ rho ∈ alignedRightZeroFinset T,
        ((rho : ℂ).re - (1 / 2 : ℝ)) * (RhGap.zetaZeroMultiplicity (rho : ℂ) : ℝ)) =
      RhGapTrusted.Dright T := by
  classical
  unfold RhGapTrusted.Dright
  rw [finsum_mem_eq_finite_toFinset_sum _ (trustedZerosRightPosBelow_finite T)]
  have hfinset : (trustedZerosRightPosBelow_finite T).toFinset =
      (alignedRightZeroFinset T).map zeroCoeEmbedding := by
    ext rho
    simpa using (Set.ext_iff.mp (alignedRight_support_eq_trusted T) rho).symm
  rw [hfinset, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro rho _
  simp [zeroCoeEmbedding, projectMultiplicity_eq_trusted]

/-- The existing weighted `zeroes_sum` object is the same trusted `Dright`, not merely an
isomorphic summary. -/
theorem projectDright_eq_trustedDright (T : ℝ) :
    riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
        (fun rho : ℂ => rho.re - (1 / 2 : ℝ)) = RhGapTrusted.Dright T := by
  rw [RhGap.rightHalf_weighted_zeroes_sum_eq_finite_sum]
  calc
    (∑ rho ∈ RhGap.rightHalfPositiveZerosFinset T,
        (rho.re - (1 / 2 : ℝ)) * (riemannZeta.order rho : ℝ)) =
        ∑ rho ∈ alignedRightZeroFinset T,
          ((rho : ℂ).re - (1 / 2 : ℝ)) *
            (RhGap.zetaZeroMultiplicity (rho : ℂ) : ℝ) := by
      rw [← alignedRightZeroFinset_coe_image_eq_rightHalf T, Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro rho _
        rw [RhGap.riemannZeta_order_eq_zetaZeroMultiplicity rho.property]
        norm_num
      · intro a _ b _ hab
        exact Subtype.coe_injective hab
    _ = RhGapTrusted.Dright T := alignedRightWeightedDefect_eq_trustedDright T

/-! ## Exact trusted solution wrappers -/

theorem trustedR12Partition (T : ℝ) : RhGapTrusted.R12PartitionStatement T := by
  unfold RhGapTrusted.R12PartitionStatement
  rw [← alignedTotalMultiplicityNat_eq_trustedNcount,
    ← alignedLineMultiplicityNat_eq_trustedNline,
    ← alignedRightMultiplicityNat_eq_trustedWright]
  exact alignedTotalMultiplicityNat_eq_line_add_two_right T

theorem trustedC8Barycentric (T : ℝ) : RhGapTrusted.C8BarycentricStatement T := by
  intro hne
  have hneProject : Nonempty (RhGap.rightHalfPositiveZeros T) := by
    obtain ⟨rho, hrho⟩ := hne
    have hp : rho ∈ RhGap.rightHalfPositiveZeros T := by
      rcases hrho with ⟨⟨htrust, him0, himT⟩, hright⟩
      rcases htrust with ⟨hzero, _hre0, hre1⟩
      exact ⟨⟨hright, hre1⟩, ⟨him0, himT⟩, hzero⟩
    exact ⟨⟨rho, hp⟩⟩
  have hupper := RhGap.rightHalf_weighted_defect_lt_half_mul_nprime T hneProject
  have hnonneg := RhGap.rightHalf_weighted_defect_nonneg T
  have hnezero : riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
      (fun rho : ℂ => rho.re - (1 / 2 : ℝ)) ≠ 0 := by
    intro hzero
    have hempty := (RhGap.rightHalf_weighted_defect_eq_zero_iff_isEmpty T).mp hzero
    exact hempty.false (Classical.choice hneProject)
  constructor
  · rw [← projectDright_eq_trustedDright T]
    exact lt_of_le_of_ne hnonneg (Ne.symm hnezero)
  · rw [← projectDright_eq_trustedDright T,
      ← alignedRightMultiplicityNat_eq_trustedWright,
      alignedRightMultiplicityNat_cast_eq_nprime_half]
    exact hupper

end SemanticTransportClosure20260821

#print axioms RhGap.projectNontrivialZero_to_trusted
#print axioms RhGap.trustedNontrivialZero_to_project
#print axioms RhGap.projectNontrivialZero_iff_trusted
#print axioms RhGap.projectMultiplicity_eq_trusted
#print axioms RhGap.projectMirror_coe_eq_trustedMirror
#print axioms RhGap.SemanticTransportClosure20260821.alignedPositive_support_eq_trusted
#print axioms RhGap.SemanticTransportClosure20260821.alignedLine_support_eq_trusted
#print axioms RhGap.SemanticTransportClosure20260821.alignedRight_support_eq_trusted
#print axioms RhGap.SemanticTransportClosure20260821.alignedTotalMultiplicityNat_eq_trustedNcount
#print axioms RhGap.SemanticTransportClosure20260821.alignedLineMultiplicityNat_eq_trustedNline
#print axioms RhGap.SemanticTransportClosure20260821.alignedRightMultiplicityNat_eq_trustedWright
#print axioms RhGap.SemanticTransportClosure20260821.projectDright_eq_trustedDright
#print axioms RhGap.SemanticTransportClosure20260821.trustedR12Partition
#print axioms RhGap.SemanticTransportClosure20260821.trustedC8Barycentric

end RhGap
