/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.CompleteDiscoverySemanticSpine
import RhGapCriterion.Round26ATCompiledTerminalJunctionAudit
import RhGapCriterion.Round26EEGrammarFinitenessSubstitution
import RhGapCriterion.Round27JOrderedRowPrefixRectangle
import RhGapCriterion.Round27KMixedRowColumnCurl
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Defect-anchored genuine return context

This module is an IMPLEMENTATION REPAIR of the active semantic strategy, not a change of
strategy and not a new RH premise.

The previous master semantic case put two genuine facts on the same true zero but on two
potentially different prime intervals:

* the pair-sensitive row defect occurs on a prime column depending on the chosen off-line zero;
* the convenient canonical grammatical return was fixed to `[2,4) = [5,11]`.

The semantic master requires composition on the same real case.  We therefore start from the
ACTUAL change-family defect column `n` supplied by AV/AW and extend the real prime history to a
later rank `m` carrying the SAME primitive residue modulo `6`.  Dirichlet supplies such an `m`
arbitrarily far to the right.  Consequently `[n,m)` is a genuine grammatical return whose
FIRST EDGE is exactly the already-proved mirror-pair defect.

No equality of the two transformed branches is assumed.  In fact the existing theorem
`grammatical_return_is_not_transport_return` remains applicable off the critical line: this
module deliberately preserves the semantic distinction between a return of the finite grammar
and a return of the lifted radial transport.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-! ## A. Prime-history recurrence of either primitive state -/

/-- Public local form of the Dirichlet recurrence used historically in Round26AT.
For either unit residue class modulo `6`, a later prime of the same class exists beyond every
specified prime rank. -/
theorem exists_prime_index_gt_with_residue_mod_six
    (a : ℕ) (ha : IsUnit ((a : ℕ) : ZMod 6)) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ RhGap.p m % 6 = a % 6 := by
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 6) ha (RhGap.p N)
  have hpq : RhGap.p (Nat.count Nat.Prime q) = q := Nat.nth_count hqp
  refine ⟨Nat.count Nat.Prime q, ?_, ?_⟩
  · have hprime : RhGap.p N < RhGap.p (Nat.count Nat.Prime q) := by
      rw [hpq]
      exact hqgt
    exact RhGap.p_strictMono.lt_iff_lt.mp hprime
  · rw [hpq]
    exact (ZMod.natCast_eq_natCast_iff' q a 6).mp hqmod

/-- From any genuine prime state `n ≥ 2`, one can return later to the SAME primitive residue.
We ask for `n+1 < m`, so the resulting return block contains at least two edges and has an
internal genuine prime available for composition/pivot provenance. -/
theorem exists_later_same_prime_residue
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ m : ℕ, n + 1 < m ∧ RhGap.p m % 6 = RhGap.p n % 6 := by
  rcases RhGap.prime_mod6_state hn with h1 | h5
  · have hu1 : IsUnit (((1 : ℕ) : ℕ) : ZMod 6) :=
      (ZMod.isUnit_iff_coprime 1 6).mpr (by decide)
    obtain ⟨m, hm, hres⟩ := exists_prime_index_gt_with_residue_mod_six 1 hu1 (n + 1)
    refine ⟨m, hm, ?_⟩
    rw [h1]
    simpa using hres
  · have hu5 : IsUnit (((5 : ℕ) : ℕ) : ZMod 6) :=
      (ZMod.isUnit_iff_coprime 5 6).mpr (by decide)
    obtain ⟨m, hm, hres⟩ := exists_prime_index_gt_with_residue_mod_six 5 hu5 (n + 1)
    refine ⟨m, hm, ?_⟩
    rw [h5]
    simpa using hres

/-- Equal primitive prime residues give equal grammar signs. -/
theorem sigma_eq_of_prime_residue_eq {n m : ℕ}
    (h : RhGap.p n % 6 = RhGap.p m % 6) :
    RhGap.sigma n = RhGap.sigma m := by
  unfold RhGap.sigma RhGap.phi RhGap.grammarPotentialV2
  rw [h]

/-! ## B. The defect-anchored block -/

/-- The data of one actual off-line mirror-pair defect extended to a genuine return of the
same prime history.  The zero is a PARAMETER of the type: no second zero can silently enter. -/
structure DefectAnchoredReturnData
    {T : ℝ} (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : Type where
  start : ℕ
  finish : ℕ
  start_ge_two : 2 ≤ start
  two_edges : start + 1 < finish
  changeFamily : RhGap.gnat start % 6 = 2 ∨ RhGap.gnat start % 6 = 4
  grammarWeight_ne_zero : RhGap.grammarWeight start 0 ≠ 0
  firstEdgeDefect :
    RhGap.RowContributionDefect rho (RhGap.reflectConjZero rho) start 0
  endpointPrimeResidue : RhGap.p finish % 6 = RhGap.p start % 6

namespace DefectAnchoredReturnData

variable {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (D : DefectAnchoredReturnData (T := T) rho)

/-- The selected block is not synthetic: its endpoints are the two real prime ranks stored in
`D`, and its length is their actual rank difference. -/
def block : RhGap.SelectedPrimeBlock where
  pStart := D.start
  pLen := D.finish - D.start
  start_ge_two := D.start_ge_two
  len_pos := Nat.sub_pos_of_lt
    (lt_trans (Nat.lt_succ_self D.start) D.two_edges)

@[simp] theorem block_start : D.block.pStart = D.start := rfl

@[simp] theorem block_end : D.block.pEnd = D.finish := by
  unfold block RhGap.SelectedPrimeBlock.pEnd
  change D.start + (D.finish - D.start) = D.finish
  exact Nat.add_sub_of_le
    (le_of_lt (lt_trans (Nat.lt_succ_self D.start) D.two_edges))

/-- The endpoints are the SAME primitive grammatical state. -/
theorem endpointSigma_eq : RhGap.sigma D.start = RhGap.sigma D.finish :=
  sigma_eq_of_prime_residue_eq D.endpointPrimeResidue.symm

/-- Exact grammatical return on the SAME block whose first edge carries the true pair defect. -/
theorem grammaticalReturn :
    (∏ n ∈ Finset.Ico D.block.pStart D.block.pEnd, (1 - 2 * RhGap.cross n)) = 1 := by
  rw [D.block_start, D.block_end]
  exact RhGap.prod_one_sub_two_cross_of_return
    D.start_ge_two (le_of_lt (lt_trans (Nat.lt_succ_self D.start) D.two_edges)) D.endpointSigma_eq

/-- The pair defect is literally the first edge of this return block. -/
theorem firstEdgeDefect_on_block :
    RhGap.RowContributionDefect rho (RhGap.reflectConjZero rho) D.block.pStart 0 := by
  simpa using D.firstEdgeDefect

/-- The H3 lossless ordered-prefix reading sees the very same defect whenever an exact ordered
mirror witness is supplied. -/
theorem prefixSteps_separate
    (W : RhGap.OrderedPositiveMirrorPairWitness T rho) :
    RhGap.constellationOrderedRowPrefixStep T D.block.pStart 0 W.zeroIndex
      ≠ RhGap.constellationOrderedRowPrefixStep T D.block.pStart 0 W.mirrorIndex :=
  W.prefixSteps_separate_of_defect D.block.pStart 0 D.firstEdgeDefect_on_block

/-- Perron-to-carrier provenance on the SAME defect-anchored return block, direct member. -/
theorem directPerronCarrierWeld :
    RhGap.centeredPerronResidueSignature rho (RhGap.p D.block.pStart : ℝ)
        / RhGap.centeredPerronResidueSignature rho (RhGap.p D.block.pEnd : ℝ)
      = (RhGap.canonicalCarrier rho).toBlockHolonomy D.block.pStart D.block.pEnd :=
  RhGap.centeredPerronResidueSignature_ratio_eq_carrier_holonomy rho D.block.start_lt_end.le

/-- Perron-to-carrier provenance on the same two endpoints, reflected member. -/
theorem reflectedPerronCarrierWeld :
    RhGap.centeredPerronResidueSignature (RhGap.reflectConjZero rho)
          (RhGap.p D.block.pStart : ℝ)
        / RhGap.centeredPerronResidueSignature (RhGap.reflectConjZero rho)
          (RhGap.p D.block.pEnd : ℝ)
      = (RhGap.canonicalCarrier (RhGap.reflectConjZero rho)).toBlockHolonomy
          D.block.pStart D.block.pEnd :=
  RhGap.centeredPerronResidueSignature_ratio_eq_carrier_holonomy
    (RhGap.reflectConjZero rho) D.block.start_lt_end.le

/-- The selected transport on this same block is exactly radial after removal of the common
height phase.  This records the semantic deformation but does not kill it. -/
theorem blockOperator_radial :
    RhGap.BlockCrossOperator D.block (rho : ℂ)
      = RhGap.blockRadialCrossOperator D.block ((rho : ℂ).re - 1 / 2) :=
  RhGap.blockCrossOperator_eq_radial D.block (rho : ℂ)

/-- Off line, the genuine grammatical return is NOT a return of the lifted member transport.
This theorem is an exact anti-conflation certificate on the newly aligned interval. -/
theorem offLine_transport_does_not_return
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ‖RhGap.trueZeroCarrier rho D.finish‖ ≠ ‖RhGap.trueZeroCarrier rho D.start‖ := by
  exact RhGap.grammatical_return_is_not_transport_return
    (lt_trans (Nat.lt_succ_self D.start) D.two_edges) D.endpointSigma_eq hoff

end DefectAnchoredReturnData

/-! ## C. Construction from the semantic contradiction case -/

/-- Every positive true zero assumed off line produces a genuine return block beginning EXACTLY
on a real `2/4` change-family row defect.  No extra mathematical hypothesis occurs. -/
theorem defectAnchoredReturnData_exists
    {T : ℝ} (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (DefectAnchoredReturnData (T := T) rho) := by
  obtain ⟨n, hn, hfam, hw, hvoice⟩ := RhGap.change_family_weighted_step_defect_proved hoff
  have hdef : RhGap.RowContributionDefect rho (RhGap.reflectConjZero rho) n 0 :=
    (RhGap.rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
      rho (RhGap.reflectConjZero rho) n 0 hw).1 hvoice
  obtain ⟨m, hnm, hres⟩ := exists_later_same_prime_residue n hn
  exact ⟨{
    start := n
    finish := m
    start_ge_two := hn
    two_edges := hnm
    changeFamily := hfam
    grammarWeight_ne_zero := hw
    firstEdgeDefect := hdef
    endpointPrimeResidue := hres
  }⟩

/-! ## D. Same-object semantic context -/

/-- This is the repaired same-object package demanded by the semantic strategy.  It combines the
real ordered mirror pair and the defect-anchored return for THE SAME parameter `rho`.
No naturality, criticality, branch equality, normality or RH statement is a field. -/
structure DefectAnchoredSameObjectContext
    {T : ℝ} (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : Type where
  zero_mem : rho ∈ RhGap.positiveRepresentatives T
  offLine : (rho : ℂ).re ≠ 1 / 2
  ordered : RhGap.OrderedPositiveMirrorPairWitness T rho
  anchoredReturn : DefectAnchoredReturnData (T := T) rho

/-- Construction of the repaired context from only the genuine positive zero and `hoff`. -/
theorem defectAnchoredSameObjectContext_exists
    {T : ℝ} (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (DefectAnchoredSameObjectContext (T := T) rho) := by
  have hpos : 0 < (rho : ℂ).im := by
    unfold RhGap.positiveRepresentatives at hmem
    rw [Finset.mem_filter] at hmem
    exact hmem.2
  have hT : |(rho : ℂ).im| < T := RhGap.positiveRepresentative_height_lt hmem
  obtain ⟨W⟩ := RhGap.orderedPositiveMirrorPairWitness_exists rho hpos hT
  obtain ⟨D⟩ := defectAnchoredReturnData_exists rho hmem hoff
  exact ⟨{
    zero_mem := hmem
    offLine := hoff
    ordered := W
    anchoredReturn := D
  }⟩

namespace DefectAnchoredSameObjectContext

variable {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : DefectAnchoredSameObjectContext (T := T) rho)

/-- H3 and the grammatical return now live on the SAME actual prime interval. -/
theorem prefixDefect_and_return :
    (RhGap.constellationOrderedRowPrefixStep T C.anchoredReturn.block.pStart 0 C.ordered.zeroIndex
      ≠ RhGap.constellationOrderedRowPrefixStep T C.anchoredReturn.block.pStart 0
          C.ordered.mirrorIndex)
      ∧
    (∏ n ∈ Finset.Ico C.anchoredReturn.block.pStart C.anchoredReturn.block.pEnd,
        (1 - 2 * RhGap.cross n)) = 1 :=
  ⟨C.anchoredReturn.prefixSteps_separate C.ordered,
    C.anchoredReturn.grammaticalReturn⟩

/-- The exact implementation boundary after the repair: off line, the same interval has a
closed finite grammatical skeleton AND a non-returning lifted member transport.  This is not a
contradiction; it is precisely the semantic situation in which an independently derived
naturality/equivariance law would have to act. -/
theorem finite_return_and_nonreturning_lift :
    (∏ n ∈ Finset.Ico C.anchoredReturn.block.pStart C.anchoredReturn.block.pEnd,
        (1 - 2 * RhGap.cross n)) = 1
      ∧
    ‖RhGap.trueZeroCarrier rho C.anchoredReturn.finish‖
      ≠ ‖RhGap.trueZeroCarrier rho C.anchoredReturn.start‖ :=
  ⟨C.anchoredReturn.grammaticalReturn,
    C.anchoredReturn.offLine_transport_does_not_return C.offLine⟩

end DefectAnchoredSameObjectContext

#print axioms RhGap.SemanticTransportClosure20260821.exists_later_same_prime_residue
#print axioms RhGap.SemanticTransportClosure20260821.defectAnchoredReturnData_exists
#print axioms RhGap.SemanticTransportClosure20260821.DefectAnchoredReturnData.grammaticalReturn
#print axioms RhGap.SemanticTransportClosure20260821.DefectAnchoredReturnData.directPerronCarrierWeld
#print axioms RhGap.SemanticTransportClosure20260821.defectAnchoredSameObjectContext_exists
#print axioms RhGap.SemanticTransportClosure20260821.DefectAnchoredSameObjectContext.prefixDefect_and_return

end RhGap.SemanticTransportClosure20260821
