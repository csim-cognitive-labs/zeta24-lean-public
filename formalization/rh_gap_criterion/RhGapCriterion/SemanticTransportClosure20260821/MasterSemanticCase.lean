/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.ActualOrderedPairReturnContext

/-!
# Master semantic case — exact implementation of R1--R11

This module removes an implementation artefact from the active semantic proof spine.
The semantic strategy never requires the transported prime block to be the historical
"pair-sensitive defect column".  It requires one real partnered interval on which the SAME
true zero, the SAME prime grammar, the harmonic transport, composition, pivot, return and
reflection are all read together.

We therefore choose the genuine prime-history return block `[p 2,p 4] = [5,11]` from the
beginning.  This block is not synthetic: its two real edges are `tau51` and `tau15`, its pivot
is the genuine prime `p 3 = 7`, and its entry and exit are the same grammar state.  The block
is attached to the SAME chosen true zero through `canonicalLocalizedPartnershipAtCutoff`.

The exact ordered mirror-pair context comes from Round27I and is attached to that same zero.
Thus R1--R11 are represented on one semantic case without assuming criticality, branch
equality, unit modulus, normality, unitarity, or reversal naturality.

R12 is deliberately represented only after this package: any theorem producing it must use
additional structure, because the generic radial countermodel proves that R1--R11 alone do
not imply it.
-/

open Complex Matrix Finset BigOperators

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-! ## A. Generic radial realization on the actual localized partnership type -/

/-- Radial transport attached directly to any actual localized partnership. -/
def localizedRadialTransport {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) : TwoBranchTransport :=
  radialTransport P.block.ratio P.defect.radial

/-- Harmonic-stage radial transport of the same localized partnership. -/
def localizedStageRadialTransport {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) (m : ℕ) : TwoBranchTransport :=
  stageRadialTransport P.block.ratio m P.defect.radial

/-- The direct radial reading is exactly the direct entry of the real normalized operator. -/
theorem localizedRadialTransport_direct_eq_operator {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    ((localizedRadialTransport P).direct : ℂ) = P.operator 0 1 := by
  have h := (RhGap.localizedPartnershipCoverage_holds P).defectTransport.signedRadialReadout
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simpa [localizedRadialTransport, radialTransport] using h01.symm

/-- The reflected radial reading is exactly the reflected entry of the SAME operator. -/
theorem localizedRadialTransport_reflected_eq_operator {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    ((localizedRadialTransport P).reflected : ℂ) = P.operator 1 0 := by
  have h := (RhGap.localizedPartnershipCoverage_holds P).defectTransport.signedRadialReadout
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
  simpa [localizedRadialTransport, radialTransport] using h10.symm

/-- R11 covariance: reversal exchanges the two radial readings and sends `d` to `-d`. -/
theorem localizedRadialTransport_mirrorReversal {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    reverse (localizedRadialTransport P)
      = radialTransport P.block.ratio (-P.defect.radial) := by
  exact reverse_radialTransport _ _

/-- Reciprocal return of the radial pair on the same real block. -/
theorem localizedRadialTransport_returnProduct {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    returnProduct (localizedRadialTransport P) = 1 :=
  radial_returnProduct_eq_one P.block.ratio_pos

/-- The reciprocal return persists at every harmonic stage. -/
theorem localizedRadialTransport_everyStageReturns {T : ℝ}
    (P : RhGap.CanonicalLocalizedZeroPrimePartnership T) :
    ∀ m : ℕ, returnProduct (localizedStageRadialTransport P m) = 1 := by
  intro m
  exact stage_returnProduct_eq_one P.block.ratio_pos m P.defect.radial

/-! ## B. One exact off-line semantic case -/

/-- The semantic contradiction case around one genuine positive true zero. -/
structure MasterOffLineSemanticCase (T : ℝ) where
  zero : {z : ℂ // RhGap.IsNontrivialZetaZero z}
  zero_mem : zero ∈ RhGap.positiveRepresentatives T
  offLine : (zero : ℂ).re ≠ 1 / 2
  ordered : RhGap.OrderedPositiveMirrorPairWitness T zero
  partnership : RhGap.CanonicalLocalizedZeroPrimePartnership T
  partnership_zero : partnership.zero = zero
  partnership_block : partnership.block = RhGap.terminalPrimeBlock

/-- Every chosen positive true zero assumed off the critical line gives the master case.
No terminal property is inserted into the constructor. -/
theorem masterOffLineSemanticCase_exists
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (MasterOffLineSemanticCase T) := by
  have hpos : 0 < (rho : ℂ).im := by
    unfold RhGap.positiveRepresentatives at hrho
    rw [Finset.mem_filter] at hrho
    exact hrho.2
  have hT : |(rho : ℂ).im| < T := RhGap.positiveRepresentative_height_lt hrho
  obtain ⟨O⟩ := RhGap.orderedPositiveMirrorPairWitness_exists rho hpos hT
  let P := RhGap.canonicalLocalizedPartnershipAtCutoff
    T rho hT RhGap.terminalPrimeBlock 0 0
  exact ⟨{
    zero := rho
    zero_mem := hrho
    offLine := hoff
    ordered := O
    partnership := P
    partnership_zero := rfl
    partnership_block := rfl
  }⟩

/-- Same master-case constructor with the supplied true-zero identity retained in the result
type.  Use this form when composing several existential constructions on one exact member. -/
theorem masterOffLineSemanticCase_exists_same_zero
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hrho : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ M : MasterOffLineSemanticCase T, M.zero = rho := by
  have hpos : 0 < (rho : ℂ).im := by
    unfold RhGap.positiveRepresentatives at hrho
    rw [Finset.mem_filter] at hrho
    exact hrho.2
  have hT : |(rho : ℂ).im| < T := RhGap.positiveRepresentative_height_lt hrho
  obtain ⟨O⟩ := RhGap.orderedPositiveMirrorPairWitness_exists rho hpos hT
  let P := RhGap.canonicalLocalizedPartnershipAtCutoff
    T rho hT RhGap.terminalPrimeBlock 0 0
  exact ⟨{
    zero := rho
    zero_mem := hrho
    offLine := hoff
    ordered := O
    partnership := P
    partnership_zero := rfl
    partnership_block := rfl
  }, rfl⟩

namespace MasterOffLineSemanticCase

variable {T : ℝ} (C : MasterOffLineSemanticCase T)

/-- R1 — the member is a genuine nontrivial zeta zero. -/
theorem R1_trueZero : RhGap.IsNontrivialZetaZero (C.zero : ℂ) := C.zero.property

/-- R2 — the exact functional mirror is again a genuine nontrivial zeta zero. -/
theorem R2_trueMirror :
    RhGap.IsNontrivialZetaZero ((RhGap.reflectConjZero C.zero : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℂ) :=
  (RhGap.reflectConjZero C.zero).property

/-- R3 — the exact chosen pair has the same height. -/
theorem R3_sameHeight :
    ((RhGap.reflectConjZero C.zero : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℂ).im
      = (C.zero : ℂ).im :=
  RhGap.reflectConjZero_im C.zero

/-- Off line, the two exact rows are distinct. -/
theorem exactOrderedRows_distinct : C.ordered.zeroIndex ≠ C.ordered.mirrorIndex := by
  intro hidx
  let rows := RhGap.orderedPositiveRepresentatives T
  have hfin :
      (⟨C.ordered.zeroIndex, C.ordered.zeroIndex_lt⟩ : Fin rows.length)
        = ⟨C.ordered.mirrorIndex, C.ordered.mirrorIndex_lt⟩ := by
    apply Fin.ext
    exact hidx
  have hget :
      rows.get ⟨C.ordered.zeroIndex, C.ordered.zeroIndex_lt⟩
        = rows.get ⟨C.ordered.mirrorIndex, C.ordered.mirrorIndex_lt⟩ :=
    congrArg (fun i : Fin rows.length => rows.get i) hfin
  have hz :
      rows.get ⟨C.ordered.zeroIndex, C.ordered.zeroIndex_lt⟩ = C.zero := by
    simpa [rows, List.get_eq_getElem] using C.ordered.zeroAt
  have hm :
      rows.get ⟨C.ordered.mirrorIndex, C.ordered.mirrorIndex_lt⟩
        = RhGap.reflectConjZero C.zero := by
    simpa [rows, List.get_eq_getElem] using C.ordered.mirrorAt
  have hval : C.zero = RhGap.reflectConjZero C.zero :=
    hz.symm.trans (hget.trans hm)
  exact (RhGap.reflectConjZero_ne_self_iff.mpr C.offLine) hval.symm

/-- R4 — exact pair-specific ordered trouble: every internal height gap between the two
actual positions of `rho` and `rho*` is zero. -/
theorem R4_exactOrderedTrouble :
    (∀ j ∈ Finset.Ico C.ordered.zeroIndex C.ordered.mirrorIndex,
        ∃ hj : j < (RhGap.constellationGaps T).length,
          (RhGap.constellationGaps T)[j]'hj = 0)
      ∨
    (∀ j ∈ Finset.Ico C.ordered.mirrorIndex C.ordered.zeroIndex,
        ∃ hj : j < (RhGap.constellationGaps T).length,
          (RhGap.constellationGaps T)[j]'hj = 0) :=
  C.ordered.internal_constellation_gaps_zero_between

/-- R5 — the local partnership carries exactly the same chosen true zero. -/
theorem R5_samePartneredZero : C.partnership.zero = C.zero := C.partnership_zero

/-- R5 — the global source of that partnership is the canonical real zero source. -/
theorem R5_globalSourceCanonical :
    C.partnership.capture.source = RhGap.canonicalZetaZeroSource :=
  C.partnership.source_canonical

/-- R6 — on the active block, the zero-encoded grammar is exactly the canonical prime grammar.
This is a theorem through the zero channel, not a field inserted in the master case. -/
theorem R6_samePrimeGrammar :
    C.partnership.capture.primeSide
      = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
          C.partnership.capture.primeStart C.partnership.capture.primeLength :=
  C.partnership.capture.primeSide_eq_M C.partnership.source_canonical

/-- The active master block really is `[2,4)`. -/
theorem activeBlock_start : C.partnership.block.pStart = 2 := by
  rw [C.partnership_block]
  rfl

theorem activeBlock_end : C.partnership.block.pEnd = 4 := by
  rw [C.partnership_block]
  rfl

/-- R7 — the harmonic radial transport of the SAME partnership is exactly its real operator. -/
theorem R7_actualTransportReadout :
    ((localizedRadialTransport C.partnership).direct : ℂ) = C.partnership.operator 0 1
      ∧ ((localizedRadialTransport C.partnership).reflected : ℂ) = C.partnership.operator 1 0 :=
  ⟨localizedRadialTransport_direct_eq_operator C.partnership,
    localizedRadialTransport_reflected_eq_operator C.partnership⟩

/-- R8 — exact composition law on the SAME active interval. -/
theorem R8_composition :
    (∏ n ∈ Finset.Ico C.partnership.block.pStart C.partnership.block.pEnd,
        (1 - 2 * RhGap.cross n))
      = RhGap.sigma C.partnership.block.pStart * RhGap.sigma C.partnership.block.pEnd :=
  RhGap.prod_one_sub_two_cross C.partnership.block.start_ge_two
    C.partnership.block.start_lt_end.le

/-- R9 — the SAME active block has the genuine central prime `p 3 = 7`. -/
theorem R9_pivot :
    Nat.Prime (RhGap.p 3)
      ∧ RhGap.p C.partnership.block.pStart < RhGap.p 3
      ∧ RhGap.p 3 < RhGap.p C.partnership.block.pEnd := by
  rw [C.partnership_block]
  exact ⟨RhGap.canonical_pivot_prime, RhGap.canonical_pivot_between.1,
    RhGap.canonical_pivot_between.2⟩

/-- The zero-encoded active block has the same grammar state at entry and exit. -/
theorem activePrimeSide_entry_eq_exit :
    C.partnership.capture.primeSide.entry = C.partnership.capture.primeSide.exitState := by
  rw [← C.partnership.block_entry_from_primeSide,
    ← C.partnership.block_exit_from_primeSide, C.partnership_block]
  change RhGap.p 2 % 6 = RhGap.p 4 % 6
  rw [RhGap.p_two, RhGap.p_four]

/-- R10 — the SAME active interval is a genuine grammatical return. -/
theorem R10_actualReturn :
    (∏ n ∈ Finset.Ico C.partnership.block.pStart C.partnership.block.pEnd,
        (1 - 2 * RhGap.cross n)) = 1 :=
  C.partnership.block_grammatical_return C.activePrimeSide_entry_eq_exit

/-- R10 — the two actual oriented changes of this same block are `tau51` then `tau15`. -/
theorem R10_actualReturnEdges :
    RhGap.grammarTransformIndicator RhGap.Transform6.tau51 C.partnership.block.pStart = 1
      ∧ RhGap.grammarTransformIndicator RhGap.Transform6.tau15
          (C.partnership.block.pStart + 1) = 1 := by
  rw [C.partnership_block]
  change RhGap.grammarTransformIndicator RhGap.Transform6.tau51 2 = 1
    ∧ RhGap.grammarTransformIndicator RhGap.Transform6.tau15 3 = 1
  exact (RhGap.sigmaPattern_iff_transitionPair (n := 2) (by norm_num)).1
    ⟨RhGap.sigma_two, RhGap.sigma_three, RhGap.sigma_four⟩

/-- R10 control — radial reciprocal closure holds on the SAME active return block. -/
theorem R10_radialReciprocalReturn :
    returnProduct (localizedRadialTransport C.partnership) = 1 :=
  localizedRadialTransport_returnProduct C.partnership

/-- R11 — exact mirror covariance of the SAME transported partnership. -/
theorem R11_mirrorReversal :
    reverse (localizedRadialTransport C.partnership)
      = radialTransport C.partnership.block.ratio (-C.partnership.defect.radial) :=
  localizedRadialTransport_mirrorReversal C.partnership

/-- All harmonic stages keep the reciprocal return on the same active case. -/
theorem stagePersistence :
    ∀ m : ℕ, returnProduct (localizedStageRadialTransport C.partnership m) = 1 :=
  localizedRadialTransport_everyStageReturns C.partnership

/-- Exact nonzero radial defect of the contradiction case. -/
theorem radialDefect_ne_zero : C.partnership.defect.radial ≠ 0 := by
  rw [C.partnership.radial_eq, C.partnership_zero]
  intro h
  apply C.offLine
  linarith

/-- R1--R11 as one machine-checkable package over the same zero and same active return block. -/
structure R1ThroughR11 : Prop where
  r1 : RhGap.IsNontrivialZetaZero (C.zero : ℂ)
  r2 : RhGap.IsNontrivialZetaZero
    ((RhGap.reflectConjZero C.zero : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℂ)
  r3 : ((RhGap.reflectConjZero C.zero : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℂ).im
      = (C.zero : ℂ).im
  r4 :
    (∀ j ∈ Finset.Ico C.ordered.zeroIndex C.ordered.mirrorIndex,
        ∃ hj : j < (RhGap.constellationGaps T).length,
          (RhGap.constellationGaps T)[j]'hj = 0)
      ∨
    (∀ j ∈ Finset.Ico C.ordered.mirrorIndex C.ordered.zeroIndex,
        ∃ hj : j < (RhGap.constellationGaps T).length,
          (RhGap.constellationGaps T)[j]'hj = 0)
  r5 : C.partnership.zero = C.zero
  r6 : C.partnership.capture.primeSide
      = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
          C.partnership.capture.primeStart C.partnership.capture.primeLength
  r7 : ((localizedRadialTransport C.partnership).direct : ℂ) = C.partnership.operator 0 1
      ∧ ((localizedRadialTransport C.partnership).reflected : ℂ) = C.partnership.operator 1 0
  r8 :
    (∏ n ∈ Finset.Ico C.partnership.block.pStart C.partnership.block.pEnd,
        (1 - 2 * RhGap.cross n))
      = RhGap.sigma C.partnership.block.pStart * RhGap.sigma C.partnership.block.pEnd
  r9 : Nat.Prime (RhGap.p 3)
      ∧ RhGap.p C.partnership.block.pStart < RhGap.p 3
      ∧ RhGap.p 3 < RhGap.p C.partnership.block.pEnd
  r10 :
    (∏ n ∈ Finset.Ico C.partnership.block.pStart C.partnership.block.pEnd,
        (1 - 2 * RhGap.cross n)) = 1
  r11 :
    reverse (localizedRadialTransport C.partnership)
      = radialTransport C.partnership.block.ratio (-C.partnership.defect.radial)

/-- R1--R11 are all derived, with no extra premise beyond choosing the genuine off-line zero. -/
theorem R1ThroughR11_holds : C.R1ThroughR11 := {
  r1 := C.R1_trueZero
  r2 := C.R2_trueMirror
  r3 := C.R3_sameHeight
  r4 := C.R4_exactOrderedTrouble
  r5 := C.R5_samePartneredZero
  r6 := C.R6_samePrimeGrammar
  r7 := C.R7_actualTransportReadout
  r8 := C.R8_composition
  r9 := C.R9_pivot
  r10 := C.R10_actualReturn
  r11 := C.R11_mirrorReversal
}

/-! ## C. R12 readout on the exact master carrier -/

/-- R12 on the exact master partnership.  This definition is not a premise of R1--R11. -/
def R12Naturality : Prop := NaturalUnderReversal (localizedRadialTransport C.partnership)

/-- Force accounting: on the exact master carrier, R12 is equivalent to criticality. -/
theorem R12Naturality_iff_critical :
    C.R12Naturality ↔ (C.zero : ℂ).re = 1 / 2 := by
  rw [R12Naturality, localizedRadialTransport,
    radial_naturality_iff_defect_zero C.partnership.block.one_lt_ratio]
  constructor
  · intro hd
    have hrad := C.partnership.radial_eq
    rw [C.partnership_zero] at hrad
    linarith
  · intro hcrit
    have hrad := C.partnership.radial_eq
    rw [C.partnership_zero, hcrit] at hrad
    linarith

/-- The assumed off-line case cannot satisfy R12 unless an independent semantic producer
forces the contradiction. -/
theorem not_R12_from_offLine : ¬ C.R12Naturality := by
  intro hnat
  exact C.offLine (C.R12Naturality_iff_critical.mp hnat)

end MasterOffLineSemanticCase

#print axioms RhGap.SemanticTransportClosure20260821.localizedRadialTransport_direct_eq_operator
#print axioms RhGap.SemanticTransportClosure20260821.localizedRadialTransport_reflected_eq_operator
#print axioms RhGap.SemanticTransportClosure20260821.masterOffLineSemanticCase_exists
#print axioms RhGap.SemanticTransportClosure20260821.masterOffLineSemanticCase_exists_same_zero
#print axioms RhGap.SemanticTransportClosure20260821.MasterOffLineSemanticCase.R1ThroughR11_holds
#print axioms RhGap.SemanticTransportClosure20260821.MasterOffLineSemanticCase.R12Naturality_iff_critical

end RhGap.SemanticTransportClosure20260821
