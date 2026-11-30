/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.FiniteGrammar
import RhGapCriterion.SemanticTransportClosure20260821.TransformedReturnAlgebra

/-!
# Transformed grammar lift — semantic rebuild 2026-08-21

This module places the finite grammatical return and the radial Harmonic-Tower lift in the SAME
object.  It is the formal counterpart of `M~_rho = M ⋉ kappa_rho` at the minimal return block.

It proves two things simultaneously:

1. the discrete return/pivot/support rigidities and the reciprocal radial return all coexist;
2. they still allow every radial defect until an additional naturality/fixed-symmetry law is
   proved.
-/

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

/-- One transformed realization of the canonical split return. -/
structure TransformedReturnCase where
  ratio : ℝ
  one_lt_ratio : 1 < ratio
  defect : ℝ

/-- Its fixed finite grammatical skeleton. -/
def TransformedReturnCase.block (_C : TransformedReturnCase) : ReturnBlock := splitReturnBlock

/-- Its radial two-branch Tower lift. -/
noncomputable def TransformedReturnCase.radial (C : TransformedReturnCase) : TwoBranchTransport :=
  radialTransport C.ratio C.defect

/-- Harmonic-stage radial lift of the same partnered return. -/
noncomputable def TransformedReturnCase.stageRadial
    (C : TransformedReturnCase) (m : ℕ) : TwoBranchTransport :=
  stageRadialTransport C.ratio m C.defect

/-- All discrete grammatical rigidities of the canonical return, packaged on the SAME case. -/
structure DiscreteReturnRigidity (C : TransformedReturnCase) : Prop where
  returns : C.block.exit = C.block.entry
  incoming : transitionOf C.block.entry C.block.pivot = GrammarTransition.minusToPlus
  outgoing : transitionOf C.block.pivot C.block.exit = GrammarTransition.plusToMinus
  orientationsReverse :
    reverseTransition (transitionOf C.block.entry C.block.pivot)
      = transitionOf C.block.pivot C.block.exit
  oddSupportPattern :
    ¬ oddStageSupport C.block.entry ∧
    oddStageSupport C.block.pivot ∧
    ¬ oddStageSupport C.block.exit
  evenSupportPattern :
    evenStageSupport C.block.entry ∧
    evenStageSupport C.block.pivot ∧
    evenStageSupport C.block.exit

/-- The finite skeleton rigidities hold for every radial defect because they belong to the
underlying grammar. -/
theorem discreteReturnRigidity_holds (C : TransformedReturnCase) :
    DiscreteReturnRigidity C := by
  exact {
    returns := rfl
    incoming := rfl
    outgoing := rfl
    orientationsReverse := rfl
    oddSupportPattern := by simp [TransformedReturnCase.block, splitReturnBlock, oddStageSupport]
    evenSupportPattern := by simp [evenStageSupport]
  }

/-- Radial covariance/return rigidities on the SAME case. -/
structure RadialReturnRigidity (C : TransformedReturnCase) : Prop where
  reciprocalReturn : returnProduct C.radial = 1
  mirrorReversal : reverse C.radial = radialTransport C.ratio (-C.defect)
  reversalInvolutive : reverse (reverse C.radial) = C.radial
  everyStageReturns : ∀ m : ℕ, returnProduct (C.stageRadial m) = 1

/-- The radial return rigidities also hold for every defect. -/
theorem radialReturnRigidity_holds (C : TransformedReturnCase) :
    RadialReturnRigidity C := by
  have hpos : 0 < C.ratio := lt_trans zero_lt_one C.one_lt_ratio
  exact {
    reciprocalReturn := radial_returnProduct_eq_one hpos
    mirrorReversal := reverse_radialTransport C.ratio C.defect
    reversalInvolutive := reverse_reverse C.radial
    everyStageReturns := fun m => stage_returnProduct_eq_one hpos m C.defect
  }

/-- Cumulative known rigidity: finite grammar AND transformed radial return are both attached to
one case. -/
def CumulativeKnownRigidity (C : TransformedReturnCase) : Prop :=
  DiscreteReturnRigidity C ∧ RadialReturnRigidity C

/-- Every transformed return case satisfies all of these cumulative known rigidities. -/
theorem cumulativeKnownRigidity_holds (C : TransformedReturnCase) :
    CumulativeKnownRigidity C :=
  ⟨discreteReturnRigidity_holds C, radialReturnRigidity_holds C⟩

/-- Naturality of the transformed lift on this complete return object. -/
def TransformedReturnCase.Natural (C : TransformedReturnCase) : Prop :=
  NaturalUnderReversal C.radial

/-- On the cumulative object, naturality is still exactly zero radial defect. -/
theorem transformedReturnCase_natural_iff_defect_zero (C : TransformedReturnCase) :
    C.Natural ↔ C.defect = 0 := by
  exact radial_naturality_iff_defect_zero C.one_lt_ratio

/-- **FULL CUMULATIVE COUNTERCONTROL.**  There is a single object carrying the finite return,
pivot, opposite orientations, odd/even Tower support, reciprocal mirror transport, exact return
at every stage, AND a nonzero radial defect.  Thus these combined rigidities do not logically
force naturality. -/
theorem cumulative_rigidities_admit_offline_case (R : ℝ) (hR : 1 < R) :
    ∃ C : TransformedReturnCase,
      CumulativeKnownRigidity C ∧ C.defect ≠ 0 ∧ ¬ C.Natural := by
  let C : TransformedReturnCase := ⟨R, hR, 1⟩
  refine ⟨C, cumulativeKnownRigidity_holds C, ?_, ?_⟩
  · norm_num [C]
  · intro hnat
    have hzero := (transformedReturnCase_natural_iff_defect_zero C).mp hnat
    norm_num [C] at hzero

/-- Consequently no theorem using ONLY `CumulativeKnownRigidity` can force naturality for every
case. -/
theorem cumulativeKnownRigidity_does_not_force_naturality (R : ℝ) (hR : 1 < R) :
    ¬ (∀ C : TransformedReturnCase,
      C.ratio = R → CumulativeKnownRigidity C → C.Natural) := by
  intro H
  let C : TransformedReturnCase := ⟨R, hR, 1⟩
  have hnat : C.Natural := H C rfl (cumulativeKnownRigidity_holds C)
  have hzero := (transformedReturnCase_natural_iff_defect_zero C).mp hnat
  norm_num [C] at hzero

#print axioms RhGap.SemanticTransportClosure20260821.discreteReturnRigidity_holds
#print axioms RhGap.SemanticTransportClosure20260821.radialReturnRigidity_holds
#print axioms RhGap.SemanticTransportClosure20260821.transformedReturnCase_natural_iff_defect_zero
#print axioms RhGap.SemanticTransportClosure20260821.cumulative_rigidities_admit_offline_case
#print axioms
  RhGap.SemanticTransportClosure20260821.cumulativeKnownRigidity_does_not_force_naturality

end RhGap.SemanticTransportClosure20260821
