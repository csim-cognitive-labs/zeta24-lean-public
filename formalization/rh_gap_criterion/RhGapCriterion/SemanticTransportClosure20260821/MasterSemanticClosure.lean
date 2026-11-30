/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.ActualGrammarReversalNaturality

/-!
# Master semantic closure and universalization

This file contains no new candidate rigidity.  It completes every logical step AFTER the
correctly typed R12 matrix naturality and certifies the exact force of the remaining arrow.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821

namespace MasterOffLineSemanticCase

variable {T : ℝ} (C : MasterOffLineSemanticCase T)

/-- Once the independently produced matrix naturality is available, the local contradiction is
immediate and no further semantic lemma is needed. -/
theorem contradiction_of_R12MatrixNaturality (hR12 : C.R12MatrixNaturality) : False :=
  C.offLine (C.R12MatrixNaturality_iff_critical.mp hR12)

/-- Exact scientific boundary: under the off-line contradiction hypothesis the SAME master
object satisfies all of R1--R11, while the correctly typed R12 matrix commutator is false. -/
theorem R1ThroughR11_and_not_R12MatrixNaturality :
    C.R1ThroughR11 ∧ ¬ C.R12MatrixNaturality :=
  ⟨C.R1ThroughR11_holds, C.not_R12MatrixNaturality_from_offLine⟩

end MasterOffLineSemanticCase

/-- Exact type of the still-required scientific producer, stated only on genuine semantic
contradiction cases and with R12 expressed as matrix commutation. -/
def MasterR12Producer : Prop :=
  ∀ (T : ℝ) (C : MasterOffLineSemanticCase T), C.R12MatrixNaturality

/-- Stronger presentation of the same missing arrow: all eleven already-derived semantic
rigidities imply R12 for every master contradiction case. -/
def R1ThroughR11ProducesR12 : Prop :=
  ∀ (T : ℝ) (C : MasterOffLineSemanticCase T),
    C.R1ThroughR11 → C.R12MatrixNaturality

/-- Since R1--R11 are already theorems on every master case, an implication from them to R12
is exactly the same as an unconditional master R12 producer. -/
theorem r1ThroughR11ProducesR12_iff_masterR12Producer :
    R1ThroughR11ProducesR12 ↔ MasterR12Producer := by
  constructor
  · intro H T C
    exact H T C C.R1ThroughR11_holds
  · intro H T C _
    exact H T C

/-- A positive-height off-line true zero can always be put in an explicit cutoff constellation. -/
theorem positive_offLine_zero_gives_master_case
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hpos : 0 < (rho : ℂ).im)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ T : ℝ, Nonempty (MasterOffLineSemanticCase T) := by
  let T : ℝ := |(rho : ℂ).im| + 1
  have hheight : |(rho : ℂ).im| < T := by
    dsimp [T]
    linarith
  have hmem : rho ∈ RhGap.positiveRepresentatives T := by
    unfold RhGap.positiveRepresentatives
    rw [Finset.mem_filter, RhGap.mem_heightConstellation]
    exact ⟨hheight, hpos⟩
  exact ⟨T, masterOffLineSemanticCase_exists T rho hmem hoff⟩

/-- A negative-height off-line true zero yields a positive-height master case through complex
conjugation, without changing its real part. -/
theorem negative_offLine_zero_gives_master_case
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hneg : (rho : ℂ).im < 0)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ T : ℝ, Nonempty (MasterOffLineSemanticCase T) := by
  let rhoc : {z : ℂ // RhGap.IsNontrivialZetaZero z} := RhGap.conjugateMate rho
  have hposc : 0 < (rhoc : ℂ).im := by
    dsimp [rhoc]
    rw [RhGap.conjugateMate_coe]
    simp only [Complex.conj_im]
    exact neg_pos.mpr hneg
  have hoffc : (rhoc : ℂ).re ≠ 1 / 2 := by
    intro hc
    apply hoff
    dsimp [rhoc] at hc
    rw [RhGap.conjugateMate_coe] at hc
    simpa using hc
  exact positive_offLine_zero_gives_master_case rhoc hposc hoffc

/-- Every hypothetical off-line true zero, of either sign of height, produces a master semantic
case.  The real-axis case is excluded by the existing nontrivial-zero theorem. -/
theorem offLine_zero_gives_master_case
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ T : ℝ, Nonempty (MasterOffLineSemanticCase T) := by
  have him : (rho : ℂ).im ≠ 0 := RhGap.nontrivial_zeta_zero_im_ne_zero rho.property
  rcases lt_or_gt_of_ne him with hneg | hpos
  · exact negative_offLine_zero_gives_master_case rho hneg hoff
  · exact positive_offLine_zero_gives_master_case rho hpos hoff

/-- Full downstream closure: a genuine producer of the matrix naturality on every master
contradiction case proves RH. -/
theorem riemannHypothesis_of_masterR12Producer
    (H : MasterR12Producer) : RiemannHypothesis := by
  intro rho hzero htriv hneOne
  let z : {z : ℂ // RhGap.IsNontrivialZetaZero z} := ⟨rho, ⟨hzero, htriv, hneOne⟩⟩
  by_contra hoff
  obtain ⟨T, ⟨C⟩⟩ := offLine_zero_gives_master_case z hoff
  exact C.contradiction_of_R12MatrixNaturality (H T C)

/-- Force accounting in the opposite direction.  Under RH there are no off-line master cases,
so `MasterR12Producer` is vacuously inhabited.  This theorem is not used as a producer. -/
theorem masterR12Producer_of_riemannHypothesis
    (hRH : RiemannHypothesis) : MasterR12Producer := by
  intro T C
  have hcritical : (C.zero : ℂ).re = 1 / 2 :=
    hRH (C.zero : ℂ) C.zero.property.1 C.zero.property.2.1 C.zero.property.2.2
  exact (C.offLine hcritical).elim

/-- Exact strength certificate: proving the universal producer as a bare proposition is already
proving RH. -/
theorem masterR12Producer_iff_riemannHypothesis :
    MasterR12Producer ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_masterR12Producer, masterR12Producer_of_riemannHypothesis⟩

/-- Machine-level certification that the apparently weaker statement "R1--R11 imply R12" is
itself exactly RH-strength.  This prevents any rearrangement of the already-proved eleven
rigidities from being mistaken for a new closure theorem. -/
theorem r1ThroughR11ProducesR12_iff_riemannHypothesis :
    R1ThroughR11ProducesR12 ↔ RiemannHypothesis :=
  r1ThroughR11ProducesR12_iff_masterR12Producer.trans masterR12Producer_iff_riemannHypothesis

#print axioms RhGap.SemanticTransportClosure20260821.MasterOffLineSemanticCase.contradiction_of_R12MatrixNaturality
#print axioms RhGap.SemanticTransportClosure20260821.MasterOffLineSemanticCase.R1ThroughR11_and_not_R12MatrixNaturality
#print axioms RhGap.SemanticTransportClosure20260821.r1ThroughR11ProducesR12_iff_masterR12Producer
#print axioms RhGap.SemanticTransportClosure20260821.offLine_zero_gives_master_case
#print axioms RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_masterR12Producer
#print axioms RhGap.SemanticTransportClosure20260821.masterR12Producer_iff_riemannHypothesis
#print axioms RhGap.SemanticTransportClosure20260821.r1ThroughR11ProducesR12_iff_riemannHypothesis

end RhGap.SemanticTransportClosure20260821
