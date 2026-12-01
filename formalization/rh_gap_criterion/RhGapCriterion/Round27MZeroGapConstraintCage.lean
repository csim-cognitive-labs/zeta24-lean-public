/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.Round27LPairwiseHeightFiberRigidity
import RhGapCriterion.ScientificRebuild20260829.MirrorGapEventConstruction
import RhGapCriterion.ScientificRebuild20260829.PreOffTowerPrimeGapCoupling
import RhGapCriterion.ScientificRebuild20260829.TrueZeroQuartetPrimeEdgeTransport
import RhGapCriterion.TrueZeroE44MirrorContactRigidity
import RhGapCriterion.Round26ECTerminalSocketClassification

/-!
# Round 27-M — zero-gap multi-constraint cage

This module is only the formal transcription of E54 / the second mathematical master.
It does not justify any mathematical statement.  It packages, on the SAME genuine OFF member,
multiple already established consequences which had previously been spread across separate
routes.

No raw zero-height gap is equated with a prime gap.
-/

open Complex Finset

noncomputable section

namespace RhGap.ScientificRebuild20260901

abbrev TrueZero := {z : ℂ // RhGap.IsNontrivialZetaZero z}
abbrev FiberEntry (T : ℝ) (rho : TrueZero) :=
  RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry T rho

/-- A same-object packet collecting the independent exact constraints around one genuine OFF
member.  The packet contains no terminal fidelity/naturality assumption. -/
structure ZeroGapConstraintCage (T : ℝ) (rho : TrueZero) : Type where
  entry : FiberEntry T rho
  quartet : RhGap.TrueZeroQuartet
  quartet_seed : quartet.seed = rho

  mirror_distinct : RhGap.reflectConjZero rho ≠ rho
  mirror_same_height : (RhGap.reflectConjZero rho : ℂ).im = (rho : ℂ).im
  mirror_complementary_re : (RhGap.reflectConjZero rho : ℂ).re = 1 - (rho : ℂ).re
  mirror_same_multiplicity :
    RhGap.zetaZeroMultiplicity (RhGap.reflectConjZero rho : ℂ)
      = RhGap.zetaZeroMultiplicity (rho : ℂ)

  actual_ordered_zero_gap :
    RhGap.orderedInternalGapWithNext T entry.zeroGapIndex = some 0

  contact_pair_recovers_member :
    RhGap.e44TangentRecoveredBeta
        (RhGap.trueZeroTangentContact rho entry.contactIndex)
        (RhGap.trueZeroTangentStageRight rho entry.contactIndex entry.stage) entry.stage
        = (rho : ℂ).re
      ∧ RhGap.e44RecoveredGamma
        (RhGap.trueZeroTangentContact rho entry.contactIndex)
        (RhGap.trueZeroTangentStageRight rho entry.contactIndex entry.stage) entry.stage
        = (rho : ℂ).im

  mirror_contact_distinct :
    RhGap.trueZeroTangentContact rho entry.contactIndex ≠
      RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) entry.contactIndex

  no_common_E44_contact :
    ∀ {L R : ℝ} {m : ℕ}, 1 ≤ m →
      ¬ (RhGap.E44EliminatedLaw L R m (rho : ℂ).re
        ∧ RhGap.E44EliminatedLaw L R m (1 - (rho : ℂ).re))

  e44_radial_defect_nonzero :
    ∀ m : ℕ, 1 ≤ m → RhGap.e44RadialDefectFromBeta m (rho : ℂ).re ≠ 0

  reconstructed_grammar_same_block :
    RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
        entry.event.block.pStart entry.event.block.pLen
      = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
          RhGap.zerosPrimeGap entry.event.block.pStart entry.event.block.pLen

  vonMangoldt_prime_gap_exact :
    RhGap.zerosPrimeGap entry.primeGapIndex = RhGap.gnat entry.primeGapIndex
  canonical_prime_gap_positive : 0 < RhGap.gnat entry.primeGapIndex
  canonical_prime_log_width_positive :
    0 < RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth entry.primeGapIndex

  scalar_height_span_same_for_mirror :
    RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge
        (RhGap.reflectConjZero rho : ℂ).im entry.primeGapIndex
      = RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge
          (rho : ℂ).im entry.primeGapIndex

  lossless_prime_edge_gap_nonzero :
    RhGap.ScientificRebuild20260829.transformedZeroGapOnPrimeEdge
        (rho : ℂ) (RhGap.reflectConjZero rho : ℂ) entry.primeGapIndex ≠ (0, 0)

  vonMangoldt_lossless_gap_same_as_canonical :
    RhGap.ScientificRebuild20260829.transformedZeroGapOnVonMangoldtEdge
        (rho : ℂ) (RhGap.reflectConjZero rho : ℂ) entry.primeGapIndex
      = RhGap.ScientificRebuild20260829.transformedZeroGapOnPrimeEdge
          (rho : ℂ) (RhGap.reflectConjZero rho : ℂ) entry.primeGapIndex

  quartet_card_four : quartet.members.card = 4
  quartet_all_multiplicities_equal :
    RhGap.zetaZeroMultiplicity (quartet.conjugateMember : ℂ)
        = RhGap.zetaZeroMultiplicity (quartet.seed : ℂ)
      ∧ RhGap.zetaZeroMultiplicity (quartet.sameHeightMirror : ℂ)
        = RhGap.zetaZeroMultiplicity (quartet.seed : ℂ)
      ∧ RhGap.zetaZeroMultiplicity (quartet.oppositeHeightMirror : ℂ)
        = RhGap.zetaZeroMultiplicity (quartet.seed : ℂ)

  quartet_six_voice_separations :
    RhGap.ScientificRebuild20260829.QuartetAllSixVoiceSeparations
      quartet entry.primeGapIndex

/-- Every genuine positive OFF member generates the full multi-constraint cage. -/
theorem zeroGapConstraintCage_of_off
    (T : ℝ) (rho : TrueZero)
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    Nonempty (ZeroGapConstraintCage T rho) := by
  obtain ⟨E⟩ :=
    RhGap.ScientificRebuild20260829.fiberedMirrorGapEntry_exists T rho hmem hoff
  let Q : RhGap.TrueZeroQuartet := ⟨rho, hoff⟩
  have hne : rho ≠ RhGap.reflectConjZero rho := by
    intro h
    exact (RhGap.reflectConjZero_ne_self_iff.mpr hoff) h.symm
  have hbetaPos : 0 < (rho : ℂ).re :=
    RhGap.re_pos_of_nontrivial_zeta_zero rho.property.1 rho.property.2.1
  have hbetaNe : (rho : ℂ).re ≠ 0 := ne_of_gt hbetaPos
  refine ⟨{
    entry := E
    quartet := Q
    quartet_seed := rfl
    mirror_distinct := RhGap.reflectConjZero_ne_self_iff.mpr hoff
    mirror_same_height := E.mirror_same_height
    mirror_complementary_re := E.mirror_complementary_re
    mirror_same_multiplicity := RhGap.reflectConjZero_multiplicity rho
    actual_ordered_zero_gap := E.zeroGap
    contact_pair_recovers_member := E.contact_pair_recovers_member
    mirror_contact_distinct := E.true_contacts_distinct
    no_common_E44_contact := ?_
    e44_radial_defect_nonzero := ?_
    reconstructed_grammar_same_block := E.reconstructedGrammar_eq_primeGrammar
    vonMangoldt_prime_gap_exact := E.vonMangoldt_prime_gap_exact
    canonical_prime_gap_positive := E.canonicalPrimeGapPositive
    canonical_prime_log_width_positive :=
      RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth_pos E.primeGapIndex
    scalar_height_span_same_for_mirror := ?_
    lossless_prime_edge_gap_nonzero :=
      RhGap.ScientificRebuild20260829.transformedZeroGapOnPrimeEdge_ne_zero_of_distinct_trueZeros
        rho (RhGap.reflectConjZero rho) hne E.primeGapIndex
    vonMangoldt_lossless_gap_same_as_canonical :=
      RhGap.ScientificRebuild20260829.transformedZeroGapOnVonMangoldtEdge_eq_canonical
        (rho : ℂ) (RhGap.reflectConjZero rho : ℂ) E.primeGapIndex
    quartet_card_four := Q.members_card_eq_four
    quartet_all_multiplicities_equal := Q.all_four_multiplicities_equal
    quartet_six_voice_separations :=
      RhGap.ScientificRebuild20260829.quartet_all_six_voice_separations Q E.primeGapIndex
  }⟩
  · intro L R m hm
    exact RhGap.trueOffline_no_common_E44_contact_pair rho hoff hm
  · intro m hm hz
    have hcrit : (rho : ℂ).re = 1 / 2 :=
      (RhGap.e44RadialDefectFromBeta_eq_zero_iff hm hbetaNe).mp hz
    exact hoff hcrit
  · rw [RhGap.reflectConjZero_im]

/-- On every cage the scalar height projection vanishes between the upper mirror members while
the full transformed prime-edge relation remains nonzero. -/
theorem cage_zero_scalar_but_nonzero_lossless
    {T : ℝ} {rho : TrueZero} (C : ZeroGapConstraintCage T rho) :
    RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge
          (RhGap.reflectConjZero rho : ℂ).im C.entry.primeGapIndex
        - RhGap.ScientificRebuild20260829.towerHeightSpanOnPrimeEdge
          (rho : ℂ).im C.entry.primeGapIndex = 0
      ∧ RhGap.ScientificRebuild20260829.transformedZeroGapOnPrimeEdge
          (rho : ℂ) (RhGap.reflectConjZero rho : ℂ) C.entry.primeGapIndex ≠ (0, 0) := by
  constructor
  · rw [C.scalar_height_span_same_for_mirror]
    ring
  · exact C.lossless_prime_edge_gap_nonzero

/-- The same cage simultaneously carries an actual zero-side null relation and a strictly
positive immutable prime-side edge, without asserting any numerical equality between them. -/
theorem cage_zero_relation_and_positive_prime_edge
    {T : ℝ} {rho : TrueZero} (C : ZeroGapConstraintCage T rho) :
    RhGap.orderedInternalGapWithNext T C.entry.zeroGapIndex = some 0
      ∧ RhGap.zerosPrimeGap C.entry.primeGapIndex = RhGap.gnat C.entry.primeGapIndex
      ∧ 0 < RhGap.gnat C.entry.primeGapIndex
      ∧ 0 < RhGap.ScientificRebuild20260829.canonicalPrimeEdgeLogWidth C.entry.primeGapIndex := by
  exact ⟨C.actual_ordered_zero_gap, C.vonMangoldt_prime_gap_exact,
    C.canonical_prime_gap_positive, C.canonical_prime_log_width_positive⟩

end RhGap.ScientificRebuild20260901

#print axioms RhGap.ScientificRebuild20260901.zeroGapConstraintCage_of_off
#print axioms RhGap.ScientificRebuild20260901.cage_zero_scalar_but_nonzero_lossless
#print axioms RhGap.ScientificRebuild20260901.cage_zero_relation_and_positive_prime_edge
