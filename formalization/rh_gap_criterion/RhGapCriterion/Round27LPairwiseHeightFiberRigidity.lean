/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.Round26AZZeroGapGrammarRigidity
import RhGapCriterion.Round27ITrueMirrorOrderedFiberBridge
import RhGapCriterion.ScientificRebuild20260829.PreOffTransformedZeroGap

/-!
# Round 27-L — pairwise height-fiber rigidity

Implementation-only transcription of the independent mathematics in
`docs/RH_MAITRE_MATHEMATIQUE_FIBRES_DE_HAUTEUR.md`.

No theorem in this module is used to justify the mathematics.  The module only checks that the
already stated mathematical implications are represented without a new axiom, `sorry`, or a
terminal-strength premise.
-/

open Complex Finset

noncomputable section

namespace RhGap

/-- Two distinct genuine zeros that are both central cannot have the same height. -/
theorem distinct_central_trueZeros_have_distinct_heights
    {rho sigma : {z : ℂ // IsNontrivialZetaZero z}}
    (hne : rho ≠ sigma)
    (hrho : (rho : ℂ).re = 1 / 2)
    (hsigma : (sigma : ℂ).re = 1 / 2) :
    zeroHeight rho ≠ zeroHeight sigma := by
  intro hheight
  have hoff : (rho : ℂ).re ≠ 1 / 2 ∨ (sigma : ℂ).re ≠ 1 / 2 :=
    distinct_same_height_off_critical_line hne (by simpa [zeroHeight] using hheight)
  rcases hoff with hrho_off | hsigma_off
  · exact hrho_off hrho
  · exact hsigma_off hsigma

/-- In the real ordered positive-zero list, two central entries at distinct ordered positions
have a strictly positive height gap.  This is local: only the two displayed members are assumed
central. -/
theorem ordered_central_pair_heightGap_pos
    (H : ℝ) {i j : ℕ}
    (hi : i < (orderedPositiveRepresentatives H).length)
    (hj : j < (orderedPositiveRepresentatives H).length)
    (hij : i < j)
    (hci :
      (((orderedPositiveRepresentatives H).get ⟨i, hi⟩ :
        {z : ℂ // IsNontrivialZetaZero z}) : ℂ).re = 1 / 2)
    (hcj :
      (((orderedPositiveRepresentatives H).get ⟨j, hj⟩ :
        {z : ℂ // IsNontrivialZetaZero z}) : ℂ).re = 1 / 2) :
    0 <
      zeroHeight ((orderedPositiveRepresentatives H).get ⟨j, hj⟩)
        - zeroHeight ((orderedPositiveRepresentatives H).get ⟨i, hi⟩) := by
  have hpair :=
    (List.pairwise_iff_get.1 (orderedPositiveRepresentatives_pairwise_lt_human H))
      ⟨i, hi⟩ ⟨j, hj⟩ hij
  rcases hpair with hheight | ⟨_hsame, hradial⟩
  · exact sub_pos.mpr hheight
  · rw [hci, hcj] at hradial
    exact (lt_irrefl _ hradial).elim

/-- An adjacent zero-height gap equal to zero forces radial dispersion: at least one of the two
actual ordered members is off the critical line. -/
theorem ordered_adjacent_zeroHeightGap_zero_forces_off
    (H : ℝ) (i : ℕ)
    (hi1 : i + 1 < (orderedPositiveRepresentatives H).length)
    (hgap :
      zeroHeight ((orderedPositiveRepresentatives H).get ⟨i + 1, hi1⟩)
        - zeroHeight ((orderedPositiveRepresentatives H).get ⟨i, by omega⟩) = 0) :
    ((((orderedPositiveRepresentatives H).get ⟨i, by omega⟩ :
        {z : ℂ // IsNontrivialZetaZero z}) : ℂ).re ≠ 1 / 2)
      ∨
    ((((orderedPositiveRepresentatives H).get ⟨i + 1, hi1⟩ :
        {z : ℂ // IsNontrivialZetaZero z}) : ℂ).re ≠ 1 / 2) := by
  by_contra hcentral
  push_neg at hcentral
  have hpos := ordered_central_pair_heightGap_pos H (i := i) (j := i + 1)
    (by omega) hi1 (by omega) hcentral.1 hcentral.2
  linarith

/-- Constructive OFF-to-zero-gap route that does not use the terminal equivalence
`constellation_gaps_pos_iff_critical_line`: the genuine mirror is placed in the real ordered
list, the equal-height fiber is contiguous, and one actual adjacent constellation gap is zero. -/
theorem off_trueZero_gives_actual_ordered_zeroGap_constructive
    {H : ℝ} (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hpos : 0 < (rho : ℂ).im)
    (hH : |(rho : ℂ).im| < H)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ j : ℕ, ∃ hjC : j < (constellationGaps H).length,
      (constellationGaps H)[j]'hjC = 0 := by
  obtain ⟨W⟩ := orderedPositiveMirrorPairWitness_exists rho hpos hH
  have hmirror_ne : reflectConjZero rho ≠ rho := reflectConjZero_ne_self_iff.mpr hoff
  have hindex_ne : W.zeroIndex ≠ W.mirrorIndex := by
    intro hindex
    have hfin :
        (⟨W.zeroIndex, W.zeroIndex_lt⟩ : Fin (orderedPositiveRepresentatives H).length)
          = ⟨W.mirrorIndex, W.mirrorIndex_lt⟩ := Fin.ext hindex
    have hget := congrArg (orderedPositiveRepresentatives H).get hfin
    have hz :
        (orderedPositiveRepresentatives H).get ⟨W.zeroIndex, W.zeroIndex_lt⟩ = rho := by
      simpa [List.get_eq_getElem] using W.zeroAt
    have hm :
        (orderedPositiveRepresentatives H).get ⟨W.mirrorIndex, W.mirrorIndex_lt⟩
          = reflectConjZero rho := by
      simpa [List.get_eq_getElem] using W.mirrorAt
    have heq : rho = reflectConjZero rho := hz.symm.trans (hget.trans hm)
    exact hmirror_ne heq.symm
  rcases lt_or_gt_of_ne hindex_ne with hlt | hgt
  · have hall := orderedHeightFiber_internal_zero_gap_forall H
      W.zeroIndex_lt W.mirrorIndex_lt W.same_height
    have hmem : W.zeroIndex ∈ Finset.Ico W.zeroIndex W.mirrorIndex := by
      rw [Finset.mem_Ico]
      exact ⟨le_rfl, hlt⟩
    obtain ⟨hjC, hzero⟩ := hall W.zeroIndex hmem
    exact ⟨W.zeroIndex, hjC, hzero⟩
  · have hall := orderedHeightFiber_internal_zero_gap_forall H
      W.mirrorIndex_lt W.zeroIndex_lt W.same_height.symm
    have hmem : W.mirrorIndex ∈ Finset.Ico W.mirrorIndex W.zeroIndex := by
      rw [Finset.mem_Ico]
      exact ⟨le_rfl, hgt⟩
    obtain ⟨hjC, hzero⟩ := hall W.mirrorIndex hmem
    exact ⟨W.mirrorIndex, hjC, hzero⟩

/-- A faithful OFF mirror has zero raw height gap but a nonzero full two-endpoint transformed
prime-edge gap on every canonical prime edge. -/
theorem off_mirror_zeroHeightGap_but_lossless_primeEdgeGap_nonzero
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) (n : ℕ) :
    zeroHeightGap rho (reflectConjZero rho) = 0
      ∧ ScientificRebuild20260829.transformedZeroGapOnPrimeEdge
          (rho : ℂ) ((reflectConjZero rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) n
          ≠ (0, 0) := by
  constructor
  · unfold zeroHeightGap
    rw [reflectConjZero_zeroHeight]
    ring
  · have hne : rho ≠ reflectConjZero rho := by
      intro heq
      exact (reflectConjZero_ne_self_iff.mpr hoff) heq.symm
    exact ScientificRebuild20260829.transformedZeroGapOnPrimeEdge_ne_zero_of_distinct_trueZeros
      rho (reflectConjZero rho) hne n

end RhGap

#print axioms RhGap.distinct_central_trueZeros_have_distinct_heights
#print axioms RhGap.ordered_central_pair_heightGap_pos
#print axioms RhGap.ordered_adjacent_zeroHeightGap_zero_forces_off
#print axioms RhGap.off_trueZero_gives_actual_ordered_zeroGap_constructive
#print axioms RhGap.off_mirror_zeroHeightGap_but_lossless_primeEdgeGap_nonzero
