/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.Round26B4ConstellationGapPattern
import RhGapCriterion.Round26B4OrderedGapPositionInterface
import RhGapCriterion.TrueZeroQuartet
import RhGapCriterion.ScientificRebuild20260829.TrustedZetaSeamBridge

/-!
# Scientific rebuild 2026-08-29 — direct mirror -> zero ordered gap

This module is the authoritative implementation of the frozen semantic step

  true OFF member
  -> its exact true functional mirror `reflectConjZero rho`
  -> mirror distinct from the member
  -> exactly the same height
  -> two distinct entries in the same ordered height fiber
  -> an actual consecutive ordered zero-height gap equal to zero.

The classical zeta facts used in the first three arrows are now read through the fully discharged
`trustedZetaSeam`, following the trusted-seam architecture adopted from the Zeta23 audit while
retaining this project's typed true-zero and ordered-constellation objects.

The proof is deliberately independent of `constellation_gaps_pos_iff_critical_line`. In particular
it never uses the truncated RH-equivalence as a premise.

It also uses no prime object, no `M^Z=M`, no von-Mangoldt statement and no RH statement. It is purely
a theorem about the genuine zeta constellation and its functional mirror.
-/

open Complex Finset

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- Local copy of the elementary list identity already used in the historical constellation
development. It is purely combinatorial: asking a predicate of every successive difference is
equivalent to asking it along the list chain. -/
private theorem gaps_forall_iff_chain_direct (P : ℝ → Prop) :
    ∀ l : List ℝ,
      ((∀ g ∈ List.zipWith (fun x y => y - x) l l.tail, P g)
        ↔ List.IsChain (fun x y => P (y - x)) l) := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
      cases t with
      | nil => simp
      | cons b u =>
          rw [List.isChain_cons_cons, ← ih]
          simp only [List.tail_cons, List.zipWith_cons_cons, List.mem_cons]
          constructor
          · intro h
            exact ⟨h _ (Or.inl rfl),
              fun g hg => h g (Or.inr (by simpa using hg))⟩
          · rintro ⟨h1, h2⟩ g (rfl | hg)
            · exact h1
            · exact h2 g (by simpa using hg)

/-- The exact functional mirror remains explicitly named through the whole zero-side argument: it
is in the same positive constellation, is distinct under OFF, and has exactly the same height. -/
theorem trueOffMirror_positive_distinct_sameHeight
    (T : ℝ)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    RhGap.reflectConjZero rho ∈ RhGap.positiveRepresentatives T
      ∧ RhGap.reflectConjZero rho ≠ rho
      ∧ (RhGap.reflectConjZero rho : ℂ).im = (rho : ℂ).im := by
  have H := trustedZetaSeam
  have hmem' := hmem
  unfold RhGap.positiveRepresentatives at hmem'
  rw [Finset.mem_filter, RhGap.mem_heightConstellation] at hmem'
  obtain ⟨hheight, hpos⟩ := hmem'

  have hmirrorMem :
      RhGap.reflectConjZero rho ∈ RhGap.positiveRepresentatives T := by
    unfold RhGap.positiveRepresentatives
    rw [Finset.mem_filter, RhGap.mem_heightConstellation]
    refine ⟨?_, ?_⟩
    · rw [H.mirror_same_height rho]
      exact hheight
    · rw [H.mirror_same_height rho]
      exact hpos

  have hmirrorNe : RhGap.reflectConjZero rho ≠ rho := by
    intro h
    apply hoff
    exact (H.mirror_fixed_iff_critical rho).mp h

  exact ⟨hmirrorMem, hmirrorNe, H.mirror_same_height rho⟩

/--
Direct semantic core.

An OFF genuine positive representative has its exact genuine functional mirror in the same positive
constellation, distinct from the member and with exactly the same height. Therefore the ordered
height list cannot be strictly increasing. Since every constellation gap is nonnegative, at least
one actual consecutive height gap is exactly zero.

No RH-equivalent theorem is used.
-/
theorem trueOffMirror_forces_zero_constellation_gap
    (T : ℝ)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ g ∈ RhGap.constellationGaps T, g = 0 := by
  obtain ⟨hmirrorMem, hmirrorNe, hmirrorHeight⟩ :=
    trueOffMirror_positive_distinct_sameHeight T rho hmem hoff

  by_contra hnoZero
  push_neg at hnoZero

  have hpos : ∀ g ∈ RhGap.constellationGaps T, 0 < g := by
    intro g hg
    have hnonneg : 0 ≤ g := RhGap.constellationGaps_nonneg T g hg
    have hne : g ≠ 0 := hnoZero g hg
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)

  have hposZip :
      ∀ g ∈ List.zipWith (fun x y => y - x)
        (RhGap.constellationHeights T) (RhGap.constellationHeights T).tail,
        0 < g := by
    simpa [RhGap.constellationGaps] using hpos

  have hchain : List.IsChain (· < ·) (RhGap.constellationHeights T) :=
    ((gaps_forall_iff_chain_direct (fun g => 0 < g)
      (RhGap.constellationHeights T)).mp hposZip).imp
        (fun {_ _} h => by linarith)

  have hlt : (RhGap.constellationHeights T).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp hchain

  have hnodup :
      ((RhGap.orderedPositiveRepresentatives T).map RhGap.zeroHeight).Nodup :=
    hlt.imp (fun {_ _} h => ne_of_lt h)

  have hinj := List.inj_on_of_nodup_map hnodup

  have hmemOrd :
      ∀ tau : {z : ℂ // RhGap.IsNontrivialZetaZero z},
        tau ∈ RhGap.positiveRepresentatives T ->
        tau ∈ RhGap.orderedPositiveRepresentatives T := by
    intro tau htau
    exact List.mem_toFinset.mp (by
      rw [RhGap.orderedPositiveRepresentatives_toFinset T]
      exact htau)

  exact hmirrorNe
    (hinj
      (hmemOrd (RhGap.reflectConjZero rho) hmirrorMem)
      (hmemOrd rho hmem)
      hmirrorHeight)

/-- Position-level form used by the terminal fibered grammar weld. -/
theorem trueOffMirror_forces_zero_ordered_gap
    (T : ℝ)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    ∃ i : ℕ, RhGap.orderedInternalGapWithNext T i = some 0 := by
  obtain ⟨g, hgmem, hgzero⟩ :=
    trueOffMirror_forces_zero_constellation_gap T rho hmem hoff
  obtain ⟨i, hi, hival⟩ := List.mem_iff_getElem.mp hgmem
  refine ⟨i, ?_⟩
  rw [RhGap.constellationGaps_getElem_eq_orderedInternalGapWithNext T i hi,
    hival, hgzero]

/-- Quartet-readable form: the semantic source of the zero gap is literally the same-height mirror
of the OFF quartet. -/
theorem trueOffQuartet_forces_zero_ordered_gap
    (T : ℝ) (Q : RhGap.TrueZeroQuartet)
    (hmem : Q.seed ∈ RhGap.positiveRepresentatives T) :
    ∃ i : ℕ, RhGap.orderedInternalGapWithNext T i = some 0 :=
  trueOffMirror_forces_zero_ordered_gap T Q.seed hmem Q.offLine

#print axioms RhGap.ScientificRebuild20260829.trueOffMirror_positive_distinct_sameHeight
#print axioms RhGap.ScientificRebuild20260829.trueOffMirror_forces_zero_constellation_gap
#print axioms RhGap.ScientificRebuild20260829.trueOffMirror_forces_zero_ordered_gap
#print axioms RhGap.ScientificRebuild20260829.trueOffQuartet_forces_zero_ordered_gap

end RhGap.ScientificRebuild20260829
