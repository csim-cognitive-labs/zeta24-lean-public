/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26AYReflectedPairMirrorInvariance
import RhGapCriterion.Round26B4ConstellationReflectionInvolution

/-!
# Tour 10AZ — the grammar rebuilt WITH its rigidity, at the bottom: the gap between two members

## Correction of a misplaced construction

Tours 10AX and 10AY proved row-blindness of three carriers.  Those carriers condition on

```text
gnat (n + k) % 6 = gnat n % 6                                  -- PRIME gaps
patternShapeOf p gnat (n + k) w = patternShapeOf p gnat n w    -- PRIME pattern shapes
```

Every selector there is a **prime-side** object; the zero enters only as a free value attached
to it.  Such a construction cannot see an off-critical zero — but that is a defect of the
encoding, not a fact about the grammar.  The conclusion "the intruder respects the grammar"
was drawn at the scope of those carriers and does not survive outside it.  It is withdrawn.

## The grammar rebuilt at its true bottom

The grammar begins with the **gap between two members of the constellation**.  On the zero
side that gap is a difference of heights.  Its rigidity is that two *distinct* members never
have gap `0`.

An off-critical zero `ρ` and its reflection `1 - conj ρ` are two **distinct** zeros of the
**same height**.  They therefore realise a gap of `0` and violate the rigidity at the very
first level, before any pattern, family or transition is even formed.

This module states that rigidity and proves it is an **exact detector**: the violation occurs
if and only if an off-critical member exists.

Nothing here assumes RH or `Re ρ = 1/2`.
-/

noncomputable section

namespace RhGap

/-! ## AZ-A — the bottom of the grammar -/

/-- The gap between two members of the zero constellation.  This is the primitive object of the
grammar: everything else (patterns, families, transitions) is built from it. -/
def zeroHeightGap (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℝ :=
  zeroHeight σ - zeroHeight ρ

/-- **Grammar rigidity, stated at the bottom.**  Two *distinct* members of the constellation
never realise a gap of `0`.

This is the axiom the previous carriers silently omitted: they conditioned on prime gaps and
never required anything of the zero-side gap. -/
def ZeroGapRigidity (T : ℝ) : Prop :=
  ∀ ρ ∈ heightConstellation T, ∀ σ ∈ heightConstellation T,
    ρ ≠ σ → zeroHeightGap ρ σ ≠ 0

/-! ## AZ-B — the intruder violates the rigidity at the first level -/

/-- **`INTRUDER_REALISES_A_ZERO_GAP`.**  An off-critical member and its reflection are two
distinct members of the same constellation with gap exactly `0`.

This is the explicit intruder signature: a forbidden gap between two members. -/
theorem offline_member_realises_zero_gap
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ heightConstellation T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    reflectConjZero ρ ∈ heightConstellation T ∧
      reflectConjZero ρ ≠ ρ ∧
      zeroHeightGap ρ (reflectConjZero ρ) = 0 := by
  refine ⟨reflectConjZero_mem_heightConstellation.mpr hρ,
    reflectConjZero_ne_self_iff.mpr hoff, ?_⟩
  unfold zeroHeightGap
  rw [reflectConjZero_zeroHeight]
  ring

/-- The intruder therefore breaks the rigidity outright. -/
theorem offline_member_violates_zeroGapRigidity
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ heightConstellation T) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ¬ ZeroGapRigidity T := by
  intro hrig
  obtain ⟨hmem, hne, hgap⟩ := offline_member_realises_zero_gap hρ hoff
  exact hrig ρ hρ (reflectConjZero ρ) hmem (fun h => hne h.symm) hgap

/-! ## AZ-C — the rigidity is an EXACT detector -/

/-- On the critical line the rigidity holds: distinct members have distinct heights. -/
theorem zeroGapRigidity_of_critical_line
    {T : ℝ} (hline : ∀ ρ ∈ heightConstellation T, (ρ : ℂ).re = 1 / 2) :
    ZeroGapRigidity T := by
  intro ρ hρ σ hσ hne hgap
  apply hne
  have hheight : zeroHeight ρ = zeroHeight σ := by
    unfold zeroHeightGap at hgap
    linarith
  exact zeroHeight_injOn_of_critical_line (heightConstellation T) hline hρ hσ hheight

/-- **`ZERO_GAP_GRAMMAR_DETECTS_THE_INTRUDER`.**  The bottom-level rigidity is violated if and
only if the constellation contains an off-critical member.

Detection is therefore exact: no intruder can pass this grammar unseen, and no on-line
configuration is ever falsely flagged. -/
theorem not_zeroGapRigidity_iff_offline_member (T : ℝ) :
    ¬ ZeroGapRigidity T ↔ ∃ ρ ∈ heightConstellation T, (ρ : ℂ).re ≠ 1 / 2 := by
  constructor
  · intro hviol
    by_contra hall
    push Not at hall
    exact hviol (zeroGapRigidity_of_critical_line hall)
  · rintro ⟨ρ, hρ, hoff⟩
    exact offline_member_violates_zeroGapRigidity hρ hoff

/-- Positive form: the rigidity holds exactly on constellations lying on the critical line. -/
theorem zeroGapRigidity_iff_critical_line (T : ℝ) :
    ZeroGapRigidity T ↔ ∀ ρ ∈ heightConstellation T, (ρ : ℂ).re = 1 / 2 := by
  constructor
  · intro hrig ρ hρ
    by_contra hoff
    exact offline_member_violates_zeroGapRigidity hρ hoff hrig
  · exact fun hline => zeroGapRigidity_of_critical_line hline

/-! ## AZ-D — global form -/

/-- **`GLOBAL_ZERO_GAP_RIGIDITY_IS_THE_CRITICAL_LINE`.**  The bottom-level grammar rigidity,
imposed at every height bound, is exactly the statement that every nontrivial zero lies on the
critical line. -/
theorem all_zeroGapRigidity_iff_global_critical_line :
    (∀ T : ℝ, ZeroGapRigidity T) ↔ ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 := by
  constructor
  · intro hrig ρ hρ
    exact (zeroGapRigidity_iff_critical_line (|ρ.im| + 1)).mp (hrig (|ρ.im| + 1))
      ⟨ρ, hρ⟩ (exists_mem_heightConstellation ⟨ρ, hρ⟩)
  · intro hline T
    exact (zeroGapRigidity_iff_critical_line T).mpr
      fun σ _ => hline (σ : ℂ) σ.property

/-- **AZ SUMMARY, COMPILED.**  At every height bound: the intruder realises a forbidden gap,
the rigidity detects it exactly, and the global rigidity is the critical line itself. -/
theorem zero_gap_grammar_state (T : ℝ) :
    (∀ ρ ∈ heightConstellation T, (ρ : ℂ).re ≠ 1 / 2 →
      zeroHeightGap ρ (reflectConjZero ρ) = 0 ∧ reflectConjZero ρ ∈ heightConstellation T) ∧
    (¬ ZeroGapRigidity T ↔ ∃ ρ ∈ heightConstellation T, (ρ : ℂ).re ≠ 1 / 2) :=
  ⟨fun _ρ hρ hoff =>
      let h := offline_member_realises_zero_gap hρ hoff
      ⟨h.2.2, h.1⟩,
    not_zeroGapRigidity_iff_offline_member T⟩

end RhGap

/-!
## Axiom audit targets
-/

#print axioms RhGap.offline_member_realises_zero_gap
#print axioms RhGap.offline_member_violates_zeroGapRigidity
#print axioms RhGap.zeroGapRigidity_of_critical_line
#print axioms RhGap.not_zeroGapRigidity_iff_offline_member
#print axioms RhGap.zeroGapRigidity_iff_critical_line
#print axioms RhGap.all_zeroGapRigidity_iff_global_critical_line
#print axioms RhGap.zero_gap_grammar_state
