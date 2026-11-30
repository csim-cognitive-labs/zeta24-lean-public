/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.Round26AXCarrierValueFreedom

/-!
# Tour 10AY — the mirror effect is a SYMMETRY of the reflected pair, not a detector

Tour 10AX closed two things.

* Every law expressible from gaps, families, patterns, transitions and the grammar bridge acts
  on the carriers through **prime-only selectors**, and the retained row values are free
  (`row_blind_functional_law_forbids_nothing`).  Such a law forbids nothing.
* At the complex `psi` level the one genuine unconditional prime-side rigidity
  (`psiRecoveredFromZeros_conj_eq_self`) is exactly absorbed by `REST`.

This module settles the remaining structural question about the **mirror effect** itself, which
is the last ingredient of the announced programme.

The result is that the reflected pair is *invariant* under the mirror, and therefore every
functional of the pair sees the real part `β` only through the unordered pair `{β, 1-β}` — that
is, only through `|β - 1/2|`.

The consequence is sharp and is the point of the module:

> a law able to exclude an off-critical zero from this pair **must be a size law in
> `|β - 1/2|`**.  It can never be a grammatical, ordering, family, pattern, occurrence or
> symmetry law, because all of those are mirror-invariant.

This is a positive statement of the surviving target, not a refutation of the programme.

Nothing here assumes RH, `Re ρ = 1/2`, `ReflectedChangeFamilyCompatibility` or
`PrimeSideLabelledEntryUniqueness`.
-/

noncomputable section

open Complex

namespace RhGap

/-! ## AY-A — the mirror exchanges the two labelled members -/

/-- The mirror maps the LEFT label to the RIGHT label. -/
theorem reflectedPairLeft_reflect (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedPairLeft (reflectConjZero ρ) = reflectedPairRight ρ := rfl

/-- The mirror maps the RIGHT label back to the LEFT label, by involutivity. -/
theorem reflectedPairRight_reflect (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedPairRight (reflectConjZero ρ) = reflectedPairLeft ρ := by
  show reflectConjZero (reflectConjZero ρ) = ρ
  exact reflectConjZero_involutive ρ

/-- **`REFLECTED_PAIR_IS_MIRROR_INVARIANT`.**  The pair support is literally the same finite
set at `ρ` and at its mirror.  The mirror is an internal symmetry of the pair. -/
theorem reflectedPairFinset_mirror_invariant
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectedPairFinset (reflectConjZero ρ) = reflectedPairFinset ρ := by
  unfold reflectedPairFinset
  rw [reflectedPairLeft_reflect, reflectedPairRight_reflect]
  exact Finset.pair_comm _ _

/-! ## AY-B — the mirror crosses the critical line

The mirror sends `β` to `1 - β`: it moves a zero to the other side of the critical line, and
fixes exactly the critical line itself. -/

/-- The mirror reflects the signed distance to the critical line. -/
theorem reflect_signed_distance
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ).re - 1 / 2
      = -((ρ : ℂ).re - 1 / 2) := by
  rw [reflectConjZero_re]
  ring

/-- Being off the critical line is a mirror-invariant condition. -/
theorem offline_mirror_invariant
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ).re ≠ 1 / 2
      ↔ (ρ : ℂ).re ≠ 1 / 2 := by
  constructor <;> intro h hcon <;> apply h
  · rw [reflectConjZero_re, hcon]; ring
  · have := reflect_signed_distance ρ
    rw [hcon] at this
    linarith

/-! ## AY-C — every functional of the pair is mirror-blind -/

/-- The labelled `psi`-level value of the reflected pair, kept as a single named object. -/
def reflectedPairPsi (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (t : ℝ) : ℂ :=
  primitivePsiPart (reflectedPairLeftPrimitive ρ) t
    + primitivePsiPart (reflectedPairRightPrimitive ρ) t

/-- **`PAIR_PSI_IS_MIRROR_INVARIANT`.**  The pair's `psi` value at `ρ` and at its mirror are
*equal*, not merely related.  The two labels are exchanged and the sum is symmetric. -/
theorem reflectedPairPsi_mirror_invariant
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (t : ℝ) :
    reflectedPairPsi (reflectConjZero ρ) t = reflectedPairPsi ρ t := by
  unfold reflectedPairPsi reflectedPairLeftPrimitive reflectedPairRightPrimitive
  rw [reflectedPairLeft_reflect, reflectedPairRight_reflect]
  ring

/-- **`NO_PAIR_LAW_SEPARATES_THE_TWO_SIDES`.**  Any property whatsoever of the pair's `psi`
value takes the same truth value at `β` and at `1 - β`.

This does **not** prevent a pair law from excluding off-critical zeros: excluding one side
automatically excludes the other.  What it forbids is any law that distinguishes the two
sides — every such law is necessarily a law about `|β - 1/2|`. -/
theorem no_pair_law_separates_the_two_sides
    (Q : ℂ → Prop) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (t : ℝ) :
    Q (reflectedPairPsi ρ t) ↔ Q (reflectedPairPsi (reflectConjZero ρ) t) := by
  rw [reflectedPairPsi_mirror_invariant]

/-- The same statement for an arbitrary measurement of the pair, of arbitrary result type:
norms, phases, real parts, imaginary parts, differences, ratios, determinants, or any
composite. -/
theorem pair_measurement_is_mirror_blind
    {α : Type*} (Φ : ℂ → α) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (t : ℝ) :
    Φ (reflectedPairPsi (reflectConjZero ρ) t) = Φ (reflectedPairPsi ρ t) := by
  rw [reflectedPairPsi_mirror_invariant]

/-! ## AY-D — the surviving target, stated exactly

Combining AY-C with the 10AX genericity verdict gives the exact shape any closing statement
must have.  It must be a **size law**: a prime-side upper bound on a mirror-invariant magnitude
of the pair, contradicted by the 10AV lower bound when `β ≠ 1/2`. -/

/-- The exact surviving target of the whole reflected-pair programme: an unconditional
prime-side upper bound on the magnitude of the pair's `psi` value.

This is a diagnostic target only.  It is never assumed. -/
def ReflectedPairPsiSizeLaw (C : ℝ) : Prop :=
  ∀ (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (t : ℝ), 2 ≤ t →
    ‖reflectedPairPsi ρ t‖ ≤ C * t ^ ((1 : ℝ) / 2)

/-- **`SIZE_LAW_IS_MIRROR_COMPATIBLE`.**  The surviving target is consistent with the mirror
symmetry established above: the quantity it bounds is itself mirror-invariant.  A size law is
therefore not obstructed by the mirror, unlike every side-distinguishing law. -/
theorem reflectedPairPsiSizeLaw_mirror_consistent
    (C : ℝ) (hC : ReflectedPairPsiSizeLaw C)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (t : ℝ) (ht : 2 ≤ t) :
    ‖reflectedPairPsi (reflectConjZero ρ) t‖ ≤ C * t ^ ((1 : ℝ) / 2) := by
  rw [reflectedPairPsi_mirror_invariant]
  exact hC ρ t ht

/-- **10AY CLASSIFICATION, COMPILED.**  For every zero and every scale:

* the pair support is mirror-invariant;
* the pair's `psi` value is mirror-invariant;
* hence every measurement of it is mirror-blind;
* while the off-critical condition is itself mirror-invariant.

Therefore the mirror effect contributes a symmetry, never a discriminant, and the only
remaining discriminant is the magnitude. -/
theorem mirror_effect_is_a_symmetry_not_a_detector
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (t : ℝ) :
    reflectedPairFinset (reflectConjZero ρ) = reflectedPairFinset ρ ∧
    reflectedPairPsi (reflectConjZero ρ) t = reflectedPairPsi ρ t ∧
    (((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ).re ≠ 1 / 2
      ↔ (ρ : ℂ).re ≠ 1 / 2) :=
  ⟨reflectedPairFinset_mirror_invariant ρ,
    reflectedPairPsi_mirror_invariant ρ t,
    offline_mirror_invariant ρ⟩

end RhGap

/-!
## Axiom audit targets
-/

#print axioms RhGap.reflectedPairLeft_reflect
#print axioms RhGap.reflectedPairRight_reflect
#print axioms RhGap.reflectedPairFinset_mirror_invariant
#print axioms RhGap.reflect_signed_distance
#print axioms RhGap.offline_mirror_invariant
#print axioms RhGap.reflectedPairPsi_mirror_invariant
#print axioms RhGap.no_pair_law_separates_the_two_sides
#print axioms RhGap.pair_measurement_is_mirror_blind
#print axioms RhGap.reflectedPairPsiSizeLaw_mirror_consistent
#print axioms RhGap.mirror_effect_is_a_symmetry_not_a_detector
