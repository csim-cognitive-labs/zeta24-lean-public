/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260829.PreOffSameObjectGapRigidity

/-!
# Grammatical gap kind — pre-OFF naturality target

This module encodes the semantic distinction that was previously missing from the active Lean
representation.

There are THREE different things and they stay different:

* `actualGZGapOfPassage R i : ℝ` is the real successive ordinate gap in the genuine zero grammar;
* `encodedPrimeGapOfPassage R i : ℕ` is the prime gap reconstructed from the complete zero source
  at the arithmetic place attached to the same `SemanticStructuralRaccord` passage;
* `GrammaticalGapKind` is a DIMENSIONLESS grammatical property of a relation: `nullRel` or
  `forwardRel`.

No theorem in this file identifies the two metric values.  In particular, this file NEVER proves
or assumes

```text
actualGZGapOfPassage R i = encodedPrimeGapOfPassage R i
DeltaGamma = gnat
```

The prime-side kind is already forced to `forwardRel` because the canonical prime gap is strictly
positive.  The exact missing semantic/mathematical theorem is therefore a NATURALITY statement:
the same genuine passage, when read through the canonical same-event correspondence, has the same
`GrammaticalGapKind` on both realizations.

CRITICAL ANTI-CIRCULARITY NOTE:

`GapKindNaturalityAt R i` is NOT proved here.  Because the prime side is already forward, this
module proves transparently that, for a fixed passage, gap-kind naturality is equivalent to the
actual GZ gap being nonzero.  Therefore any future proof of naturality must be DERIVED from the
member-sensitive same-passage composition (true members -> true contacts -> grammatical position
-> canonical event -> EncZ=M), never inserted as a field, axiom, socket, fidelity hypothesis or
alias of an RH-strength proposition.
-/

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- Dimensionless grammatical class of a gap relation.  This is not a metric value. -/
inductive GrammaticalGapKind where
  | nullRel
  | forwardRel
  deriving DecidableEq, Repr

/-- Grammatical class of a REAL zero-history gap. -/
def realGapKind (g : ℝ) : GrammaticalGapKind :=
  if g = 0 then .nullRel else .forwardRel

/-- Grammatical class of a NATURAL prime-history gap. -/
def natGapKind (g : ℕ) : GrammaticalGapKind :=
  if g = 0 then .nullRel else .forwardRel

@[simp] theorem realGapKind_eq_nullRel_iff (g : ℝ) :
    realGapKind g = .nullRel ↔ g = 0 := by
  unfold realGapKind
  by_cases h : g = 0 <;> simp [h]

@[simp] theorem realGapKind_eq_forwardRel_iff (g : ℝ) :
    realGapKind g = .forwardRel ↔ g ≠ 0 := by
  unfold realGapKind
  by_cases h : g = 0 <;> simp [h]

@[simp] theorem natGapKind_eq_nullRel_iff (g : ℕ) :
    natGapKind g = .nullRel ↔ g = 0 := by
  unfold natGapKind
  by_cases h : g = 0 <;> simp [h]

@[simp] theorem natGapKind_eq_forwardRel_iff (g : ℕ) :
    natGapKind g = .forwardRel ↔ g ≠ 0 := by
  unfold natGapKind
  by_cases h : g = 0 <;> simp [h]

/-- GZ grammatical kind read from passage `i` of the SAME existing raccord. -/
def zeroGapKindOfPassage
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    GrammaticalGapKind :=
  realGapKind (actualGZGapOfPassage R i)

/-- Prime grammatical kind read from the zero-source decoded prime cell of the SAME passage. -/
def primeGapKindOfPassage
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    GrammaticalGapKind :=
  natGapKind (encodedPrimeGapOfPassage R i)

/-- The canonical prime realization of every identified passage is unconditionally FORWARD. -/
theorem primeGapKindOfPassage_eq_forwardRel
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    primeGapKindOfPassage R i = .forwardRel := by
  apply (natGapKind_eq_forwardRel_iff (encodedPrimeGapOfPassage R i)).2
  exact Nat.ne_of_gt (encodedPrimeGapOfPassage_pos R i)

/-- Pointwise naturality target: the SAME grammatical passage has the same dimensionless relation
kind on its GZ realization and on its prime realization.

This is a TARGET TO DERIVE, not a field and not an assumption of any active terminal theorem. -/
def GapKindNaturalityAt
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) : Prop :=
  zeroGapKindOfPassage R i = primeGapKindOfPassage R i

/-- Family version of the same target, still on ONE existing raccord. -/
def GapKindNaturality
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) : Prop :=
  ∀ i : Fin K, GapKindNaturalityAt R i

/-- Because the prime realization is already forward, pointwise naturality is exactly the claim
that the zero realization is forward.  This theorem is an anti-circularity audit. -/
theorem gapKindNaturalityAt_iff_zeroGapKind_forward
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    GapKindNaturalityAt R i ↔ zeroGapKindOfPassage R i = .forwardRel := by
  unfold GapKindNaturalityAt
  rw [primeGapKindOfPassage_eq_forwardRel R i]

/-- Exact force audit at one passage: naturality is equivalent to NON-NULLITY of the genuine GZ
metric gap.  Therefore a proof of naturality cannot be manufactured from `EncZ=M` alone. -/
theorem gapKindNaturalityAt_iff_actualGZGap_ne_zero
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    GapKindNaturalityAt R i ↔ actualGZGapOfPassage R i ≠ 0 := by
  rw [gapKindNaturalityAt_iff_zeroGapKind_forward]
  exact realGapKind_eq_forwardRel_iff (actualGZGapOfPassage R i)

/-- Once true same-passage naturality is DERIVED, the real GZ passage cannot be null. -/
theorem actualGZGap_ne_zero_of_gapKindNaturalityAt
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K)
    (hNat : GapKindNaturalityAt R i) :
    actualGZGapOfPassage R i ≠ 0 :=
  (gapKindNaturalityAt_iff_actualGZGap_ne_zero R i).1 hNat

/-- Conversely, non-nullity of this genuine GZ passage is already sufficient to establish the
pointwise kind equality because the prime side is unconditionally forward.  This is another
explicit anti-circularity certificate. -/
theorem gapKindNaturalityAt_of_actualGZGap_ne_zero
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K)
    (h : actualGZGapOfPassage R i ≠ 0) :
    GapKindNaturalityAt R i :=
  (gapKindNaturalityAt_iff_actualGZGap_ne_zero R i).2 h

/-- Family naturality would force every actual GZ passage carried by this SAME raccord to be
non-null.  No OFF hypothesis appears here. -/
theorem all_actualGZGaps_ne_zero_of_gapKindNaturality
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K)
    (hNat : GapKindNaturality R) :
    ∀ i : Fin K, actualGZGapOfPassage R i ≠ 0 := by
  intro i
  exact actualGZGap_ne_zero_of_gapKindNaturalityAt R i (hNat i)

/-!
## Required next theorem — deliberately NOT declared as an axiom/field

The next implementation step must construct a genuinely member-sensitive SAME-PASSAGE witness
from already proved objects and derive `GapKindNaturalityAt` from that construction.

The proof route must have the semantic shape

```text
actual adjacent genuine zero members
-> their true contacts recover the same endpoint identities
-> endpoint identity preserves GZ position / neighborhood / relation
-> K+1 -> K -> K gives the unique passage/place correspondence
-> canonical contact/event axis fixes the prime environment of that SAME passage
-> zero-source reconstruction gives EncZ=M on that environment
-> the ABSTRACT grammatical relation is the same relation
-> GapKindNaturalityAt
```

Forbidden proof routes include:

* assuming `actualGZGapOfPassage R i != 0`;
* assuming `GapKindNaturalityAt` or `GapKindNaturality` as a structure field;
* using `FiberedGapNullityFidelity`, `FiberedMZEqM`,
  `SamePassageGrammaticalRelationIsPreserved`, `capture_defect_preservation_iff_critical_line`,
  RH, or any theorem whose proof already consumes one of them;
* proving naturality for an arbitrary `SemanticStructuralRaccord` merely from its passage/place
  bijection: `canonicalSemanticStructuralRaccord` intentionally permits arbitrary zero-window / 
  prime-block pairing and therefore does NOT itself identify the semantic event;
* equating `actualGZGapOfPassage` with `encodedPrimeGapOfPassage` or with `gnat`.
-/

end RhGap.ScientificRebuild20260829

#print axioms RhGap.ScientificRebuild20260829.realGapKind_eq_nullRel_iff
#print axioms RhGap.ScientificRebuild20260829.realGapKind_eq_forwardRel_iff
#print axioms RhGap.ScientificRebuild20260829.natGapKind_eq_nullRel_iff
#print axioms RhGap.ScientificRebuild20260829.natGapKind_eq_forwardRel_iff
#print axioms RhGap.ScientificRebuild20260829.primeGapKindOfPassage_eq_forwardRel
#print axioms RhGap.ScientificRebuild20260829.gapKindNaturalityAt_iff_zeroGapKind_forward
#print axioms RhGap.ScientificRebuild20260829.gapKindNaturalityAt_iff_actualGZGap_ne_zero
#print axioms RhGap.ScientificRebuild20260829.actualGZGap_ne_zero_of_gapKindNaturalityAt
#print axioms RhGap.ScientificRebuild20260829.gapKindNaturalityAt_of_actualGZGap_ne_zero
#print axioms RhGap.ScientificRebuild20260829.all_actualGZGaps_ne_zero_of_gapKindNaturality
