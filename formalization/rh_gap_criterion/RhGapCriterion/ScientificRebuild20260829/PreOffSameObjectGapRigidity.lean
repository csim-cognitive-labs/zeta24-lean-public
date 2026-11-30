/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.Round26BASemanticPassageRaccord
import RhGapCriterion.ZeroPrimeGrammarCapture

/-!
# Pre-OFF same-object gap rigidity

This file adds NO new grammar object.  It only proves projections of the already compiled
`SemanticStructuralRaccord` / `RigidCoupledZeroPrimeGrammar` object.

Terminology is deliberately strict:

* `GZ` gap = a REAL successive ordinate gap stored in `R.zeroPassages`;
* `sourcePrimeGap` / `zerosPrimeGap` = a NATURAL PRIME gap reconstructed from the complete
  zero source through the explicit-formula / von-Mangoldt decoder;
* `gnat` = the canonical NATURAL PRIME gap.

The three are never renamed into one another.

For one passage `i` of ONE raccord `R`, the same object carries:

```text
actual GZ passage      : R.zeroPassages[i]
EncZ source gap        : sourcePrimeGap canonicalZetaZeroSource (R.primeRankOfPassage i)
canonical M prime gap  : R.coupled.full.core.primeGap (R.placeOfPassage i)
```

The proved pre-OFF morphism is passage/event valued, not a fake numerical equality `GZ = gnat`:

```text
f_R(i) := sourcePrimeGap canonicalZetaZeroSource (R.primeRankOfPassage i)
f_R(i) = EncZ_i = M_i = gnat(...) > 0.
```

The SAME coupled object also carries the reverse rigidity already proved by the repository:
prime history determines the canonical zero source exactly.  Therefore every deterministic GZ
object built from that source -- in particular the complete zero grammar and its REAL height-gap
field -- is fixed by the same prime history.  This is determination, not numerical identification
of GZ gaps with prime gaps.

What is NOT asserted here is the terminal zero-reflection law

```text
R.zeroPassages[i] = 0 -> f_R(i) = 0.
```

That implication is exactly the remaining local GZ -> EncZ relation.  It is exposed only as a
reduction theorem at the end and is used as a premise nowhere.
-/

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-- The actual GZ value of passage `i`, read from the SAME `SemanticStructuralRaccord`. -/
def actualGZGapOfPassage
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) : ℝ :=
  R.zeroPassages[i.1]'(by
    rw [R.r4_passage_count]
    exact i.isLt)

/-- `actualGZGapOfPassage` is literally the canonical successive zero-height passage. -/
theorem actualGZGapOfPassage_eq_zeroPassageGaps
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    actualGZGapOfPassage R i =
      (RhGap.zeroPassageGaps T z K)[i.1]'(by
        rw [RhGap.zeroPassageGaps_length T z K R.zero_window_full]
        exact i.isLt) := by
  unfold actualGZGapOfPassage
  simp only [R.r4_successive_passages_exact]

/-! ## Reverse pre-OFF rigidity: M determines the exact GZ source -/

/-- On the SAME coupled object, any zeta continuation determined by the canonical prime history
has exactly the canonical nontrivial-zero source, members and multiplicities. -/
theorem sameObject_primeHistory_determines_zeroSource
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K)
    (F : ℂ → ℂ) (hF : RhGap.IsPrimeDeterminedZetaContinuation F) :
    RhGap.primeDeterminedZeroSource F = RhGap.canonicalZetaZeroSource :=
  R.coupled.primes_determine_zero_source F hF

/-- Hence the complete REAL zero grammar window is fixed by the same prime history.  This is an
identity of `ZeroConstellationGrammarBlock`, so it simultaneously fixes members, heights,
multiplicities, symmetries, real GZ gaps, transitions, patterns, families and orders. -/
theorem sameObject_primeHistory_determines_GZ_block
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K)
    (F : ℂ → ℂ) (hF : RhGap.IsPrimeDeterminedZetaContinuation F) :
    RhGap.zeroConstellationGrammarBlockOf (RhGap.primeDeterminedZeroSource F) T z (K + 1)
      = RhGap.zeroConstellationGrammarBlockOf RhGap.canonicalZetaZeroSource T z (K + 1) := by
  exact congrArg
    (fun S : RhGap.ZeroSource => RhGap.zeroConstellationGrammarBlockOf S T z (K + 1))
    (sameObject_primeHistory_determines_zeroSource R F hF)

/-- In particular, the REAL GZ height-gap list itself is prime-history determined.  The codomain
here is `List ℝ`; no `gnat`, `zerosPrimeGap` or prime-gap object occurs in the conclusion. -/
theorem sameObject_primeHistory_determines_GZ_gaps
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K)
    (F : ℂ → ℂ) (hF : RhGap.IsPrimeDeterminedZetaContinuation F) :
    (RhGap.zeroConstellationGrammarBlockOf (RhGap.primeDeterminedZeroSource F) T z (K + 1)).gaps
      = (RhGap.zeroConstellationGrammarBlockOf RhGap.canonicalZetaZeroSource T z (K + 1)).gaps := by
  exact congrArg (fun B : RhGap.ZeroConstellationGrammarBlock => B.gaps)
    (sameObject_primeHistory_determines_GZ_block R F hF)

/-- The zero-source-to-prime morphism evaluated at passage `i` of the SAME raccord.
Its domain is the identified passage/event, not the scalar ordinate gap. -/
def encodedPrimeGapOfPassage
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) : ℕ :=
  RhGap.sourcePrimeGap RhGap.canonicalZetaZeroSource (R.primeRankOfPassage i)

/-- The `EncZ` gap in the same passage/place is exactly the prime gap stored by the coupled
object.  No zero rank is equated with a prime rank: `placeOfPassage` is used explicitly. -/
theorem sameObject_EncZGap_eq_primeGap
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    (RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource n K).gaps (R.placeOfPassage i)
      = R.coupled.full.core.primeGap (R.placeOfPassage i) := by
  calc
    (RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource n K).gaps (R.placeOfPassage i)
        = R.coupled.full.core.prime.block.gaps (R.placeOfPassage i) := by
          rw [R.coupled.full.core.source_encodes_prime]
    _ = R.coupled.full.core.primeGap (R.placeOfPassage i) :=
      (congrFun R.coupled.full.core.primeGap_exact (R.placeOfPassage i)).symm

/-- The explicit zero-source decoder evaluated at this passage is the same `EncZ` cell. -/
theorem encodedPrimeGapOfPassage_eq_EncZGap
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    encodedPrimeGapOfPassage R i =
      (RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource n K).gaps (R.placeOfPassage i) := by
  unfold encodedPrimeGapOfPassage RhGap.SemanticStructuralRaccord.primeRankOfPassage
    RhGap.rankedPrimePlace
  rfl

/-- Hence the passage-valued zero-source morphism equals the prime gap of the SAME coupled
object. -/
theorem encodedPrimeGapOfPassage_eq_sameObjectPrimeGap
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    encodedPrimeGapOfPassage R i =
      R.coupled.full.core.primeGap (R.placeOfPassage i) := by
  rw [encodedPrimeGapOfPassage_eq_EncZGap]
  exact sameObject_EncZGap_eq_primeGap R i

/-- The same prime gap is the canonical `gnat` value at the prime place selected by this SAME
raccord.  This is `EncZ = M` specialized to one passage/place. -/
theorem encodedPrimeGapOfPassage_eq_gnat
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    encodedPrimeGapOfPassage R i = RhGap.gnat (R.primeRankOfPassage i) := by
  unfold encodedPrimeGapOfPassage
  rw [RhGap.sourcePrimeGap_canonical]
  exact RhGap.zeros_prime_gaps_eq_prime_gaps _

/-- **Pre-OFF positivity.**  The image of every identified passage under the complete zero-source
morphism is a strictly positive canonical prime gap. -/
theorem encodedPrimeGapOfPassage_pos
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    0 < encodedPrimeGapOfPassage R i := by
  rw [encodedPrimeGapOfPassage_eq_sameObjectPrimeGap]
  exact R.prime_place_progresses i

/-- Compact certificate: on ONE existing object and ONE passage, the source decoder, `EncZ`, `M`
and the positive prime gap are the same value. -/
theorem preOff_sameObject_primeGap_rigidity
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K) :
    encodedPrimeGapOfPassage R i =
        (RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource n K).gaps (R.placeOfPassage i)
      ∧ encodedPrimeGapOfPassage R i =
        R.coupled.full.core.primeGap (R.placeOfPassage i)
      ∧ encodedPrimeGapOfPassage R i = RhGap.gnat (R.primeRankOfPassage i)
      ∧ 0 < encodedPrimeGapOfPassage R i := by
  exact ⟨encodedPrimeGapOfPassage_eq_EncZGap R i,
    encodedPrimeGapOfPassage_eq_sameObjectPrimeGap R i,
    encodedPrimeGapOfPassage_eq_gnat R i,
    encodedPrimeGapOfPassage_pos R i⟩

/-- Combined bidirectional pre-OFF rigidity carried by ONE existing raccord.  The canonical prime
history determines the exact zero source/GZ block, while that canonical zero source decodes back
to the exact positive prime cell of the same passage.  No cross-domain scalar equality is used. -/
theorem preOff_sameObject_bidirectional_rigidity
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K)
    (F : ℂ → ℂ) (hF : RhGap.IsPrimeDeterminedZetaContinuation F) (i : Fin K) :
    RhGap.primeDeterminedZeroSource F = RhGap.canonicalZetaZeroSource
      ∧ (RhGap.zeroConstellationGrammarBlockOf (RhGap.primeDeterminedZeroSource F) T z (K + 1)).gaps
        = (RhGap.zeroConstellationGrammarBlockOf RhGap.canonicalZetaZeroSource T z (K + 1)).gaps
      ∧ encodedPrimeGapOfPassage R i = RhGap.gnat (R.primeRankOfPassage i)
      ∧ 0 < encodedPrimeGapOfPassage R i := by
  exact ⟨sameObject_primeHistory_determines_zeroSource R F hF,
    sameObject_primeHistory_determines_GZ_gaps R F hF,
    encodedPrimeGapOfPassage_eq_gnat R i,
    encodedPrimeGapOfPassage_pos R i⟩

/-- Reduction only, NOT a premise of the active proof.  If the missing local morphism is proved
to reflect nullity from the actual GZ passage into its already-identified EncZ/M image, then the
actual GZ passage is automatically nonzero because the same object's prime gap is positive. -/
theorem actualGZGap_ne_zero_of_local_nullity_reflection
    {T : ℝ} {z n K : ℕ} (R : RhGap.SemanticStructuralRaccord T z n K) (i : Fin K)
    (hreflect : actualGZGapOfPassage R i = 0 -> encodedPrimeGapOfPassage R i = 0) :
    actualGZGapOfPassage R i ≠ 0 := by
  intro hzero
  have himageZero := hreflect hzero
  have himagePos := encodedPrimeGapOfPassage_pos R i
  omega

end RhGap.ScientificRebuild20260829

#print axioms RhGap.ScientificRebuild20260829.actualGZGapOfPassage_eq_zeroPassageGaps
#print axioms RhGap.ScientificRebuild20260829.sameObject_primeHistory_determines_zeroSource
#print axioms RhGap.ScientificRebuild20260829.sameObject_primeHistory_determines_GZ_block
#print axioms RhGap.ScientificRebuild20260829.sameObject_primeHistory_determines_GZ_gaps
#print axioms RhGap.ScientificRebuild20260829.sameObject_EncZGap_eq_primeGap
#print axioms RhGap.ScientificRebuild20260829.encodedPrimeGapOfPassage_eq_EncZGap
#print axioms RhGap.ScientificRebuild20260829.encodedPrimeGapOfPassage_eq_sameObjectPrimeGap
#print axioms RhGap.ScientificRebuild20260829.encodedPrimeGapOfPassage_eq_gnat
#print axioms RhGap.ScientificRebuild20260829.encodedPrimeGapOfPassage_pos
#print axioms RhGap.ScientificRebuild20260829.preOff_sameObject_primeGap_rigidity
#print axioms RhGap.ScientificRebuild20260829.preOff_sameObject_bidirectional_rigidity
#print axioms RhGap.ScientificRebuild20260829.actualGZGap_ne_zero_of_local_nullity_reflection
