/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/

import RhGapCriterion.ScientificRebuild20260829.SameEventSingletonPassage
import RhGapCriterion.ScientificRebuild20260829.FinsetChannelFactorization
import RhGapCriterion.ZeroPrimeTerminalReconstruction

/-!
# The selected singleton passage, factorized into the selected `EncZ` cell

`docs/RH_STRATEGIE_SEMANTIQUE.md` is authoritative.

`SameEventSingletonPassage.lean` stops at an explicitly reported boundary:

```text
EXACT_FIRST_MISSING_TYPED_BRIDGE = local selected passage contribution -> selected EncZ cell
AGGREGATION_OR_INFORMATION_LOSS_OCCURS_AT = sourceZeroChannel total sum
LOCAL_ENCODER_AGREES_WITH_ENCZ_SELECTED_CELL = false
```

This module builds that bridge.  It does three separate things, and deliberately keeps them
separate:

1. **Prime-label realization.**  It names the selected `EncZ` cell of the one-column stored block
   and proves it equals the local encoder's PRIME READOUT and the canonical `M` cell.  This
   discharges `LOCAL_PRIME_READOUT_AGREES_WITH_ENCZ` only.  It does NOT discharge
   `LOCAL_GZ_PASSAGE_ENCODED_INTO_ENCZ_CELL`, which stays `false`.

2. **Zero-side factorization with preserved local identity.**  It exhibits the seam's genuine
   FUNCTIONAL MIRROR pair `{rho, reflectConjZero rho}` as a selection of the canonical zero
   channel and instantiates the unconditional selection/rest chain at it.  The two named members
   survive to `zerosPrimeCountReal` as an explicit additive part; nothing is averaged away first.

3. **The exact typed seam.**  It proves that the selected `EncZ` cell is the value of one fixed
   extraction operator applied to `seamPairPart + seamRestPart`.  This is the requested
   factorization of the selected passage contribution INTO the selected `EncZ` cell, and it also
   makes the exact residual obstruction visible as a type: the pair enters only additively, under
   a floor and an infimum over a level set, so the cell cannot separate the pair from the rest.

Deliberately NOT done here:

```text
the stored column is the PAIR-SENSITIVE DEFECT column of the historical weld; it is NOT proved
  to be the prime pointed at by the true contact center of the member;
no nullity is assumed or transported;
no zero index is equated with a prime index;
no real ordinate gap is equated with a natural prime gap;
no `FiberedGapNullityFidelity`, `ZeroGapRigidity` or `CapturePreservesIntruderDefect` premise;
no bound on the rest.
```

Strength audit for every declaration below:

```text
USES_TRUE_ZETA_ZERO=true
PRESERVES_EXACT_RHO=true
PRESERVES_EXACT_MIRROR=true
PRESERVES_ORDERED_MIRROR_HEIGHT_FIBER=true      (through `SameEventSingletonPassageRaccord`)
PRESERVES_ACTUAL_GZ_PASSAGE=true                (through `MirrorFiberPassageWitness`)
PRESERVES_STORED_COLUMN=true                    (the localized weld's one-column block)
STORED_COLUMN_IS_TRUE_EVENT_PRIME=unproved
PRESERVES_SAME_PRIME_BLOCK=true
USES_RAW_ZERO_PRIME_RANK_EQUALITY=false
USES_RAW_CROSS_DOMAIN_GAP_EQUALITY=false
USES_RH=false
USES_BETA_HALF=false
USES_FALSE=false
CONTAINS_TERMINAL_PROPERTY_AS_FIELD=false
```
-/

open Complex

noncomputable section

namespace RhGap.ScientificRebuild20260829

/-! ## 1. The selected `EncZ` cell of the one-column event block -/

/-- The selected cell of the prime-language grammar reconstructed from the canonical zero
SOURCE, on the exact one-column block chosen by the seam's own localized weld.

This is an `EncZ` readout, never a raw `GZ` readout: `GZ` is the real internal zero grammar and
is not renamed here. -/
def selectedEncZCell {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (S : SameEventSingletonPassageRaccord T rho) : ℕ :=
  (RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource
    S.weld.partnership.block.pStart 1).gaps ⟨0, by omega⟩

/-- The selected `EncZ` cell is exactly the zero-source-reconstructed prime gap at the selected
event column. -/
theorem selectedEncZCell_eq_sourcePrimeGap
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (S : SameEventSingletonPassageRaccord T rho) :
    selectedEncZCell S
      = RhGap.sourcePrimeGap RhGap.canonicalZetaZeroSource
          S.weld.partnership.block.pStart := by
  simp [selectedEncZCell, RhGap.encodeZeroGrammar, RhGap.completeGrammarBlockOf]

/-- `EncZ = M` on the selected cell: the reconstructed cell IS the canonical prime gap.  This is
the repository's rigidity theorem specialized to the seam's own block. -/
theorem selectedEncZCell_eq_gnat
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (S : SameEventSingletonPassageRaccord T rho) :
    selectedEncZCell S = RhGap.gnat S.weld.partnership.block.pStart := by
  rw [selectedEncZCell_eq_sourcePrimeGap]
  rw [RhGap.sourcePrimeGap_canonical]
  exact RhGap.zeros_prime_gaps_eq_prime_gaps _

/-- **`LOCAL_PRIME_READOUT_AGREES_WITH_ENCZ = true`.**  The local crosswalk encoder's PRIME
READOUT on the singleton seam is exactly the selected `EncZ` prime readout.  Both sides reduce to
the same canonical `gnat` label of the seam's stored column.

Exact scope, to be read literally:

```text
crosswalk prime readout = selected EncZ prime readout = gnat (stored column).
```

This is prime-readout agreement ONLY.  It does NOT state

```text
LOCAL_GZ_PASSAGE_ENCODED_INTO_ENCZ_CELL,
```

i.e. it does not prove that the actual `GZ` passage carried by the same observable is what is
encoded into that `EncZ` cell.  The zero-passage field and the prime-cell field coexist in
`FiberedLocalEntryObservable`; no morphism from the former to the latter is proved here.  The
true-event version, which retains and consumes the event provenance, is
`ScientificRebuild20260829/TrueEventSingletonPassage.lean`. -/
theorem localPrimeReadout_agrees_with_encZ_selected_cell
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : SingletonPassageCrosswalk T rho) :
    (encodeSingletonPassage C).primeCellReadout = selectedEncZCell C.seam := by
  rw [encodeSingletonPassage_primeLabelRealization, selectedEncZCell_eq_gnat]

/-- The selected `EncZ` cell is strictly positive: it is a genuine consecutive-prime gap.  This
is the prime-side non-nullity of the master's §11, stated on the seam's own cell. -/
theorem selectedEncZCell_pos
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (S : SameEventSingletonPassageRaccord T rho) :
    0 < selectedEncZCell S := by
  rw [selectedEncZCell_eq_gnat]
  exact RhGap.gnat_pos _

/-! ## 2. The seam's genuine functional mirror pair as a channel selection -/

/-- The two genuine members carried by the seam: the supplied `rho` and its functional mirror.
Master §2: both are true nontrivial zeros and, under OFF, they are distinct and sit at exactly
the same height.  This is NOT the conjugation orbit `{rho, conj rho}`, which sits at opposite
heights. -/
def seamMirrorPairSelection (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ZeroSelection :=
  {rho, RhGap.reflectConjZero rho}

/-- Under OFF the two selected members are genuinely distinct, so the selection is a true pair. -/
theorem seamMirrorPairSelection_card
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} (hoff : (rho : ℂ).re ≠ 1 / 2) :
    (seamMirrorPairSelection rho).card = 2 := by
  have hne : rho ≠ RhGap.reflectConjZero rho :=
    fun h => (RhGap.reflectConjZero_ne_self_iff.mpr hoff) h.symm
  simpa [seamMirrorPairSelection] using Finset.card_pair hne

/-- The two selected members sit at exactly the same height.  This is the master's §2 mirror
law, recorded on the selection actually used by the factorization. -/
theorem seamMirrorPairSelection_same_height
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    RhGap.zeroHeight (RhGap.reflectConjZero rho) = RhGap.zeroHeight rho :=
  RhGap.reflectConjZero_zeroHeight rho

/-- The seam's own pair contribution to the canonical zero channel, at scale `x`. -/
def seamPairPrimitivePart (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (x : ℝ) : ℂ :=
  selectionPrimitivePart (seamMirrorPairSelection rho) x

/-- Everything else in the canonical zero channel, at scale `x`. -/
def seamRestPrimitivePart (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (x : ℝ) : ℂ :=
  selectionRestPrimitivePart (seamMirrorPairSelection rho) x

/-- **Non-vacuity: the pair part genuinely reads both named members.**  Under OFF it is
literally `x · (term(rho) + term(rho*))`; the mirror is not absorbed into the rest. -/
theorem seamPairPrimitivePart_reads_both_members
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} (hoff : (rho : ℂ).re ≠ 1 / 2) (x : ℝ) :
    seamPairPrimitivePart rho x
      = (x : ℂ) * (RhGap.nontrivialZeroResidueTerm x rho
          + RhGap.nontrivialZeroResidueTerm x (RhGap.reflectConjZero rho)) := by
  have hne : rho ≠ RhGap.reflectConjZero rho :=
    fun h => (RhGap.reflectConjZero_ne_self_iff.mpr hoff) h.symm
  exact selectionPrimitivePart_pair rho (RhGap.reflectConjZero rho) hne x

/-! ## 3. The seam pair survives every encoder stage, unconditionally -/

/-- Seam-pair part of the reconstructed `psi`. -/
def seamPairPsiRecovered (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (t : ℝ) : ℂ :=
  selectionPsiRecovered (seamMirrorPairSelection rho) t

/-- Rest part of the reconstructed `psi`. -/
def seamRestPsiRecovered (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (t : ℝ) : ℂ :=
  selectionRestPsiRecovered (seamMirrorPairSelection rho) t

/-- **Unconditional.**  Exact split of the reconstructed `psi` at the seam's mirror pair. -/
theorem seam_psi_rest_decomposition
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) {t : ℝ} (ht : 2 ≤ t) :
    RhGap.psiRecoveredFromZeros t
      = seamPairPsiRecovered rho t + seamRestPsiRecovered rho t :=
  selection_psi_rest_decomposition ht _

/-- Seam-pair part of the reconstructed weighted prime count. -/
def seamPairWeightedPart (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (x : ℝ) : ℝ :=
  selectionWeightedPart (seamMirrorPairSelection rho) x

/-- Rest part of the reconstructed weighted prime count. -/
def seamRestWeightedPart (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (x : ℝ) : ℝ :=
  selectionRestWeightedPart (seamMirrorPairSelection rho) x

/-- **Unconditional.**  Exact split of the reconstructed weighted prime count at the seam's
mirror pair, through the same Abel-summation integral used by the encoder. -/
theorem seam_weighted_count_rest_decomposition
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) {x : ℝ} (hx : 2 ≤ x) :
    RhGap.zerosWeightedCount x
      = seamPairWeightedPart rho x + seamRestWeightedPart rho x :=
  selection_weighted_count_rest_decomposition hx _

/-- Seam-pair part of the reconstructed real prime count. -/
def seamPairPrimeCountPart (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (RhGap.canonicalPiCutoff x),
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      seamPairWeightedPart rho (x ^ (1 / (m : ℝ) : ℝ))

/-- Rest part of the reconstructed real prime count. -/
def seamRestPrimeCountPart (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (RhGap.canonicalPiCutoff x),
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      seamRestWeightedPart rho (x ^ (1 / (m : ℝ) : ℝ))

/-- **Unconditional.**  The reconstructed real prime count splits exactly into the seam's own
mirror-pair part and its complement, for every `x ≥ 2`.  This is the deepest stage at which the
split is still additive. -/
theorem seam_prime_count_rest_decomposition
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) {x : ℝ} (hx : 2 ≤ x) :
    RhGap.zerosPrimeCountReal x
      = seamPairPrimeCountPart rho x + seamRestPrimeCountPart rho x :=
  selection_prime_count_rest_decomposition hx _

/-! ## 4. The extraction operator, and the exact typed seam -/

/-- The counting function induced by a real reconstructed prime count.  It evaluates its
argument only at natural thresholds `≥ 2`. -/
def countOfRealCount (F : ℝ → ℝ) (m : ℕ) : ℕ :=
  if 2 ≤ m then ⌊F (m : ℝ)⌋₊ else 0

/-- The canonical prime-gap extraction from a real reconstructed prime count: floor, then the
infimum of a level set, then a difference.  Neither step is linear. -/
def primeGapOfRealCount (F : ℝ → ℝ) (n : ℕ) : ℕ :=
  RhGap.posOfCount (countOfRealCount F) (n + 1) - RhGap.posOfCount (countOfRealCount F) n

/-- The extraction operator only ever inspects its argument at real thresholds `≥ 2`. -/
theorem countOfRealCount_congr {F G : ℝ → ℝ}
    (h : ∀ x : ℝ, 2 ≤ x → F x = G x) : countOfRealCount F = countOfRealCount G := by
  funext m
  unfold countOfRealCount
  by_cases hm : 2 ≤ m
  · have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [if_pos hm, if_pos hm, h _ this]
  · rw [if_neg hm, if_neg hm]

/-- Hence so does the prime-gap extraction. -/
theorem primeGapOfRealCount_congr {F G : ℝ → ℝ}
    (h : ∀ x : ℝ, 2 ≤ x → F x = G x) (n : ℕ) :
    primeGapOfRealCount F n = primeGapOfRealCount G n := by
  unfold primeGapOfRealCount
  rw [countOfRealCount_congr h]

/-- The zero-source encoder's prime gap IS this extraction applied to the reconstructed real
prime count.  No prime sequence is consulted. -/
theorem sourcePrimeGap_canonical_eq_extraction (n : ℕ) :
    RhGap.sourcePrimeGap RhGap.canonicalZetaZeroSource n
      = primeGapOfRealCount RhGap.zerosPrimeCountReal n := by
  rw [RhGap.sourcePrimeGap_canonical]
  rfl

/--
**The exact typed seam.**

The selected `EncZ` cell of the seam's own one-column event block is the value of the fixed
extraction operator applied to

```text
seamPairPrimeCountPart rho  +  seamRestPrimeCountPart rho,
```

where the pair part is built from the seam's own two genuine members `rho` and
`reflectConjZero rho` and nothing else.

This is the requested factorization of the selected local passage contribution into the selected
`EncZ` cell, with the local identity preserved all the way down: `rho` and its exact functional
mirror are still named on the right-hand side.

Nothing is assumed: no nullity, no rest bound, no cross-domain numerical equality, no rank
matching.
-/
theorem selectedEncZCell_factors_through_seam_split
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (S : SameEventSingletonPassageRaccord T rho) :
    selectedEncZCell S
      = primeGapOfRealCount
          (fun x => seamPairPrimeCountPart rho x + seamRestPrimeCountPart rho x)
          S.weld.partnership.block.pStart := by
  rw [selectedEncZCell_eq_sourcePrimeGap, sourcePrimeGap_canonical_eq_extraction]
  exact primeGapOfRealCount_congr
    (fun x hx => seam_prime_count_rest_decomposition rho hx) _

/--
**The same seam, stated on the local encoder.**

The local crosswalk encoder's prime readout — the observable that also carries the selected
genuine `GZ` passage — equals the extraction applied to the seam's own pair/rest split.  So the
local encoder and the global zero-source encoding agree on the selected cell, and that common
value is reached from the seam's two named members plus their complement.
-/
theorem localEncoder_factors_through_seam_split
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : SingletonPassageCrosswalk T rho) :
    (encodeSingletonPassage C).primeCellReadout
      = primeGapOfRealCount
          (fun x => seamPairPrimeCountPart rho x + seamRestPrimeCountPart rho x)
          C.seam.weld.partnership.block.pStart := by
  rw [localPrimeReadout_agrees_with_encZ_selected_cell]
  exact selectedEncZCell_factors_through_seam_split C.seam

/-- Both realizations of the seam are now available on ONE cell: the zero-side realization keeps
the exact selected genuine `GZ` passage, and the prime-side realization is the selected `EncZ`
cell, which `EncZ = M` identifies with the canonical prime gap.  The two statements are kept
separate, exactly as the architecture requires. -/
theorem seam_two_realizations
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : SingletonPassageCrosswalk T rho) :
    (encodeSingletonPassage C).zeroPassageReadout = some 0
      ∧ (encodeSingletonPassage C).primeCellReadout
          = RhGap.gnat C.seam.weld.partnership.block.pStart :=
  ⟨encodeSingletonPassage_zeroRealization C,
    encodeSingletonPassage_primeLabelRealization C⟩

/-! ## 5. Optional analytic control on the aggregate channel

CLASSIFICATION (corrected 2026-08-29, second pass):

```text
ANALYTIC_AGGREGATE_CONTROL
NOT_EVENT_IDENTITY_BRIDGE
NOT_TERMINAL_TARGET
```

The proposition below compares only `extraction(pair + rest)` with `extraction(rest)` inside the
aggregate zero channel.  It mentions NONE of

```text
the actual GZ passage, gapIndex, MirrorFiberPassageWitness,
the true contact pair of rho, the contact-derived center,
the precise prime pointed at by that center, the Tour/cocycle same-event provenance,
```

so it cannot establish that the null `GZ` passage is the entry realized by the selected `EncZ`/`M`
cell.  It is therefore NOT the next semantic representation target, NOT a "last lock", and NOT the
residual obstruction; an earlier report classified it that way and that classification is
withdrawn.  The event-identity work is in
`ScientificRebuild20260829/TrueContactCenterPrimeEvent.lean`.

It is retained here only as an optional no-compensation diagnostic on the aggregate channel, and
it is used as a premise NOWHERE. -/

/-- Optional analytic no-compensation control: the seam's rest part does not absorb the seam's
pair part at the stored column.  Aggregate-only; it identifies no event.  Used as a premise
nowhere. -/
def SeamRestDoesNotAbsorbPair
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (n : ℕ) : Prop :=
  primeGapOfRealCount
      (fun x => seamPairPrimeCountPart rho x + seamRestPrimeCountPart rho x) n
    ≠ primeGapOfRealCount (fun x => seamRestPrimeCountPart rho x) n

/-- **Audit, not a closure.**  If the rest genuinely fails to absorb the pair at the seam's
column, the selected `EncZ` cell differs from the cell the rest alone would produce.  This is a
tautology of the seam and is recorded only to make the shape of the remaining obligation
explicit; it proves nothing about `beta`. -/
theorem selectedEncZCell_ne_restOnlyCell_of_noAbsorption
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (S : SameEventSingletonPassageRaccord T rho)
    (h : SeamRestDoesNotAbsorbPair rho S.weld.partnership.block.pStart) :
    selectedEncZCell S
      ≠ primeGapOfRealCount (fun x => seamRestPrimeCountPart rho x)
          S.weld.partnership.block.pStart := by
  rw [selectedEncZCell_factors_through_seam_split]
  exact h

#print axioms RhGap.ScientificRebuild20260829.selectedEncZCell_eq_gnat
#print axioms RhGap.ScientificRebuild20260829.localPrimeReadout_agrees_with_encZ_selected_cell
#print axioms RhGap.ScientificRebuild20260829.selectedEncZCell_pos
#print axioms RhGap.ScientificRebuild20260829.seamMirrorPairSelection_card
#print axioms RhGap.ScientificRebuild20260829.seamPairPrimitivePart_reads_both_members
#print axioms RhGap.ScientificRebuild20260829.seam_psi_rest_decomposition
#print axioms RhGap.ScientificRebuild20260829.seam_weighted_count_rest_decomposition
#print axioms RhGap.ScientificRebuild20260829.seam_prime_count_rest_decomposition
#print axioms RhGap.ScientificRebuild20260829.selectedEncZCell_factors_through_seam_split
#print axioms RhGap.ScientificRebuild20260829.localEncoder_factors_through_seam_split
#print axioms RhGap.ScientificRebuild20260829.seam_two_realizations

end RhGap.ScientificRebuild20260829
