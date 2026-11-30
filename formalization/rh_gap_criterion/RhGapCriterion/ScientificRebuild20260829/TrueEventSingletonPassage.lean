/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/

import RhGapCriterion.ScientificRebuild20260829.TrueContactCenterPrimeEvent
import RhGapCriterion.ScientificRebuild20260829.SingletonPassageEncZFactorization

/-!
# The mirror-fiber passage aligned with the TRUE contact-center prime event

`docs/RH_STRATEGIE_SEMANTIQUE.md` is authoritative.

## Why this module exists

`SameEventSingletonPassage.lean` builds its raccord on `weld.junction.primeIndex`.  That index has
an exact provenance: `RhGap.offline_orbit_internal_defect_ge_two` produces, by contradiction, SOME
`j ≥ 2` at which the row contributions of `rho` and `reflectConjZero rho` differ.  That is a real
pair-sensitive prime column, but it is NOT proved to be the prime that the member's own true
contact center points at.  Naming it "the event cell" because it is stored in the same record
would be an object substitution.

This module therefore builds the preferred architecture

```text
MirrorFiberPassageWitness rho
TrueContactCenterPrimeEventCell rho
→ TrueEventSingletonPassageRaccord rho
```

instead of

```text
pick the defect column first
→ call it the event cell afterwards.
```

The prime column of the raccord below is the one FORCED by the center of `rho`'s true contact
pair.  Nothing else selects it.

## Status of the three realizations (master §7 / §10 architecture)

```text
ZERO REALIZATION       : proved — the observable reads the exact MirrorFiberPassageWitness passage.
PRIME EVENT REALIZATION: proved — the observable reads the exact true contact-center event cell.
EncZ REALIZATION       : proved on the TRUE event column, with the event provenance retained in
                         the statement (the column is `event.primeIndex`, definable only from the
                         center).
```

What is still missing is the INHABITATION of `TrueContactCenterPrimeEventCell`, i.e.
`TrueContactCenterHitsCanonicalPrime`.  Every theorem below is unconditional in the cell; only the
existence theorem consumes that named proposition, and it consumes it explicitly.

## Force audit

```text
USES_RH=false
USES_BETA_HALF=false
USES_FALSE=false
USES_NULLITY_TRANSPORT=false
USES_RAW_ZERO_PRIME_RANK_EQUALITY=false
USES_RAW_CROSS_DOMAIN_GAP_EQUALITY=false
USES_PAIR_SENSITIVE_DEFECT_COLUMN=false
CONTAINS_TERMINAL_PROPERTY_AS_FIELD=false
```
-/

open Complex

noncomputable section

namespace RhGap.ScientificRebuild20260829

open RhGap.ScientificRebuild20260828

/-! ## 1. The raccord built on the true event prime -/

/-- The exact mirror-fiber `GZ` passage of `rho`, together with the one-column canonical prime
place that the center of `rho`'s own true contact pair points at.

Both sides are independently anchored on the SAME member `rho`.  The two global indices remain
distinct: `passage.gapIndex` lives in the zero history, `event.primeIndex` in the prime history,
and no theorem below equates them. -/
structure TrueEventSingletonPassageRaccord
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) where
  passage : MirrorFiberPassageWitness T rho
  contactIndex : ℤ
  stage : ℕ
  event : TrueContactCenterPrimeEventCell rho contactIndex stage
  raccord : RhGap.SemanticStructuralRaccord T passage.gapIndex event.primeIndex 1
  raccord_is_canonical : raccord =
    RhGap.canonicalSemanticStructuralRaccord T passage.gapIndex event.primeIndex 1
      passage.local_two_member_window_full event.primeIndex_ge_two

namespace TrueEventSingletonPassageRaccord

variable {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
  (S : TrueEventSingletonPassageRaccord T rho)

/-- The unique local passage is assigned to the unique local prime place, and that place is the
TRUE event column. -/
theorem uniquePlace_maps_to_trueEventPrime :
    S.raccord.primeRankOfPassage ⟨0, by omega⟩ = S.event.primeIndex := by
  rw [S.raccord_is_canonical]
  rfl

/-- The selected genuine `GZ` passage of the mirror fiber is null. -/
theorem orderedGap_eq_zero :
    RhGap.orderedInternalGapWithNext T S.passage.gapIndex = some 0 :=
  S.passage.orderedGap_eq_zero

/-- The event prime is the exact center of `rho`'s true contact pair. -/
theorem center_points_at_event_prime :
    trueContactCenter S.contactIndex S.stage rho = (RhGap.p S.event.primeIndex : ℝ) :=
  S.event.center_eq_prime

/-- `EncZ = M` on the true event column. -/
theorem encZ_eq_M_on_trueEvent :
    RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource S.event.primeIndex 1
      = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat S.event.primeIndex 1 :=
  S.event.encZ_eq_M_on_event_block

end TrueEventSingletonPassageRaccord

/-- Existence, conditional ONLY on the exact first missing typed theorem.  Everything else in the
construction is already proved. -/
theorem trueEventSingletonPassageRaccord_of_hit
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hmem : rho ∈ RhGap.positiveRepresentatives T)
    (hoff : (rho : ℂ).re ≠ 1 / 2)
    (hhit : TrueContactCenterHitsCanonicalPrime rho) :
    Nonempty (TrueEventSingletonPassageRaccord T rho) := by
  have hpos : 0 < (rho : ℂ).im := by
    unfold RhGap.positiveRepresentatives at hmem
    rw [Finset.mem_filter] at hmem
    exact hmem.2
  obtain ⟨P⟩ := mirrorFiberPassageWitness_exists T rho hmem hoff
  obtain ⟨k, m, ⟨E⟩⟩ := trueContactCenterPrimeEventCell_of_hit hpos hhit
  exact ⟨{
    passage := P
    contactIndex := k
    stage := m
    event := E
    raccord := RhGap.canonicalSemanticStructuralRaccord T P.gapIndex E.primeIndex 1
      P.local_two_member_window_full E.primeIndex_ge_two
    raccord_is_canonical := rfl
  }⟩

/-! ## 2. The crosswalk restricted to (actual GZ passage) x (true event prime column) -/

/-- The existing crosswalk, restricted exactly as master §8 requires: the two rows are the genuine
endpoints of the selected mirror-fiber passage, and the prime column is the true contact-center
event column. -/
structure TrueEventCrosswalk
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) where
  seam : TrueEventSingletonPassageRaccord T rho
  leftCell : RhGap.ConstellationPrimePatternCrosswalkCell T 1
  rightCell : RhGap.ConstellationPrimePatternCrosswalkCell T 1
  left_row : leftCell.rowIndex = seam.passage.gapIndex
  right_row : rightCell.rowIndex = seam.passage.gapIndex + 1
  left_column : leftCell.column = 0
  right_column : rightCell.column = 0

/-- Canonical restriction. -/
def trueEventCrosswalk
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (S : TrueEventSingletonPassageRaccord T rho) : TrueEventCrosswalk T rho where
  seam := S
  leftCell := {
    rowIndex := S.passage.gapIndex
    rowIndex_lt := lt_trans (Nat.lt_succ_self _) S.passage.gapIndex_succ_lt
    column := 0
    column_lt := by omega
  }
  rightCell := {
    rowIndex := S.passage.gapIndex + 1
    rowIndex_lt := S.passage.gapIndex_succ_lt
    column := 0
    column_lt := by omega
  }
  left_row := rfl
  right_row := rfl
  left_column := rfl
  right_column := rfl

namespace TrueEventCrosswalk

variable {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
  (C : TrueEventCrosswalk T rho)

/-- The left row reads the exact selected actual `GZ` passage. -/
theorem leftInternalGap_eq_zero :
    RhGap.crosswalkInternalGapWithNext C.leftCell = some 0 := by
  unfold RhGap.crosswalkInternalGapWithNext
  rw [C.left_row]
  exact C.seam.passage.orderedGap_eq_zero

/-- The two rows are exactly the two endpoints of the selected local passage. -/
theorem endpointMembers_exact :
    RhGap.crosswalkMember C.leftCell =
        (RhGap.orderedPositiveRepresentatives T).get
          ⟨C.seam.passage.gapIndex,
            lt_trans (Nat.lt_succ_self _) C.seam.passage.gapIndex_succ_lt⟩
      ∧ RhGap.crosswalkMember C.rightCell =
        (RhGap.orderedPositiveRepresentatives T).get
          ⟨C.seam.passage.gapIndex + 1, C.seam.passage.gapIndex_succ_lt⟩ := by
  constructor <;> unfold RhGap.crosswalkMember <;> congr
  · exact C.left_row
  · exact C.right_row

/-- Both rows carry the TRUE event prime column. -/
theorem sameTrueEventPrimeColumn :
    RhGap.crosswalkPrimeGap C.seam.event.primeIndex C.leftCell =
        RhGap.gnat C.seam.event.primeIndex
      ∧ RhGap.crosswalkPrimeGap C.seam.event.primeIndex C.rightCell =
        RhGap.gnat C.seam.event.primeIndex := by
  constructor <;> simp [RhGap.crosswalkPrimeGap, C.left_column, C.right_column]

/-- The member-sensitive entries remain the pre-aggregation contributions of the two genuine
endpoints on the true event column. -/
theorem refinementEntries_read_endpoint_members :
    RhGap.crosswalkRefinementEntry C.seam.event.primeIndex C.leftCell =
        RhGap.zeroPrimeStepContribution (RhGap.crosswalkMember C.leftCell)
          C.seam.event.primeIndex 0
      ∧ RhGap.crosswalkRefinementEntry C.seam.event.primeIndex C.rightCell =
        RhGap.zeroPrimeStepContribution (RhGap.crosswalkMember C.rightCell)
          C.seam.event.primeIndex 0 := by
  constructor <;> rw [RhGap.crosswalk_refinementEntry_eq] <;> congr
  · exact C.left_column
  · exact C.right_column

end TrueEventCrosswalk

/-! ## 3. The common same-event local observable -/

/-- One local object carrying, for the SAME member `rho`, the actual mirror-fiber `GZ` passage and
the true contact-center prime event.  The fields are separate observations: there is no
cross-domain equality field and no nullity-transport field. -/
structure TrueEventLocalObservable where
  zeroPassageReadout : Option ℝ
  contactLeft : ℝ
  contactRight : ℝ
  contactCenter : ℝ
  eventPrimeIndex : ℕ
  eventEncZCell : ℕ
  leftSourceContribution : ℂ
  rightSourceContribution : ℂ

/-- The local encoder on the restricted crosswalk of a true-event raccord. -/
noncomputable def encodeTrueEvent
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : TrueEventCrosswalk T rho) : TrueEventLocalObservable where
  zeroPassageReadout := RhGap.crosswalkInternalGapWithNext C.leftCell
  contactLeft := RhGap.trueZeroTangentContact rho C.seam.contactIndex
  contactRight :=
    RhGap.trueZeroTangentStageRight rho C.seam.contactIndex C.seam.stage
  contactCenter := trueContactCenter C.seam.contactIndex C.seam.stage rho
  eventPrimeIndex := C.seam.event.primeIndex
  eventEncZCell := C.seam.event.eventEncZCell
  leftSourceContribution :=
    RhGap.crosswalkRefinementEntry C.seam.event.primeIndex C.leftCell
  rightSourceContribution :=
    RhGap.crosswalkRefinementEntry C.seam.event.primeIndex C.rightCell

/-- **ZERO REALIZATION.**  The common observable reads the exact `MirrorFiberPassageWitness`
`GZ` passage, and that passage is null. -/
theorem encodeTrueEvent_zeroRealization
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : TrueEventCrosswalk T rho) :
    (encodeTrueEvent C).zeroPassageReadout =
        RhGap.orderedInternalGapWithNext T C.seam.passage.gapIndex
      ∧ (encodeTrueEvent C).zeroPassageReadout = some 0 := by
  refine ⟨?_, C.leftInternalGap_eq_zero⟩
  change RhGap.crosswalkInternalGapWithNext C.leftCell
      = RhGap.orderedInternalGapWithNext T C.seam.passage.gapIndex
  unfold RhGap.crosswalkInternalGapWithNext
  rw [C.left_row]

/-- **PRIME EVENT REALIZATION.**  The common observable reads the exact true contact-center event
cell: its center is the canonical prime it points at, that prime lies strictly inside the member's
own contact pair, and the same pair recovers the member's actual `gamma` and `beta`.  The event
provenance is consumed by the statement, not merely stored. -/
theorem encodeTrueEvent_primeEventRealization
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : TrueEventCrosswalk T rho) :
    (encodeTrueEvent C).contactCenter
        = (RhGap.p (encodeTrueEvent C).eventPrimeIndex : ℝ)
      ∧ Nat.Prime (RhGap.p (encodeTrueEvent C).eventPrimeIndex)
      ∧ (encodeTrueEvent C).contactLeft
          < (RhGap.p (encodeTrueEvent C).eventPrimeIndex : ℝ)
      ∧ (RhGap.p (encodeTrueEvent C).eventPrimeIndex : ℝ)
          < (encodeTrueEvent C).contactRight
      ∧ RhGap.e44RecoveredGamma
          (encodeTrueEvent C).contactLeft (encodeTrueEvent C).contactRight
          C.seam.stage = (rho : ℂ).im
      ∧ RhGap.e44TangentRecoveredBeta
          (encodeTrueEvent C).contactLeft (encodeTrueEvent C).contactRight
          C.seam.stage = (rho : ℂ).re := by
  refine ⟨C.seam.event.center_eq_prime, C.seam.event.event_prime_isPrime,
    C.seam.event.event_prime_strictly_inside.1,
    C.seam.event.event_prime_strictly_inside.2,
    C.seam.event.recovers_gamma, C.seam.event.recovers_beta⟩

/-- **EncZ REALIZATION on the true event cell.**  The zero-source encoding, read on the column
that the member's own contact center points at, is the canonical prime gap of that same column,
and it is strictly positive.

The event provenance is retained: the column is `C.seam.event.primeIndex`, which is definable only
from `TrueContactCenterPrimeEventCell`.  This theorem is therefore NOT the earlier prime-label
agreement, which held for any stored column. -/
theorem encodeTrueEvent_encZRealization
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : TrueEventCrosswalk T rho) :
    (encodeTrueEvent C).eventEncZCell
        = (RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource
            (encodeTrueEvent C).eventPrimeIndex 1).gaps ⟨0, by omega⟩
      ∧ (encodeTrueEvent C).eventEncZCell
          = RhGap.gnat (encodeTrueEvent C).eventPrimeIndex
      ∧ RhGap.crosswalkPrimeGap (encodeTrueEvent C).eventPrimeIndex C.leftCell
          = (encodeTrueEvent C).eventEncZCell
      ∧ 0 < (encodeTrueEvent C).eventEncZCell := by
  refine ⟨rfl, C.seam.event.eventEncZCell_eq_gnat, ?_, C.seam.event.eventEncZCell_pos⟩
  change RhGap.crosswalkPrimeGap C.seam.event.primeIndex C.leftCell
      = C.seam.event.eventEncZCell
  rw [C.seam.event.eventEncZCell_eq_gnat]
  exact C.sameTrueEventPrimeColumn.1

/-- The three realizations on ONE object, for ONE member, with no cross-domain equality between
them. -/
theorem trueEvent_three_realizations
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (C : TrueEventCrosswalk T rho) :
    (encodeTrueEvent C).zeroPassageReadout = some 0
      ∧ (encodeTrueEvent C).contactCenter
          = (RhGap.p (encodeTrueEvent C).eventPrimeIndex : ℝ)
      ∧ (encodeTrueEvent C).eventEncZCell
          = RhGap.gnat (encodeTrueEvent C).eventPrimeIndex
      ∧ 0 < (encodeTrueEvent C).eventEncZCell :=
  ⟨(encodeTrueEvent_zeroRealization C).2,
    (encodeTrueEvent_primeEventRealization C).1,
    (encodeTrueEvent_encZRealization C).2.1,
    (encodeTrueEvent_encZRealization C).2.2.2⟩

/-! ## 4. Relation to the historical pair-sensitive defect column

The historical seam's column comes from `RhGap.offline_orbit_internal_defect_ge_two`.  Whether it
coincides with the true event column is an OPEN prime-history statement.  It is named here and
used as a premise nowhere. -/

/-- Named open statement: the pair-sensitive defect column of the historical seam is the same
prime-history index as the true contact-center event column of the same member.  This is a
global-index equality on the PRIME HISTORY only; it is NOT a zero-rank = prime-rank equality. -/
def DefectColumnIsTrueEventPrime
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (S : SameEventSingletonPassageRaccord T rho)
    {k : ℤ} {m : ℕ} (E : TrueContactCenterPrimeEventCell rho k m) : Prop :=
  S.weld.partnership.block.pStart = E.primeIndex

/-- If the two columns ever coincide, the historical selected `EncZ` cell and the true event
`EncZ` cell are literally the same natural number.  Conditional; the hypothesis is not proved. -/
theorem seam_and_trueEvent_same_encZ_cell
    {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    {S : SameEventSingletonPassageRaccord T rho}
    {k : ℤ} {m : ℕ} {E : TrueContactCenterPrimeEventCell rho k m}
    (h : DefectColumnIsTrueEventPrime S E) :
    selectedEncZCell S = E.eventEncZCell := by
  rw [selectedEncZCell_eq_gnat, E.eventEncZCell_eq_gnat, h]

end RhGap.ScientificRebuild20260829

open RhGap.ScientificRebuild20260829.TrueEventSingletonPassageRaccord in
#print axioms uniquePlace_maps_to_trueEventPrime
#print axioms RhGap.ScientificRebuild20260829.trueEventSingletonPassageRaccord_of_hit
#print axioms RhGap.ScientificRebuild20260829.TrueEventCrosswalk.leftInternalGap_eq_zero
#print axioms RhGap.ScientificRebuild20260829.TrueEventCrosswalk.sameTrueEventPrimeColumn
#print axioms RhGap.ScientificRebuild20260829.encodeTrueEvent_zeroRealization
#print axioms RhGap.ScientificRebuild20260829.encodeTrueEvent_primeEventRealization
#print axioms RhGap.ScientificRebuild20260829.encodeTrueEvent_encZRealization
#print axioms RhGap.ScientificRebuild20260829.trueEvent_three_realizations
#print axioms RhGap.ScientificRebuild20260829.seam_and_trueEvent_same_encZ_cell
