/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Prime.GapEvent
import RHV3Lean.Objects.HeightEventPrimeGap

/-!
# RHV4 — height events and variable prime-gap bonds

This is the event-level route needed by the corrected RHV4 semantics.

A distinct positive zero height is a node.  A grammatical transition is the
whole gap between two consecutive distinct height nodes.  The corresponding
prime-side transition is the complete event `(p_n,p_(n+1))`, whose bond is the
variable arithmetic gap `p_(n+1)-p_n`.

Changing only `beta` at a fixed height does not create a new height event and
therefore does not increment the event prime.  This is deliberately different
from the member-sensitive zero-source indexing, which may distinguish members
inside one height fibre.

No statement in this file identifies an event bond with `π/T`.  The latter is
only an internal logarithmic width of two consecutive incidences in one Tower.
-/

namespace RHV5Fresh

open RHV3Lean

abbrev THeightEvent := RHV3Lean.TZeroHeightEvent
abbrev THeightGap := RHV3Lean.TZeroHeightGap
abbrev THeightGrammarEvent := RHV3Lean.TZeroHeightGrammarEvent

noncomputable def heightEventOf (z : TUpperNonTrivialZetaZero) : THeightEvent :=
  tZeroHeightEvent z

noncomputable def heightEventPrimeEvent (e : THeightEvent) : TPrimeGapEvent :=
  ⟨nZeroHeightEventIndex e⟩

noncomputable def heightGapPrimeEvent (g : THeightGap) : TPrimeGapEvent :=
  ⟨nZeroHeightEventIndex g.earlier⟩

/-- Same height means the same event node; changing beta does not advance the
height-event grammar. -/
theorem thm_rhv4_sameHeight_sameHeightEvent
    {z₁ z₂ : TUpperNonTrivialZetaZero}
    (hHeight : rZeroHeight z₁.1 = rZeroHeight z₂.1) :
    heightEventOf z₁ = heightEventOf z₂ := by
  exact thm_sameHeight_sameHeightEvent hHeight

/-- Same height also means the same canonical prime attached to the height
node.  In particular a beta displacement at fixed T is not a prime-event step. -/
theorem thm_rhv4_betaChange_does_not_increment_primeEvent
    {z₁ z₂ : TUpperNonTrivialZetaZero}
    (hHeight : rZeroHeight z₁.1 = rZeroHeight z₂.1) :
    nHeightEventMZOccurrence (heightEventOf z₁) =
      nHeightEventMZOccurrence (heightEventOf z₂) := by
  exact thm_sameHeight_sameReconstructedPrime hHeight

/-- Event-valued form of the same statement. -/
theorem thm_rhv4_sameHeight_samePrimeEvent
    {z₁ z₂ : TUpperNonTrivialZetaZero}
    (hHeight : rZeroHeight z₁.1 = rZeroHeight z₂.1) :
    heightEventPrimeEvent (heightEventOf z₁) =
      heightEventPrimeEvent (heightEventOf z₂) := by
  apply TPrimeGapEvent.ext
  exact thm_heightEventIndex_eq_of_sameHeight hHeight

/-- Consecutive distinct heights advance the event index by exactly one. -/
theorem thm_rhv4_consecutiveHeightEvents_rank_succ (g : THeightGap) :
    (heightEventPrimeEvent g.later).rank =
      (heightEventPrimeEvent g.earlier).rank + 1 := by
  exact thm_consecutiveHeightEvents_index_succ g

/-- A genuine height gap maps to the exact consecutive-prime event. -/
theorem thm_rhv4_heightGap_entryPrime (g : THeightGap) :
    nHeightEventMZOccurrence g.earlier = (heightGapPrimeEvent g).leftPrime := by
  exact thm_heightGap_entryPrime g

theorem thm_rhv4_heightGap_exitPrime (g : THeightGap) :
    nHeightEventMZOccurrence g.later = (heightGapPrimeEvent g).rightPrime := by
  exact thm_heightGap_exitPrime_is_successor g

/-- The bond carried by a genuine height event is the positive variable prime
 gap of its exact prime event. -/
theorem thm_rhv4_heightGap_eventBond_positive (g : THeightGap) :
    0 < (heightGapPrimeEvent g).gap :=
  thm_gapEvent_gap_positive _

/-- An OFF mirror stays on the same height-event node. -/
theorem thm_rhv4_offMirror_sameHeightEvent
    (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) :
    heightEventOf (zUpperMirrorZero z) = heightEventOf z := by
  exact thm_offMirror_sameHeightEvent z hOff

/-- Therefore an OFF mirror pair cannot itself be the two endpoints of a
positive height event / prime-gap bond. -/
theorem thm_rhv4_offMirror_cannot_consume_primeGap
    (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) :
    ¬ ∃ g : THeightGap,
      g.earlier = heightEventOf z ∧
      g.later = heightEventOf (zUpperMirrorZero z) := by
  exact thm_offMirror_cannot_consume_primeGap z hOff

end RHV5Fresh
