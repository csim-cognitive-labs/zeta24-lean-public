/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Closure
import RHV2Fresh.Zero.ThreeZeros

/-!
# RHV2 — upstream positivity of tower journeys

Authority: the three V3 masters, and in particular the append-only addendum
`ADDENDUM LEAN APPEND-ONLY — POSITIVITE AMONT DES VOYAGES DE TOUR`
(`docs/RHV2_STRATEGIE_LEAN.md`, 2026-09-09).

This module is a TRANSCRIPTION REPAIR, not a scientific step.  It re-orients the
dependencies of the terminal chain so that the height positivity of genuine
tower journeys is materialised UPSTREAM and consumed downstream, instead of
being reached at the very end through externally supplied prime-side
parameters.

Nothing below mentions `hOrder`, `hCorridor`, `hNullity`, a nullity token, an
acquired-input structure, a prime, a rank, a place, or a member index.  The two
positivities of section A of the addendum are kept strictly apart:

* **A1**, the intrinsic positivity of the height of a genuine upper member,
  `thm_journeyHeight_positive`, available from the first line of the chain;
* **A2**, the positivity of a real displacement between two genuinely
  successive and distinct journeys, `PGenuineJourneyHeightGapPositivity`.

Then, in the order imposed by section E of the addendum: the triple with its
two gaps (E4), the SAME-E produced by OFF (E5-E7), and the universalisation
(E8) down to `RiemannHypothesis`.

No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/

namespace RHV2Fresh

/-! ## A1 — intrinsic positivity of the height, available upstream -/

/-- **A1.** Every genuine upper member travels at a strictly positive height.
This is `thm_towerHeight_positive` (`Tower/Core.lean`), re-exposed here at the
head of the journey chain so that no later step has to go and fetch it. -/
theorem thm_journeyHeight_positive (zZero : TUpperNonTrivialZetaZero) :
    0 < rZeroHeight zZero.1 :=
  thm_towerHeight_positive zZero

/-! ## A2 — positivity of a real displacement between two distinct successive
journeys -/

/-- **A2.** Two genuinely successive and distinct journeys carry two ordered
distinct heights, hence a strictly positive height gap.

ONE TOWER = ONE TRANSPORTED MEMBER: a passage of `TZeroPassage` is exactly the
datum of two genuinely globally consecutive, hence distinct, transported
members, so its two journeys are two distinct journeys. -/
def PGenuineJourneyHeightGapPositivity : Prop :=
  ∀ E : TZeroPassage,
    0 < rZeroHeight E.zZeroPassageEarlierMember →
    0 < rZeroHeight E.zZeroPassageLaterMember →
    0 < rZeroHeightGap E

/-- The strict order of the heights of two distinct successive journeys and the
strict positivity of their gap are the same statement, read once as an order
and once as a displacement.  This is the immediate derivation of the addendum's
step 3 from its step 2. -/
theorem thm_journeyHeightGap_positive_iff_height_lt (E : TZeroPassage) :
    0 < rZeroHeightGap E ↔
      rZeroHeight E.zZeroPassageEarlierMember <
        rZeroHeight E.zZeroPassageLaterMember := by
  unfold rZeroHeightGap
  exact sub_pos

/-- Exact residue of A2 in the Lean transcription.

The order stored in a passage is the lexicographic order of the journey, height
first.  It therefore already gives the strict inequality of the heights in every
case EXCEPT the degenerate one where the two journeys share their height and are
separated only by their radial coordinate.  A2 is thus reduced, with no external
parameter and no intermediate lock, to the impossibility of that single
configuration. -/
theorem thm_journeyHeightGapPositivity_iff_noSameHeightSuccession :
    PGenuineJourneyHeightGapPositivity ↔
      ∀ E : TZeroPassage,
        0 < rZeroHeight E.zZeroPassageEarlierMember →
        0 < rZeroHeight E.zZeroPassageLaterMember →
        rZeroHeight E.zZeroPassageEarlierMember =
          rZeroHeight E.zZeroPassageLaterMember →
        False := by
  constructor
  · intro hPositivity E hEarlier hLater hSameHeight
    have hGapPositive := hPositivity E hEarlier hLater
    rw [thm_journeyHeightGap_positive_iff_height_lt] at hGapPositive
    exact absurd hSameHeight (ne_of_lt hGapPositive)
  · intro hNoSameHeight E hEarlier hLater
    rw [thm_journeyHeightGap_positive_iff_height_lt]
    rcases (thm_zeroMemberPrecedes_iff_height_radial_lex
        E.zZeroPassageEarlierMember E.zZeroPassageLaterMember).mp
        E.hConsecutive.1 with hHeightStrict | hSameHeight
    · exact hHeightStrict
    · exact absurd (hNoSameHeight E hEarlier hLater hSameHeight.1) not_false

/-! ## E4 — the triple and its two gaps, SAME-MIDDLE unchanged -/

/-- **The triple, with its two strictly positive gaps.**

Three genuinely consecutive members give two passages AROUND THE SAME MEDIAN
MEMBER: `tZeroEarlierPassage` ends on `zMiddleZero` and `tZeroLaterPassage`
starts from that very same `zMiddleZero`, by definition and not by an added
identification.  A2 applies to each of them. -/
theorem thm_tripleTwoHeightGaps_positive_of_journeys
    (hPositivity : PGenuineJourneyHeightGapPositivity)
    (tThreeZeros : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight tThreeZeros.zEarlierZero)
    (hMiddle : 0 < rZeroHeight tThreeZeros.zMiddleZero)
    (hLater : 0 < rZeroHeight tThreeZeros.zLaterZero) :
    0 < rEarlierZeroHeightGap tThreeZeros ∧
      0 < rLaterZeroHeightGap tThreeZeros :=
  ⟨hPositivity (tZeroEarlierPassage tThreeZeros) hEarlier hMiddle,
    hPositivity (tZeroLaterPassage tThreeZeros) hMiddle hLater⟩

/-! ## E5–E7 — the SAME-E produced by OFF, and the contradiction -/

/-- **E5–E7.** The functional mirror of an off-critical-line member manufactures
a genuine globally consecutive passage `E_OFF` at exactly the same height, so
`gap(E_OFF) = 0`; A2 applied to that very same `E_OFF` gives `gap(E_OFF) > 0`.
The SAME-E is preserved: one single passage carries both readings. -/
theorem thm_offSameEJourney_contradiction
    (hPositivity : PGenuineJourneyHeightGapPositivity)
    (zOffUpper : TOffCriticalLineUpperZero) : False :=
  offUpperZero_impossible_of_allPositivePassages hPositivity zOffUpper

/-! ## E8 — universalisation -/

/-- **E8, upper branch.** -/
theorem thm_allUpperJourneysOnCriticalLine_of_journeyPositivity
    (hPositivity : PGenuineJourneyHeightGapPositivity)
    (zZero : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition zZero.1 = 1 / 2 :=
  allUpperNontrivialZetaZerosOnCriticalLine_of_allPositivePassages
    hPositivity zZero

/-- **E8, terminal.** `RiemannHypothesis` carried by the upstream positivity of
the journeys alone.

Compare with `riemannHypothesis_of_centralTwoComponents`
(`Master/CentralPrimeRoute.lean`) and with
`riemannHypothesis_of_centralObservables` (`Master/LocalLawReduction.lean`):
this statement carries NO prime-side parameter at all — no local law, no nullity
conservation, no order, no corridor.  That is the exact effect of section D of
the addendum on the transcription's dependencies. -/
theorem riemannHypothesis_of_journeyPositivity
    (hPositivity : PGenuineJourneyHeightGapPositivity) :
    RiemannHypothesis :=
  riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
    (thm_allUpperJourneysOnCriticalLine_of_journeyPositivity hPositivity)

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.thm_journeyHeight_positive
#check @RHV2Fresh.PGenuineJourneyHeightGapPositivity
#check @RHV2Fresh.thm_journeyHeightGap_positive_iff_height_lt
#check @RHV2Fresh.thm_journeyHeightGapPositivity_iff_noSameHeightSuccession
#check @RHV2Fresh.thm_tripleTwoHeightGaps_positive_of_journeys
#check @RHV2Fresh.thm_offSameEJourney_contradiction
#check @RHV2Fresh.thm_allUpperJourneysOnCriticalLine_of_journeyPositivity
#check @RHV2Fresh.riemannHypothesis_of_journeyPositivity
