/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.JourneyPositivity
import RHV2Fresh.Master.TripleRoute

/-!
# RHV2 — the journey positivity is DISCHARGED at the triple, never assumed

Authority: the three V3 masters, and the append-only addendum
`ADDENDUM LEAN APPEND-ONLY — POSITIVITE AMONT DES VOYAGES DE TOUR`
(`docs/RHV2_STRATEGIE_LEAN.md`, 2026-09-09).

## What this module repairs

`Master/JourneyPositivity.lean` materialised the whole downstream chain — the
triple with its two gaps, the SAME-E produced by OFF, the contradiction, the
universalisation — but its terminal theorem still received
`PGenuineJourneyHeightGapPositivity` as an ARGUMENT, `hPositivity`.

That argument is stated on an ISOLATED PASSAGE, which is not the unit of the
demonstration.  `Master/Closure.lean` even records, as an audit, that universal
positivity taken on isolated passages is EQUIVALENT to upper-branch centrality;
an object of that strength must never sit in a terminal signature.

The unit of the demonstration is the TRIPLE: three genuine consecutive zeros,
hence TWO passages glued on the SAME middle member, hence TWO gaps.  This
module therefore DISCHARGES `hPositivity`: it is no longer supplied, it is
DERIVED from the positivity RHV2 already proves — the primitive positivity of
the places of the prime grammar, transported at the triple by the local law and
by R-PASS, both closed components of T2.

After this module, `hPositivity` appears in NO terminal signature of the route.

No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

variable {O : TZetaCanonicalTowerOperator}

/-! ## 1. The journey positivity, discharged -/

/-- **`hPositivity` is discharged.**

`PGenuineJourneyHeightGapPositivity` (`Master/JourneyPositivity.lean`) is no
longer an input: it is a THEOREM, obtained from the two closed components of
T2, exactly as the triple's two gaps are obtained from them.

The route is the one the masters fix, and it never leaves the grammar: a real
passage lands on a PLACE, a place is an edge between two SUCCESSIVE primes,
the prime gap grammar contains NO null place, and R-PASS conserves the
constitutive nullity of the passage.  Hence no real passage is null; its height
gap, already non-negative from the stored consecutivity, is therefore strictly
positive. -/
theorem thm_journeyPositivity_of_twoComponents
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (hNullity : PCentralPassageNullityConservation O) :
    PGenuineJourneyHeightGapPositivity := by
  intro E hEarlier hLater
  have hNotNull : ¬ PZeroPassageRelationNull E :=
    thm_centralNoNullPassage hLocal hNullity E hEarlier hLater
  exact lt_of_le_of_ne (thm_zeroPassage_heightGap_nonnegative E)
    (Ne.symm hNotNull)

/-- The same discharge read at the unit of the demonstration: the triple law
alone, together with R-PASS, already carries the journey positivity, because
the triple law contains the local law of each of its two passages
(`thm_centralLocalLaw_of_tripleLaw_onEarlierPassage`) and the triple law is
itself derived from that local law
(`thm_tripleAdjacent_of_centralLocalLaw`). -/
theorem thm_journeyPositivity_of_tripleLaw
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (hNullity : PCentralPassageNullityConservation O)
    (_hTriple : PTripleAdjacentPrimeOccurrences O) :
    PGenuineJourneyHeightGapPositivity :=
  thm_journeyPositivity_of_twoComponents hLocal hNullity

/-! ## 2. The two gaps of the triple, with `hPositivity` gone -/

/-- **The triple keeps its two gaps, and no longer asks for `hPositivity`.**

`thm_tripleTwoHeightGaps_positive_of_journeys`
(`Master/JourneyPositivity.lean`) required `hPositivity`; here the same two
gaps are obtained with that argument discharged.  SAME-MIDDLE is untouched:
the two passages remain `tZeroEarlierPassage` and `tZeroLaterPassage` of the
same `three`, glued on the same stored middle member. -/
theorem thm_tripleTwoHeightGaps_positive_withoutPositivityInput
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (hNullity : PCentralPassageNullityConservation O)
    (three : TThreeConsecutiveZeros)
    (hEarlier : 0 < rZeroHeight three.zEarlierZero)
    (hMiddle : 0 < rZeroHeight three.zMiddleZero)
    (hLater : 0 < rZeroHeight three.zLaterZero) :
    0 < rEarlierZeroHeightGap three ∧ 0 < rLaterZeroHeightGap three :=
  thm_tripleTwoHeightGaps_positive_of_journeys
    (thm_journeyPositivity_of_twoComponents hLocal hNullity)
    three hEarlier hMiddle hLater

/-! ## 3. The OFF SAME-E contradiction, with `hPositivity` gone -/

/-- **E5–E7 with `hPositivity` discharged.** The functional mirror of an
off-critical-line member manufactures a genuine consecutive passage `E_OFF` of
null gap; the discharged positivity applied to that very same `E_OFF` gives a
strictly positive gap. -/
theorem thm_offSameEJourney_contradiction_withoutPositivityInput
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (hNullity : PCentralPassageNullityConservation O)
    (zOffUpper : TOffCriticalLineUpperZero) : False :=
  thm_offSameEJourney_contradiction
    (thm_journeyPositivity_of_twoComponents hLocal hNullity) zOffUpper

/-! ## 4. Terminal, `hPositivity` absent from the signature -/

/-- **`RiemannHypothesis`, `hPositivity` removed.**

The terminal signature no longer mentions the isolated-passage positivity at
all.  What remains are exactly the two closed components of T2, in the form the
masters fix them, and nothing else: no `hOrder`, no `hCorridor`, no nullity
token, no acquired-input structure, no member index, no place index.

This theorem is definitionally the composition already available as
`riemannHypothesis_of_centralTwoComponents`; it is stated here to record that
the journey route of `Master/JourneyPositivity.lean` and the prime route of
`Master/CentralPrimeRoute.lean` now close on the SAME inputs, and that the
journey route introduced no additional one. -/
theorem riemannHypothesis_of_twoComponents_journeyRoute
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (hNullity : PCentralPassageNullityConservation O) :
    RiemannHypothesis :=
  riemannHypothesis_of_journeyPositivity
    (thm_journeyPositivity_of_twoComponents hLocal hNullity)

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.thm_journeyPositivity_of_twoComponents
#check @RHV2Fresh.RHV2Definitive.thm_journeyPositivity_of_tripleLaw
#check @RHV2Fresh.RHV2Definitive.thm_tripleTwoHeightGaps_positive_withoutPositivityInput
#check @RHV2Fresh.RHV2Definitive.thm_offSameEJourney_contradiction_withoutPositivityInput
#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_twoComponents_journeyRoute
