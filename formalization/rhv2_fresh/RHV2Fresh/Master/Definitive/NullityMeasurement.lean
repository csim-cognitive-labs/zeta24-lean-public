/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.LocalSuccession

/-!
# RHV2 Definitive — the nullity conservation, measured exactly

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

`LocalSuccession.lean` reduced the §34 correspondence's acquired surface to
exactly one remaining entry: `nullity`, written out here in every statement
as the literal type already fixed by `Correspondence.lean`'s `nullity`
field — never as a new `Prop`, structure, or field. This file measures that
one remaining entry exactly, the same way `LocalSuccession.lean` Part 3
measured the collision route's `PSameHeightSameCentralPrime`.

## What is proved here

* (1) `thm_noGenuinePassageIsNull_of_riemannHypothesis` /
  `thm_nullityConservation_of_riemannHypothesis` — under `RiemannHypothesis`,
  every genuine consecutive passage with both endpoints of positive height is
  in fact never null (two distinct upper members at the same height would
  force equal radial position `1/2` and hence, by
  `thm_zeroMember_eq_of_height_eq_and_radialPosition_eq`, equal complex
  support, contradicting `thm_zeroPassage_members_distinct`); nullity
  conservation therefore holds VACUOUSLY under `RiemannHypothesis`.
* (2) `thm_riemannHypothesis_of_localSuccession_and_nullity` — the local
  succession of `LocalSuccession.lean` Part 1 together with nullity
  conservation gives back `RiemannHypothesis`, by composing
  `thm_correspondence_of_localSuccession`, `thm_C12_allUpperCentral`
  (`RiemannHypothesis.lean`) and
  `riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine`
  (`Master/Universalization.lean`).
* (3) `thm_nullityConservation_iff_riemannHypothesis` — given the local
  succession, nullity conservation is logically EQUIVALENT to
  `RiemannHypothesis` itself.
* (4) `thm_nullityConservation_of_sameHeightSameCentralPrime` — the §34
  route's remaining entry and the collision route's remaining entry
  (`PSameHeightSameCentralPrime`, `CollisionRoute.lean`) bear on the exact
  same object: nullity conservation is nothing but
  `PSameHeightSameCentralPrime` restricted to the two endpoints of a
  consecutive passage.

## (3) is a MEASUREMENT, not progress toward RH

Given the local per-passage succession, the §34 route's single remaining
decisive entry — nullity conservation — is logically EQUIVALENT to
`RiemannHypothesis`. It is not a weaker, more upstream, or more tractable
target, and it must never be used as a terminal premise or reported as an
advance on RH.

Per `docs/RHV2_STRATEGIE_LEAN.md` this does NOT make the route circular and does NOT
refute anything in the masters: a theorem may imply `RiemannHypothesis` and
still be a valid intermediate result **provided it is derived from strictly
upstream mathematics**. `thm_riemannHypothesis_of_localSuccession_and_nullity`
is exactly such a derivation — it takes `hNullity` as a hypothesis, it never
manufactures one. What is forbidden, and what this file does not do, is using
`hNullity` as an assumed axiom-like premise and reporting the resulting
`RiemannHypothesis` term as an unconditional theorem: no instance of
`hNullity`'s type is produced or asserted anywhere in this development, and
`RiemannHypothesis.lean`'s `TRHV2AcquiredInput` remains uninhabited.

## (4) shows the two routes do not offer two independent chances

`PSameHeightSameCentralPrime` (`CollisionRoute.lean`, E60 §3) is a universally
quantified statement over *every* pair of upper members at the same height.
Nullity conservation is the special case of that same statement restricted to
pairs that are the two endpoints of one genuine consecutive `TZeroPassage`.
So `thm_nullityConservation_of_sameHeightSameCentralPrime` is not a new
coincidence: the §34 route's remaining entry is a strictly weaker (pointwise
implied) instance of the collision route's remaining entry, on the same
canonical zeta/Tower output. Discharging one does not leave the other as a
separate, independent target; they are two views of one acquired fact.

`RIEMANN_HYPOTHESIS_PROVED = false`. No `sorry`, no `admit`, no new `axiom`,
no new `def ... : Prop`, no new structure, no new field.
-/

namespace RHV2Fresh

namespace RHV2Definitive

variable {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}

/-! ## (1) Under `RiemannHypothesis`, no genuine passage is null -/

/-- **No genuine consecutive passage is relationally null, under
`RiemannHypothesis`.** Both endpoints of `E` would be forced to radial
position `1/2` by
`allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis`; a null
passage has equal height by
`thm_zeroPassage_heightGap_zero_iff_sameHeight`; equal height and equal
radial position identify the two endpoints' complex support
(`thm_zeroMember_eq_of_height_eq_and_radialPosition_eq`), contradicting
`thm_zeroPassage_members_distinct`. -/
theorem thm_noGenuinePassageIsNull_of_riemannHypothesis
    (hRH : RiemannHypothesis) (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ¬ PZeroPassageRelationNull E := by
  intro hNull
  refine thm_zeroPassage_members_distinct E
    (thm_zeroMember_eq_of_height_eq_and_radialPosition_eq
      ((thm_zeroPassage_heightGap_zero_iff_sameHeight E).mp hNull) ?_)
  exact (allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis hRH
      (tUpperPassageEarlier E hEarlier)).trans
    (allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis hRH
      (tUpperPassageLater E hLater)).symm

/-- **Nullity conservation, under `RiemannHypothesis`: vacuously true.**
Exactly the literal `nullity` field type of `Correspondence.lean`. Since
`thm_noGenuinePassageIsNull_of_riemannHypothesis` shows the hypothesis
`PZeroPassageRelationNull E` is itself false under `RiemannHypothesis`, the
implication holds vacuously — this is the backward direction of
`thm_nullityConservation_iff_riemannHypothesis` below. -/
theorem thm_nullityConservation_of_riemannHypothesis
    (hRH : RiemannHypothesis) :
    ∀ (E : TZeroPassage)
      (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
      PZeroPassageRelationNull E →
        fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) =
          fnCentralPrime O hT1 (tUpperPassageLater E hLater) := by
  intro E hEarlier hLater hNull
  exact absurd hNull
    (thm_noGenuinePassageIsNull_of_riemannHypothesis hRH E hEarlier hLater)

/-! ## (2)–(3) The measurement -/

/-- **Local succession plus nullity conservation give `RiemannHypothesis`.**
Composes `thm_correspondence_of_localSuccession` (`LocalSuccession.lean`),
`thm_C12_allUpperCentral` (`RiemannHypothesis.lean`) and
`riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine`
(`Master/Universalization.lean`). This is a genuine derivation FROM the two
hypotheses, never a manufacture of either: no instance of `hNullity`'s type
is produced anywhere in this development. -/
theorem thm_riemannHypothesis_of_localSuccession_and_nullity
    (hLocal : ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        ∃ r : ℕ,
          fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) = fnPrimeAtRank r ∧
            fnCentralPrime O hT1 (tUpperPassageLater E hLater) = fnPrimeSuccessor r)
    (hNullity : ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        PZeroPassageRelationNull E →
          fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) =
            fnCentralPrime O hT1 (tUpperPassageLater E hLater)) :
    RiemannHypothesis :=
  riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
    (thm_C12_allUpperCentral (thm_correspondence_of_localSuccession hLocal hNullity))

/-- **The §34 route's remaining entry, exactly measured.**

Given the local per-passage succession, nullity conservation is logically
EQUIVALENT to `RiemannHypothesis`. Forward:
`thm_riemannHypothesis_of_localSuccession_and_nullity`. Backward:
`thm_nullityConservation_of_riemannHypothesis`.

**This is a MEASUREMENT, not progress toward RH.** It states exactly that,
given `hLocal`, the §34 route's single remaining decisive entry is not a
weaker, more upstream, or more tractable target than `RiemannHypothesis`
itself. Per `docs/RHV2_STRATEGIE_LEAN.md` this does not refute or weaken any master
statement, and it does not make the route circular: it forbids only using
`hNullity` as an assumed premise and reporting the result as an advance.
`RIEMANN_HYPOTHESIS_PROVED = false`; no instance of `hLocal` or `hNullity`'s
type is produced anywhere in this development. -/
theorem thm_nullityConservation_iff_riemannHypothesis
    (hLocal : ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        ∃ r : ℕ,
          fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) = fnPrimeAtRank r ∧
            fnCentralPrime O hT1 (tUpperPassageLater E hLater) = fnPrimeSuccessor r) :
    (∀ (E : TZeroPassage)
      (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
      PZeroPassageRelationNull E →
        fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) =
          fnCentralPrime O hT1 (tUpperPassageLater E hLater)) ↔
      RiemannHypothesis :=
  ⟨thm_riemannHypothesis_of_localSuccession_and_nullity hLocal,
    thm_nullityConservation_of_riemannHypothesis⟩

/-! ## (4) The two routes meet on the same object -/

/-- **Nullity conservation is a restriction of `PSameHeightSameCentralPrime`
to consecutive passages.** A null passage's two endpoints have equal height
(`thm_zeroPassage_heightGap_zero_iff_sameHeight`); `hSameHeight` applies
directly to those two endpoint members. This shows the §34 route's remaining
entry and the collision route's remaining entry
(`PSameHeightSameCentralPrime`, `CollisionRoute.lean`, E60 §3) bear on the
SAME object: the two routes do not offer two independent chances at closing
the terminal proof. -/
theorem thm_nullityConservation_of_sameHeightSameCentralPrime
    (hSameHeight : PSameHeightSameCentralPrime O hT1) :
    ∀ (E : TZeroPassage)
      (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
      PZeroPassageRelationNull E →
        fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) =
          fnCentralPrime O hT1 (tUpperPassageLater E hLater) := by
  intro E hEarlier hLater hNull
  exact hSameHeight (tUpperPassageEarlier E hEarlier) (tUpperPassageLater E hLater)
    ((thm_zeroPassage_heightGap_zero_iff_sameHeight E).mp hNull)

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.thm_noGenuinePassageIsNull_of_riemannHypothesis
#check @RHV2Fresh.RHV2Definitive.thm_nullityConservation_of_riemannHypothesis
#check @RHV2Fresh.RHV2Definitive.thm_riemannHypothesis_of_localSuccession_and_nullity
#check @RHV2Fresh.RHV2Definitive.thm_nullityConservation_iff_riemannHypothesis
#check @RHV2Fresh.RHV2Definitive.thm_nullityConservation_of_sameHeightSameCentralPrime
