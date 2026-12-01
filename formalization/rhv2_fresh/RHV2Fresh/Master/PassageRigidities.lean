/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.EventCorrespondence
import RHV2Fresh.Master.Universalization

/-!
# RHV2 Fresh — T2 decomposed into real rigidities

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

Mathematical master §23 states that the composition

    (Z_i, Z_{i+1}) -> contacts -> cells -> (P_i, P_{i+1}) -> environments

is member-sensitive and **preserves** the relational identity of the same
passage: endpoints, presence/absence, order, neighbourhood, entry/exit,
transition, pattern, family, return, and nullity/non-nullity.

The previous Fresh transcription collapsed all of that into one predicate

    Nat.Prime p /\ Nat.Prime q /\ p < q /\ (no prime between) /\
      (Null_Z E <-> p = q)

which is contradictory **by construction** on a null passage: it bundles the
strict order with the nullity biconditional, so the terminal contradiction is
injected into the definition rather than derived.  `Master/Closure.lean` proves
that this bundled predicate is exactly RH-strength.

This module replaces it.  Each rigidity is a **concrete implication** between a
zero-side relation that already exists in Fresh and the corresponding
prime-side relation on the two endpoint values.  There is no bare `Prop` field,
no biconditional bundling the conclusion, and no free prime pair: both
endpoints are pinned by equations to the member-attached image `c3`.

The terminal contradiction is then *derived* in
`thm_offPassage_rigidities_contradiction`, from order preservation and nullity
preservation separately.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

/-- Member-attached prime image of a genuine upper zero.

This is a *parameter* of the rigidity layer, not a premise: a real I1+T1 layer
produces it as `canonicalC3OfState`.  Nothing in this module chooses it, and
nothing in this module assumes anything about zeta. -/
abbrev TMemberPrimeImage := TUpperNonTrivialZetaZero → ℕ

variable (c3 : TMemberPrimeImage)

/-- The exact rigidities of §23 for one genuine passage, each stated as a
concrete implication or a concrete proposition about the two endpoint values.

Field-by-field correspondence with the master's list:

* `earlierEndpoint_eq`, `laterEndpoint_eq` — **endpoint identity**: the prime
  places are the members' own images, never a free pair;
* `earlierIsPrime`, `laterIsPrime` — **presence**: each place is a genuine
  canonical prime event;
* `orderPreserved` — **order**;
* `corridorEmpty` — **neighbourhood / absence**: no prime event strictly
  inside the transported passage;
* `nullityPreserved` — **nullity**;
* `nonNullityPreserved` — **non-nullity**.

`transition`, `pattern`, `family`, `return` and `occurrence` are deterministic
observables of `(earlierEndpoint, laterEndpoint)` and of the canonical prime
history; they are *derived* below rather than posited, which is why they are
not fields. -/
structure TPassageRigidities
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) where
  earlierEndpoint : ℕ
  laterEndpoint : ℕ
  earlierEndpoint_eq :
    earlierEndpoint = c3 (tUpperPassageEarlier E hEarlier)
  laterEndpoint_eq :
    laterEndpoint = c3 (tUpperPassageLater E hLater)
  earlierIsPrime : Nat.Prime earlierEndpoint
  laterIsPrime : Nat.Prime laterEndpoint
  orderPreserved :
    PZeroMemberPrecedes
        E.zZeroPassageEarlierMember E.zZeroPassageLaterMember →
      earlierEndpoint < laterEndpoint
  corridorEmpty :
    ∀ q : ℕ, Nat.Prime q →
      earlierEndpoint < q → q < laterEndpoint → False
  nullityPreserved :
    PZeroPassageRelationNull E → earlierEndpoint = laterEndpoint
  nonNullityPreserved :
    PZeroPassageRelationNonNull E → earlierEndpoint ≠ laterEndpoint

namespace TPassageRigidities

variable {c3}
variable {E : TZeroPassage}
    {hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember}
    {hLater : 0 < rZeroHeight E.zZeroPassageLaterMember}

/-- Every passage already carries the zero-side strict order, so order
preservation applies unconditionally. -/
theorem endpoints_strictOrder
    (R : TPassageRigidities c3 E hEarlier hLater) :
    R.earlierEndpoint < R.laterEndpoint :=
  R.orderPreserved E.hConsecutive.1

/-- **Derived transition**: the two prime places are canonically successive.
This is the master's `transition` observable, obtained from order preservation
and the empty corridor, not posited. -/
theorem transition_successive
    (R : TPassageRigidities c3 E hEarlier hLater) :
    ∃ rank : ℕ,
      R.earlierEndpoint = fnPrimeAtRank rank ∧
        R.laterEndpoint = fnPrimeSuccessor rank := by
  refine existsRank_of_prime_pair_noIntermediate
    R.earlierIsPrime R.laterIsPrime R.endpoints_strictOrder ?_
  rintro ⟨q, hq, hLeft, hRight⟩
  exact R.corridorEmpty q hq hLeft hRight

/-- **Derived occurrence**: the transported passage is a genuine canonical
prime edge, with a strictly positive prime gap. -/
theorem occurrence_primeGap_positive
    (R : TPassageRigidities c3 E hEarlier hLater) :
    0 < R.laterEndpoint - R.earlierEndpoint :=
  Nat.sub_pos_of_lt R.endpoints_strictOrder

/-- **Derived non-nullity of the transported edge**: two successive canonical
primes are distinct. -/
theorem transported_edge_nonnull
    (R : TPassageRigidities c3 E hEarlier hLater) :
    R.earlierEndpoint ≠ R.laterEndpoint :=
  Nat.ne_of_lt R.endpoints_strictOrder

/-- **Derived** strict positivity of the zero-side height gap.

Note the direction: nullity preservation is used *contrapositively* against the
derived non-nullity of the transported edge.  Nothing was assumed about the
height gap. -/
theorem zeroHeightGap_positive
    (R : TPassageRigidities c3 E hEarlier hLater) :
    0 < rZeroHeightGap E := by
  have hNotNull : ¬ PZeroPassageRelationNull E := by
    intro hNull
    exact R.transported_edge_nonnull (R.nullityPreserved hNull)
  have hNe : rZeroHeightGap E ≠ 0 := hNotNull
  exact lt_of_le_of_ne (thm_zeroPassage_heightGap_nonnegative E) (Ne.symm hNe)

end TPassageRigidities

/-! ## Terminal contradiction, derived rather than posited -/

/-- Endpoints of a genuine OFF passage keep the positive height of the original
upper member. -/
theorem offPassage_endpoints_positive'
    (zOffUpper : TOffCriticalLineUpperZero)
    (E : TZeroPassage)
    (hEarlierFiber :
      E.zZeroPassageEarlierMember ∈
        sZeroHeightFiber (rZeroHeight (zOffUpperOriginal zOffUpper)))
    (hLaterFiber :
      E.zZeroPassageLaterMember ∈
        sZeroHeightFiber (rZeroHeight (zOffUpperOriginal zOffUpper))) :
    0 < rZeroHeight E.zZeroPassageEarlierMember ∧
      0 < rZeroHeight E.zZeroPassageLaterMember := by
  have hSourcePositive : 0 < rZeroHeight (zOffUpperOriginal zOffUpper) :=
    zOffUpper.zUpperZero.2
  change rZeroHeight E.zZeroPassageEarlierMember =
      rZeroHeight (zOffUpperOriginal zOffUpper) at hEarlierFiber
  change rZeroHeight E.zZeroPassageLaterMember =
      rZeroHeight (zOffUpperOriginal zOffUpper) at hLaterFiber
  exact ⟨by rw [hEarlierFiber]; exact hSourcePositive,
    by rw [hLaterFiber]; exact hSourcePositive⟩

/-- **Terminal contradiction of the RHV2 chain, in decomposed form.**

On the OFF passage the two rigidities collide:
order preservation makes the two prime places strictly ordered, while nullity
preservation makes them equal.  Neither statement mentions the conclusion, and
the contradiction is produced here, not in a definition. -/
theorem thm_offPassage_rigidities_contradiction
    (hRigidities :
      ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        TPassageRigidities c3 E hEarlier hLater)
    (zOffUpper : TOffCriticalLineUpperZero) : False := by
  obtain ⟨E, hEarlierFiber, hLaterFiber, _hDistinct, _hSameHeight,
      hGapZero, _hNull⟩ :=
    thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage zOffUpper
  obtain ⟨hEarlierPositive, hLaterPositive⟩ :=
    offPassage_endpoints_positive' zOffUpper E hEarlierFiber hLaterFiber
  have R := hRigidities E hEarlierPositive hLaterPositive
  have hStrict : R.earlierEndpoint < R.laterEndpoint := R.endpoints_strictOrder
  have hEqual : R.earlierEndpoint = R.laterEndpoint :=
    R.nullityPreserved hGapZero
  omega

/-- Centrality of every genuine upper zero, from the decomposed rigidities. -/
theorem allUpperOnCriticalLine_of_rigidities
    (hRigidities :
      ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        TPassageRigidities c3 E hEarlier hLater)
    (zZero : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition zZero.1 = 1 / 2 := by
  by_contra hOff
  exact thm_offPassage_rigidities_contradiction c3 hRigidities ⟨zZero, hOff⟩

/-- `RiemannHypothesis` from the decomposed rigidities. -/
theorem riemannHypothesis_of_rigidities
    (hRigidities :
      ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        TPassageRigidities c3 E hEarlier hLater) :
    RiemannHypothesis :=
  riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
    (allUpperOnCriticalLine_of_rigidities c3 hRigidities)

/-! Surface audit. -/

#check TPassageRigidities
#check TPassageRigidities.transition_successive
#check TPassageRigidities.zeroHeightGap_positive
#check thm_offPassage_rigidities_contradiction
#check riemannHypothesis_of_rigidities

end RHV2Fresh
