/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.TerminalFromTwoComponents

/-!
# The terminal route carried by the centrality law alone

## Why this module exists

`Master/LocalLawAndCentrality.lean` and `Master/TerminalFromTwoComponents.lean`
state the two components of T2 through `fnCentralPrime O hT1`, which is
`O.c3 hT1 z` and therefore depends on `O.PCanonicalT1` — that is, on
`PCanonicalTerminalPrimeCountOne`, the reading "the terminal cell contains
exactly ONE prime".

That reading is RETIRED by the masters.  The law of the project is CENTRALITY:
the two contacts cut an ALGEBRAIC INTERVAL on the algebraic axis; that interval
carries an ORDERED set of found numbers, IN GENERAL SEVERAL of them; and the
canonical prime of the member is the one AT THE CENTRE of that ordered set,
whose rank the von Mangoldt/Chebyshev counting confirms from the ranks at the
two edges.  The case of a singleton found set is a particular case and was
never the general law.

A terminal route parameterised by `hT1` is therefore NOT faithful, whatever it
proves.  This module rewrites the route on the centrality law.

## What the rewrite buys

Under centrality the canonical prime is a FUNCTION of the member's own cell —
`cellCentralPrime (O.cell z)` — and needs no hypothesis at all.  So the retired
law disappears from every signature below: `fnCanonicalCentralPrime` takes no
proof argument, and neither do the two components, nor the terminal theorem.

The logical shape is unchanged, because the shape is the master's and is not
ours to change:

* the LOCAL LAW sends every real passage onto a PLACE of the unique prime
  history, a place being an edge between two successive primes;
* R-PASS conserves the constitutive attributes of the passage, nullity
  included;
* the prime gap grammar contains NO null place, primitively;
* hence no real passage is null;
* hence the functional mirror of an off-critical-line zero cannot exist;
* hence `RiemannHypothesis`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-- The canonical prime of a member, read by the CENTRALITY law: the prime at
the centre of the ordered set of found numbers of the member's own algebraic
interval.

It takes NO proof argument.  This is the exact gain of the correct law over the
retired one: `O.c3 hT1 z` needed `hT1` because it was extracted from a
uniqueness statement, whereas the central prime is simply read off the cell. -/
noncomputable def fnCanonicalCentralPrime
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) : ℕ :=
  cellCentralPrime (O.cell z)

/-- **The local law of the transport, on the centrality reading.**

Every real passage is transported onto a PLACE of the unique prime history:
the earlier member's central prime is the prime of some rank `r`, and the later
member's central prime is the prime of rank `r + 1`.  A place is an edge
between two SUCCESSIVE primes, and it is that placeness which later forces the
two endpoints apart.  It must never be weakened to a bare pair of primes
without it. -/
def PCentralLocalLawPassageIsPlace (O : TZetaCanonicalTowerOperator) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    ∃ r : ℕ,
      fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) =
          fnPrimeAtRank r ∧
        fnCanonicalCentralPrime O (tUpperPassageLater E hLater) =
          fnPrimeSuccessor r

/-- **R-PASS, on the centrality reading.**

Nullity is a CONSTITUTIVE attribute of the passage, not a property added
downstream, so a null passage is transported onto a null relation: the two
central primes coincide. -/
def PCentralPassageNullityConservation
    (O : TZetaCanonicalTowerOperator) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    PZeroPassageRelationNull E →
      fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) =
        fnCanonicalCentralPrime O (tUpperPassageLater E hLater)

variable {O : TZetaCanonicalTowerOperator}

/-- **The separation of the endpoints, DERIVED from the local law.**

Never a hypothesis, never an open obligation.  It comes from the local law
upstream, and neither from the empty corridor nor from the injectivity of the
attachment, both of which sit downstream. -/
theorem thm_centralEndpointsDistinct_of_localLaw
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) ≠
      fnCanonicalCentralPrime O (tUpperPassageLater E hLater) := by
  obtain ⟨r, hEarlierEq, hLaterEq⟩ := hLocal E hEarlier hLater
  rw [hEarlierEq, hLaterEq]
  exact Nat.ne_of_lt (thm_primeAtRank_lt_successor r)

/-- **The local law alone gives no null place, on the centrality reading.**

The natural-number gap between the two central primes of a passage's own
endpoints, under the local law alone, is strictly positive: the grammar of
prime gaps that the local law transports onto never contains a null place.
This is the exact, `hT1`-free counterpart of the retired
`thm_localLaw_gives_no_null_place` (`Master/LocalLawAndCentrality.lean`,
removed there as a fidelity correction). -/
theorem thm_centralLocalLaw_gives_no_null_place
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    0 < fnCanonicalCentralPrime O (tUpperPassageLater E hLater) -
          fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) := by
  obtain ⟨r, hEarlierEq, hLaterEq⟩ := hLocal E hEarlier hLater
  rw [hEarlierEq, hLaterEq]
  exact Nat.sub_pos_of_lt (thm_primeAtRank_lt_successor r)

/-- **No real passage is null, under the two components.**

R-PASS would make the two central primes equal; the local law makes them
distinct.  This is the terminal contradiction of the master: the grammar of
prime gaps contains no null place, so no relationally null passage can be
transported onto one. -/
theorem thm_centralNoNullPassage
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (hNullity : PCentralPassageNullityConservation O)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ¬ PZeroPassageRelationNull E := fun hNull =>
  thm_centralEndpointsDistinct_of_localLaw hLocal E hEarlier hLater
    (hNullity E hEarlier hLater hNull)

/-- **No off-critical-line member exists, under the two components.**

The functional mirror of an OFF member manufactures a genuine globally
consecutive passage at exactly the same height, hence a relationally null one;
`thm_centralNoNullPassage` refutes it. -/
theorem thm_centralOffCriticalLineZero_impossible
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (hNullity : PCentralPassageNullityConservation O)
    (zOffUpper : TOffCriticalLineUpperZero) : False := by
  obtain ⟨tPassage, hEarlierFiber, hLaterFiber, _hDistinct, _hSameHeight,
      _hGapZero, hNullPassage⟩ :=
    thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage zOffUpper
  have hOriginalHeightPos : 0 < rZeroHeight (zOffUpperOriginal zOffUpper) :=
    thm_towerHeight_positive zOffUpper.zUpperZero
  have hEarlierPos : 0 < rZeroHeight tPassage.zZeroPassageEarlierMember := by
    rw [show rZeroHeight tPassage.zZeroPassageEarlierMember =
      rZeroHeight (zOffUpperOriginal zOffUpper) from hEarlierFiber]
    exact hOriginalHeightPos
  have hLaterPos : 0 < rZeroHeight tPassage.zZeroPassageLaterMember := by
    rw [show rZeroHeight tPassage.zZeroPassageLaterMember =
      rZeroHeight (zOffUpperOriginal zOffUpper) from hLaterFiber]
    exact hOriginalHeightPos
  exact thm_centralNoNullPassage hLocal hNullity tPassage hEarlierPos hLaterPos
    hNullPassage

/-- **`RiemannHypothesis`, carried by the centrality law alone.**

The faithful terminal statement of the RHV2 route: the retired reading
"exactly one prime in the cell" appears nowhere in this signature, neither
directly nor through `O.c3`.

**Exact remaining measure.**  This is not a premise-free `RiemannHypothesis`.
What separates it from one is precisely, and only, the production of the two
components as unconditional theorems on an inhabited canonical operator.  That
requirement is kept visible in the signature and is never hidden inside a
structure field. -/
theorem riemannHypothesis_of_centralTwoComponents
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (hNullity : PCentralPassageNullityConservation O) :
    RiemannHypothesis := by
  by_contra hNot
  obtain ⟨zOff⟩ := thm_nonempty_offUpperZero_iff_not_riemannHypothesis.mpr hNot
  exact thm_centralOffCriticalLineZero_impossible hLocal hNullity zOff

end RHV2Definitive

end RHV2Fresh
