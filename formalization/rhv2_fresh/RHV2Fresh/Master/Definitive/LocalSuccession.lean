/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.CollisionRoute

/-!
# RHV2 Definitive — Local succession, and the exact measure of the collision route

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

## Part 1 — the correspondence from the strictly local per-passage succession

`Correspondence.lean` fixes `TMemberSensitiveCorrespondence` as **one**
structure with three fields `order`, `corridor`, `nullity`, and
`CorrespondenceProduction.lean` already showed how to *produce* `order` and
`corridor` from the single global provenance bridge
`PCanonicalPlaceIsMemberIndex` (M9-PROV, master §71).  That bridge is a
statement about **every** upper member's own zero-side index.  The §34
semantic demonstration, read literally, never needs anything that global: it
needs, for the **one** genuine passage under discussion, that the earlier
endpoint's central prime sits at *some* canonical rank and the later
endpoint's central prime is *that rank's* successor.  This is exactly the
type of `thm_C6_successive` in `Succession.lean` — so it is not a new
`Prop`, it is the literal statement of an already-proved theorem, used here
as a hypothesis instead of a conclusion.

`thm_correspondence_of_localSuccession` below builds the whole
`TMemberSensitiveCorrespondence` structure from that strictly local
succession hypothesis alone (plus the untouched `nullity` conservation): the
acquired surface of the structure goes from three independent fields to
`order`/`corridor` — now DERIVED, no longer independently acquired — and a
single remaining decisive entry, `nullity`.  This is a 3→2 reduction of what
must still be acquired to build the correspondence: `order` and `corridor`
are no longer separate acquisitions, they are consequences of the local
succession hypothesis via `thm_primeAtRank_lt_successor` and
`thm_noPrimeStrictlyBetweenSuccessivePrimes`, exactly as `thm_C6_successive`
already establishes them from the whole correspondence in the converse
direction.  The nullity conservation remains untouched: it is, and remains,
the only remaining decisive entry of the §34 route.

## Part 2 — `placeIndex` implies the local statement

`thm_localSuccession_of_placeIndex` shows the global bridge
`PCanonicalPlaceIsMemberIndex` implies the strictly local succession
hypothesis of Part 1, pointwise, on every passage.  So one honest upstream
producer (`placeIndex`, together with `CanonicalZeroIndex.lean`'s zero-side
transport law) already discharges the local hypothesis, and the local
hypothesis suffices for the local theorems considered here.

**CORRECTION (Tour 7).** An earlier version of this comment called the local
statement *strictly weaker* than `placeIndex`.  That qualification is
withdrawn:

```text
VALIDE     : placeIndex implies the local succession;
             the local succession suffices for the theorems below.
NON PROUVE : the local succession is strictly weaker than placeIndex.
```

Absence of a converse is not a proof of strict weakness, and none is claimed
below.

## Part 3 — the honest measure of the collision route (diagnostic only)

`CollisionRoute.lean` isolates `PSameHeightSameCentralPrime` (E60 §3) as the
one remaining acquired input of the *auxiliary* collision route, on top of
`placeIndex`.  Part 3 measures that remaining input exactly:

```text
thm_sameHeightSameCentralPrime_of_riemannHypothesis :
    RiemannHypothesis  ->  PSameHeightSameCentralPrime O hT1
thm_sameHeightSameCentralPrime_iff_riemannHypothesis (given placeIndex) :
    PSameHeightSameCentralPrime O hT1  <->  RiemannHypothesis
```

**This is a DIAGNOSTIC, not progress toward RH.** Given `placeIndex`, the
collision route's one remaining acquired input,
`PSameHeightSameCentralPrime`, is logically EQUIVALENT to `RiemannHypothesis`
itself: it is not a weaker, more upstream, or more tractable target, and it
must never be used as a terminal premise or reported as an advance on RH.
The collision route is hereby classified AUXILIARY (as `CollisionRoute.lean`
already states) and this file records exactly why: its non-`placeIndex`
acquired content has full RH strength. The terminal route of record remains
exactly the master §34 two-zero-passage demonstration, per `docs/RHV2_STRATEGIE_LEAN.md`;
`riemannHypothesis_of_acquiredInput`
(`Master/Definitive/RiemannHypothesis.lean`) is untouched by this file.

`RIEMANN_HYPOTHESIS_PROVED = false`. No `sorry`, no `admit`, no new `axiom`,
no new `def ... : Prop`, no new structure, no new field.
-/

namespace RHV2Fresh

namespace RHV2Definitive

variable {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}

/-! ## Part 1 — correspondence from the strictly local per-passage succession -/

/-- **The correspondence, produced from the strictly local per-passage
succession.**

`hLocal` is not a new `Prop`: it is written out verbatim as the statement of
`thm_C6_successive` (`Succession.lean`), used here as a hypothesis instead of
a conclusion. It replaces the global anchoring hypothesis
`PCanonicalPlaceIsMemberIndex` by the strictly local per-passage succession
the semantic demonstration actually needs: `order` and `corridor` are
DERIVED here from `hLocal` via `thm_primeAtRank_lt_successor` and
`thm_noPrimeStrictlyBetweenSuccessivePrimes` — they are no longer
independent acquired facts, exactly dual to how `thm_C6_successive` derives
`hLocal`'s conclusion from the whole correspondence. `hNullity` is exactly
the `nullity` field already fixed by `Correspondence.lean`; it is threaded
through unchanged, and it remains the only remaining decisive entry of the
§34 route. -/
theorem thm_correspondence_of_localSuccession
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
    TMemberSensitiveCorrespondence O hT1 where
  order := by
    intro E hEarlier hLater
    obtain ⟨r, hEarlierEq, hLaterEq⟩ := hLocal E hEarlier hLater
    rw [hEarlierEq, hLaterEq]
    exact thm_primeAtRank_lt_successor r
  corridor := by
    intro E hEarlier hLater q hq hLeft hRight
    obtain ⟨r, hEarlierEq, hLaterEq⟩ := hLocal E hEarlier hLater
    rw [hEarlierEq] at hLeft
    rw [hLaterEq] at hRight
    exact thm_noPrimeStrictlyBetweenSuccessivePrimes r q hq hLeft hRight
  nullity := hNullity

/-! ## Part 2 — `placeIndex` implies the local statement -/

/-- **`placeIndex` implies the strictly local succession.**

Rewriting both endpoints' central primes by `thm_C5_centralPrime_eq_anchor
hPlace` turns them into the two canonical-anchor primes of the same passage,
identified by `fnCanonicalAnchorPrime`
(`Master/CanonicalZeroIndex.lean`); `thm_passage_canonicalAnchorPrime_successor`
gives exactly the successor relation at rank `nUpperZeroIndex` of the
earlier endpoint. This shows the global bridge `PCanonicalPlaceIsMemberIndex`
already implies, pointwise on every passage, the local hypothesis of Part 1.

**Tour 7 correction:** this direction alone does NOT establish that the local
hypothesis is *strictly weaker* than `placeIndex`. What is proved is exactly
`placeIndex -> hLocal`; no converse is proved, and absence of a converse is
not a proof of strict weakness. -/
theorem thm_localSuccession_of_placeIndex
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ∃ r : ℕ, fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) = fnPrimeAtRank r ∧
      fnCentralPrime O hT1 (tUpperPassageLater E hLater) = fnPrimeSuccessor r := by
  refine ⟨nUpperZeroIndex (tUpperPassageEarlier E hEarlier).1, ?_, ?_⟩
  · rw [thm_C5_centralPrime_eq_anchor hPlace, fnCanonicalAnchorPrime]
  · rw [thm_C5_centralPrime_eq_anchor hPlace]
    exact thm_passage_canonicalAnchorPrime_successor E hEarlier hLater

/-- Deux extrémités d'un vrai passage consécutif ont des C3 distincts.
    Aucun T2 global, aucune nullité, aucun corridor comme prémisse :
    seulement le placeIndex déjà construit. -/
theorem consecutive_to_distinct_C3_of_placeIndex
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) ≠
      fnCentralPrime O hT1 (tUpperPassageLater E hLater) := by
  obtain ⟨r, hEarlierPrime, hLaterPrime⟩ :=
    thm_localSuccession_of_placeIndex
      (O := O) (hT1 := hT1)
      hPlace E hEarlier hLater
  rw [hEarlierPrime, hLaterPrime]
  exact Nat.ne_of_lt (thm_primeAtRank_lt_successor r)

/-- Deux membres supérieurs distincts portent des C3 distincts dès que la
    provenance `placeIndex` est disponible. Cette forme s'applique aux deux
    extrémités exactes d'une chaîne sans les identifier aux extrémités d'une
    arête intermédiaire. -/
theorem distinctUpperMembers_to_distinct_C3_of_placeIndex
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (z₁ z₂ : TUpperNonTrivialZetaZero)
    (hDistinct : z₁ ≠ z₂) :
    fnCentralPrime O hT1 z₁ ≠ fnCentralPrime O hT1 z₂ := by
  intro hC3
  rw [thm_C5_centralPrime_eq_anchor hPlace,
    thm_C5_centralPrime_eq_anchor hPlace,
    fnCanonicalAnchorPrime, fnCanonicalAnchorPrime] at hC3
  have hIndex : nUpperZeroIndex z₁.1 = nUpperZeroIndex z₂.1 :=
    thm_canonicalPrimeSequence_injective hC3
  exact hDistinct (thm_upperZeroIndex_injective hIndex)

/-- Sous OFF, les deux extrémités exactes — le membre original et son miroir
    fonctionnel — portent des C3 distincts. Aucun passage extrait de la fibre
    n'est prétendu avoir exactement ces deux extrémités. -/
theorem offMirror_to_distinct_C3_of_placeIndex
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (zOff : TOffCriticalLineUpperZero) :
    let zOriginal : TUpperNonTrivialZetaZero := zOff.zUpperZero
    let zMirror : TUpperNonTrivialZetaZero :=
      ⟨zOffUpperMirror zOff,
        (thm_offCriticalLineUpperZero_hasDistinctSameHeightMirror zOff).2.2.2.2.1⟩
    fnCentralPrime O hT1 zOriginal ≠ fnCentralPrime O hT1 zMirror := by
  dsimp only
  apply distinctUpperMembers_to_distinct_C3_of_placeIndex hPlace
  intro hEqual
  have hUnderlying : zOffUpperOriginal zOff = zOffUpperMirror zOff :=
    congrArg Subtype.val hEqual
  exact (thm_offCriticalLineUpperZero_hasDistinctSameHeightMirror zOff).2.2.1
    hUnderlying

/-- **Réfutation formelle du raccord de cellule posé.** Sous T1 et la
    provenance `placeIndex`, aucun même premier ne peut appartenir aux deux
    cellules propres des deux extrémités exactes d'un couple miroir OFF.

    En effet T1 transformerait cette double incidence en égalité des C3,
    tandis que la provenance membre-sensible rend ces C3 distincts. Ce theorem
    ne suppose aucune conversion de nullité, aucune loi `sameHeight -> sameC3`
    et aucune hypothèse de Riemann. -/
theorem offMirror_no_common_prime_in_both_cells_of_placeIndex
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (zOff : TOffCriticalLineUpperZero)
    (q : ℕ) (hq : Nat.Prime q)
    (hqOriginalLeft :
      O.contactMinus zOff.zUpperZero < (q : ℝ))
    (hqOriginalRight :
      (q : ℝ) ≤ O.contactPlus zOff.zUpperZero)
    (hqMirrorLeft :
      O.contactMinus
          ⟨zOffUpperMirror zOff,
            (thm_offCriticalLineUpperZero_hasDistinctSameHeightMirror
              zOff).2.2.2.2.1⟩ < (q : ℝ))
    (hqMirrorRight :
      (q : ℝ) ≤ O.contactPlus
          ⟨zOffUpperMirror zOff,
            (thm_offCriticalLineUpperZero_hasDistinctSameHeightMirror
              zOff).2.2.2.2.1⟩) : False := by
  let zMirror : TUpperNonTrivialZetaZero :=
    ⟨zOffUpperMirror zOff,
      (thm_offCriticalLineUpperZero_hasDistinctSameHeightMirror
        zOff).2.2.2.2.1⟩
  have hSameC3 :
      fnCentralPrime O hT1 zOff.zUpperZero =
        fnCentralPrime O hT1 zMirror :=
    O.sameC3_of_common_prime_in_cells
      zOff.zUpperZero zMirror q hq
      hqOriginalLeft hqOriginalRight hqMirrorLeft hqMirrorRight
  exact (offMirror_to_distinct_C3_of_placeIndex hPlace zOff) hSameC3

/-! ## Part 3 — the honest measure of the collision route (diagnostic only) -/

/-- **`RiemannHypothesis` implies same-height same-central-prime.**

Two upper members at the same height are, under `RiemannHypothesis`, both
central (`allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis`,
`Master/Closure.lean`); equal radial position `1/2` together with the
hypothesised equal height identifies their complex support
(`thm_zeroMember_eq_of_height_eq_and_radialPosition_eq`,
`Zero/FiberOrder.lean`), hence the two members themselves
(`Subtype.ext`); `congrArg` then gives equal central primes. This is the
converse direction of `thm_sameHeightSameCentralPrime_iff_riemannHypothesis`
below, and it is what makes the forthcoming equivalence honest: the
"same-height" input is not merely sufficient for RH, it is also necessary. -/
theorem thm_sameHeightSameCentralPrime_of_riemannHypothesis
    (hRH : RiemannHypothesis) : PSameHeightSameCentralPrime O hT1 := by
  intro z₁ z₂ hHeight
  have hCentral₁ : rZeroRadialPosition z₁.1 = 1 / 2 :=
    allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis hRH z₁
  have hCentral₂ : rZeroRadialPosition z₂.1 = 1 / 2 :=
    allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis hRH z₂
  have hRadial : rZeroRadialPosition z₁.1 = rZeroRadialPosition z₂.1 :=
    hCentral₁.trans hCentral₂.symm
  have hMembersEq : z₁.1 = z₂.1 :=
    thm_zeroMember_eq_of_height_eq_and_radialPosition_eq hHeight hRadial
  exact congrArg (fnCentralPrime O hT1) (Subtype.ext hMembersEq)

/-- **The collision route's remaining input, exactly measured.**

Given `placeIndex`, `PSameHeightSameCentralPrime` is logically EQUIVALENT to
`RiemannHypothesis`. Forward direction: `thm_allUpperCentral_by_collision`
(`CollisionRoute.lean`) turns `placeIndex` and `sameHeight` into upper-branch
centrality, and `riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine`
(`Master/Universalization.lean`) transports that to Mathlib's
`RiemannHypothesis`. Backward direction:
`thm_sameHeightSameCentralPrime_of_riemannHypothesis` above.

**This is a DIAGNOSTIC, not progress toward RH.** It measures the collision
route exactly: its one remaining acquired input beyond `placeIndex` is not a
weaker or more upstream target than `RiemannHypothesis` itself, and it must
never be used as a terminal premise. The collision route is hereby
classified AUXILIARY. The terminal route of record remains exactly the
master §34 two-zero-passage demonstration, per `docs/RHV2_STRATEGIE_LEAN.md` -/
theorem thm_sameHeightSameCentralPrime_iff_riemannHypothesis
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1) :
    PSameHeightSameCentralPrime O hT1 ↔ RiemannHypothesis :=
  ⟨fun hSameHeight =>
      riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
        (thm_allUpperCentral_by_collision hPlace hSameHeight),
    thm_sameHeightSameCentralPrime_of_riemannHypothesis⟩

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.thm_correspondence_of_localSuccession
#check @RHV2Fresh.RHV2Definitive.thm_localSuccession_of_placeIndex
#check @RHV2Fresh.RHV2Definitive.consecutive_to_distinct_C3_of_placeIndex
#print axioms RHV2Fresh.RHV2Definitive.consecutive_to_distinct_C3_of_placeIndex
#check @RHV2Fresh.RHV2Definitive.distinctUpperMembers_to_distinct_C3_of_placeIndex
#print axioms RHV2Fresh.RHV2Definitive.distinctUpperMembers_to_distinct_C3_of_placeIndex
#check @RHV2Fresh.RHV2Definitive.offMirror_to_distinct_C3_of_placeIndex
#print axioms RHV2Fresh.RHV2Definitive.offMirror_to_distinct_C3_of_placeIndex
#check @RHV2Fresh.RHV2Definitive.offMirror_no_common_prime_in_both_cells_of_placeIndex
#print axioms RHV2Fresh.RHV2Definitive.offMirror_no_common_prime_in_both_cells_of_placeIndex
#check @RHV2Fresh.RHV2Definitive.thm_sameHeightSameCentralPrime_of_riemannHypothesis
#check @RHV2Fresh.RHV2Definitive.thm_sameHeightSameCentralPrime_iff_riemannHypothesis
