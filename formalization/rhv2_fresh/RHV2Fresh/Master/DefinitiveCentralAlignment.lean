/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.TripleRoute
import RHV2Fresh.Master.Definitive.Localization
import RHV2Fresh.Master.Definitive.Correspondence
import RHV2Fresh.Master.Definitive.LocalSuccession
import RHV2Fresh.Master.Definitive.NullPassageEquivalence
import RHV2Fresh.Master.Definitive.RiemannHypothesis

/-!
# RHV2 — faithful centrality counterparts of the `Definitive` branch

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`,
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

## The defect this module corrects

The eleven modules of `RHV2Fresh/Master/Definitive/` are parameterised by
`hT1 : O.PCanonicalT1`, i.e. `PCanonicalTerminalPrimeCountOne`: "the terminal
cell contains exactly ONE prime".  That reading is RETIRED by the frozen
masters (`GEL TERMINAL RHV2 — 2026-09-08`).  The law of the project is
CENTRALITY: the two contacts cut an algebraic interval carrying an ORDERED
set of found numbers, in general SEVERAL, and the canonical prime is the one
AT THE CENTRE, read by `fnCanonicalCentralPrime` / `cellCentralPrime`
(`Master/CentralPrimeRoute.lean`, `Prime/AlgebraicInterval.lean`) — a reading
that needs no proof argument at all.

This module does **not** modify any existing file.  Eleven modules and their
consumers depend on the current `hT1`-gated API, and a mass migration would
cost several passes and real risk.  Instead this module produces, ADDITIVELY,
the faithful `hT1`-free counterparts of the `Definitive` branch's
load-bearing statements, named with the prefix `central`, and proves that the
old branch is recovered from the new one as soon as `hT1` is supplied
(`## Coverage` below lists every correspondence; `thm_centralRoute_supersedes_definitive_*`
proves the recovery direction).

## The one bridge fact that makes every recovery theorem possible

`thm_canonicalCentralPrime_eq_fnCentralPrime`: under `hT1`, the algebraic
interval's found-prime set has cardinal exactly `1`
(`PCanonicalTerminalPrimeCountOne` unfolded), so `O.c3 hT1 z` — a prime
genuinely inside that singleton set — is forced by
`thm_cellCentralPrime_of_card_one` (`Prime/AlgebraicInterval.lean`) to equal
the set's unique, hence central, element.  So `fnCanonicalCentralPrime`
(no hypothesis) and `fnCentralPrime O hT1` (needs `hT1`) are the SAME
function wherever `hT1` holds; the retired hypothesis disappears exactly
because it was never needed to *read* the centre, only to force the
found-prime set down to a singleton.

No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-! ## 0. The bridge: `fnCanonicalCentralPrime` agrees with `fnCentralPrime` under `hT1` -/

section Bridge

variable {O : TZetaCanonicalTowerOperator}

/-- Under `hT1`, the algebraic interval's found-prime set has cardinal
exactly `1`. This is the exact content of `PCanonicalT1`, read through
`state_terminalCell` and `thm_cellFoundPrimesCard_eq_primeCount`. -/
theorem thm_centralCardOne_of_hT1 (hT1 : O.PCanonicalT1)
    (z : TUpperNonTrivialZetaZero) :
    cellFoundPrimesCard (O.cell z) = 1 := by
  have hState := hT1 z
  simpa [PCanonicalTerminalPrimeCountOne,
    TZetaCanonicalTowerOperator.state_terminalCell,
    thm_cellFoundPrimesCard_eq_primeCount] using hState

/-- Under `hT1` the algebraic interval is in particular non-empty: the
non-degeneracy hypothesis every `central`-named theorem below is stated
against. -/
theorem thm_centralHCard_of_hT1 (hT1 : O.PCanonicalT1)
    (z : TUpperNonTrivialZetaZero) :
    0 < cellFoundPrimesCard (O.cell z) := by
  have hCardOne := thm_centralCardOne_of_hT1 hT1 z
  omega

/-- **The bridge.** Under `hT1`, the centrality reading and the retired
reading name the SAME prime. `O.c3 hT1 z` is, by `c3_spec`, a genuine prime
member of the interval's found-prime set; `hT1` forces that set to a
singleton; `thm_cellCentralPrime_of_card_one` then identifies the centre
with that singleton's element, which is exactly `O.c3 hT1 z`. -/
theorem thm_canonicalCentralPrime_eq_fnCentralPrime
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    fnCanonicalCentralPrime O z = fnCentralPrime O hT1 z := by
  change cellCentralPrime (O.cell z) = O.c3 hT1 z
  have hCardOne := thm_centralCardOne_of_hT1 hT1 z
  have hMemFound : O.c3 hT1 z ∈ algebraicIntervalFoundPrimes (O.cell z) := by
    rw [thm_algebraicIntervalFoundPrimes_eq_primesInCell]
    exact (thm_primesInCell_membership_iff (O.cell z) (O.c3 hT1 z)).mpr
      (O.c3_spec hT1 z)
  exact thm_cellCentralPrime_of_card_one hCardOne hMemFound

end Bridge

/-! ## 1. Central C3 / C4 — no `hT1`, only cell non-degeneracy -/

section CentralC3C4

variable {O : TZetaCanonicalTowerOperator}

/-- **Central C3, primality.** Faithful counterpart of `thm_C3_centralPrime_isPrime`. -/
theorem thm_centralC3_isPrime {z : TUpperNonTrivialZetaZero}
    (hCard : 0 < cellFoundPrimesCard (O.cell z)) :
    Nat.Prime (fnCanonicalCentralPrime O z) :=
  thm_cellCentralPrime_isPrime hCard

/-- **Central C3, membership.** Faithful counterpart of `thm_C3_centralPrime_in_cell`. -/
theorem thm_centralC3_in_cell {z : TUpperNonTrivialZetaZero}
    (hCard : 0 < cellFoundPrimesCard (O.cell z)) :
    O.contactMinus z < (fnCanonicalCentralPrime O z : ℝ) ∧
      (fnCanonicalCentralPrime O z : ℝ) ≤ O.contactPlus z :=
  thm_cellCentralPrime_in_interval hCard

/-- **The central prime's own global canonical rank.** Faithful counterpart of
`nCentralPrimeRank`: since the centre is prime once the interval is
non-degenerate, it sits at *some* rank of the global enumeration
(`Nat.count`/`Nat.nth`), with no need for a proof of uniqueness of the whole
cell. -/
noncomputable def fnCanonicalCentralPrimeRank
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) : ℕ :=
  Nat.count Nat.Prime (fnCanonicalCentralPrime O z)

/-- **Central C4, place equals rank value.** Faithful counterpart of
`thm_C4_place_eq_primeAtRank`. -/
theorem thm_centralC4_place_eq_primeAtRank {z : TUpperNonTrivialZetaZero}
    (hCard : 0 < cellFoundPrimesCard (O.cell z)) :
    fnCanonicalCentralPrime O z = fnPrimeAtRank (fnCanonicalCentralPrimeRank O z) :=
  (Nat.nth_count (thm_centralC3_isPrime hCard)).symm

/-- **Central C4, reconstructed place.** Faithful counterpart of
`thm_C4_reconstructed_place`: under the M9a midpoint identity, the prime
history reconstructed from the genuine zero source returns exactly the
member's own central prime at the member's own rank — no `hT1`, no member
substitution, no averaging. -/
theorem thm_centralC4_reconstructed_place
    (hMidpoint : PM9aMidpointIdentity) {z : TUpperNonTrivialZetaZero}
    (hCard : 0 < cellFoundPrimesCard (O.cell z)) :
    (fnReconstructGrammar rPsiZeroChannel).primeAt
        (fnCanonicalCentralPrimeRank O z) = fnCanonicalCentralPrime O z := by
  rw [thm_M9a_M9b_composition (thm_M9a_total_of_midpoint hMidpoint)]
  change fnPrimeAtRankFromPsi Chebyshev.psi (fnCanonicalCentralPrimeRank O z) =
    fnCanonicalCentralPrime O z
  rw [thm_primeAtRankFromPsi_chebyshev_eq]
  exact (thm_centralC4_place_eq_primeAtRank hCard).symm

end CentralC3C4

/-! ## 2. Central C5 — the member-sensitive correspondence, without `hT1` -/

section CentralCorrespondence

variable {O : TZetaCanonicalTowerOperator}

/-- **C5 — the member-sensitive correspondence, on the centrality reading.**
Faithful counterpart of `TMemberSensitiveCorrespondence`. Exactly the
master's list "extrémités, ordre, voisinage, ... nullité" read on the one
relational object `E : TZeroPassage`, stated on `fnCanonicalCentralPrime`
and hence free of the retired reading. -/
structure TCentralMemberSensitiveCorrespondence
    (O : TZetaCanonicalTowerOperator) where
  /-- **Order.** The earlier endpoint's central prime strictly precedes the
  later endpoint's central prime. -/
  order : ∀ (E : TZeroPassage)
      (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
      fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) <
        fnCanonicalCentralPrime O (tUpperPassageLater E hLater)
  /-- **Corridor / voisinage.** No third prime meets the open interval
  strictly between the passage's two central primes. -/
  corridor : ∀ (E : TZeroPassage)
      (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember)
      (q : ℕ), Nat.Prime q →
      fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) < q →
      q < fnCanonicalCentralPrime O (tUpperPassageLater E hLater) → False
  /-- **Nullity.** A relationally null passage forces its two endpoints'
  central primes to coincide. -/
  nullity : ∀ (E : TZeroPassage)
      (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
      (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
      PZeroPassageRelationNull E →
      fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) =
        fnCanonicalCentralPrime O (tUpperPassageLater E hLater)

/-- **The correspondence, produced from the strictly local per-passage
succession.** Faithful counterpart of `thm_correspondence_of_localSuccession`,
reusing verbatim the two already-proved central Props of
`Master/CentralPrimeRoute.lean` (`PCentralLocalLawPassageIsPlace`,
`PCentralPassageNullityConservation`): `order`/`corridor` are DERIVED via
`thm_primeAtRank_lt_successor`/`thm_noPrimeStrictlyBetweenSuccessivePrimes`,
exactly dual to the old file's construction. -/
theorem thm_centralCorrespondence_of_localSuccession
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (hNullity : PCentralPassageNullityConservation O) :
    TCentralMemberSensitiveCorrespondence O where
  order := by
    intro E hEarlier hLater
    obtain ⟨r, hE, hL⟩ := hLocal E hEarlier hLater
    rw [hE, hL]
    exact thm_primeAtRank_lt_successor r
  corridor := by
    intro E hEarlier hLater q hq hLeft hRight
    obtain ⟨r, hE, hL⟩ := hLocal E hEarlier hLater
    rw [hE] at hLeft
    rw [hL] at hRight
    exact thm_noPrimeStrictlyBetweenSuccessivePrimes r q hq hLeft hRight
  nullity := hNullity

/-- **C5, endpoints are prime.** Faithful counterpart of
`thm_C5_endpoints_arePrime`. Primality is a consequence of `hLocal` alone
(the endpoint is `fnPrimeAtRank r` or `fnPrimeSuccessor r`), so no cell
non-degeneracy hypothesis is even needed here. -/
theorem thm_centralC5_endpoints_arePrime
    (hLocal : PCentralLocalLawPassageIsPlace O)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    Nat.Prime (fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier)) ∧
      Nat.Prime (fnCanonicalCentralPrime O (tUpperPassageLater E hLater)) := by
  obtain ⟨r, hE, hL⟩ := hLocal E hEarlier hLater
  exact ⟨hE ▸ thm_canonicalPrimeAtRank_isPrime r, hL ▸ thm_primeSuccessor_isPrime r⟩

/-- **C5, endpoints are member-own.** Faithful counterpart of
`thm_C5_endpoints_areMemberOwn`: an `rfl`-level fact making member
substitution inexpressible, exactly as in the retired-law version. -/
theorem thm_centralC5_endpoints_areMemberOwn
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier) =
        cellCentralPrime (O.cell (tUpperPassageEarlier E hEarlier)) ∧
      fnCanonicalCentralPrime O (tUpperPassageLater E hLater) =
        cellCentralPrime (O.cell (tUpperPassageLater E hLater)) :=
  ⟨rfl, rfl⟩

end CentralCorrespondence

/-! ## 3. Central transition token and §71 nullity preservation, without `hT1` -/

section CentralTransition

variable {O : TZetaCanonicalTowerOperator}

/-- **Canonical prime transition of a passage, on the centrality reading.**
Faithful counterpart of `TZetaCanonicalTowerOperator.canonicalPrimeTransition`. -/
noncomputable def fnCanonicalPrimeTransition
    (O : TZetaCanonicalTowerOperator) (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) : ℕ × ℕ :=
  (fnCanonicalCentralPrime O (tUpperPassageEarlier E hEarlier),
    fnCanonicalCentralPrime O (tUpperPassageLater E hLater))

/-- **Reconstructed prime transition, on the centrality reading.** Faithful
counterpart of `TZetaCanonicalTowerOperator.reconstructedTransition`. -/
noncomputable def fnCanonicalReconstructedTransition
    (O : TZetaCanonicalTowerOperator) (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) : ℕ × ℕ :=
  ((fnReconstructGrammar rPsiZeroChannel).primeAt
      (fnCanonicalCentralPrimeRank O (tUpperPassageEarlier E hEarlier)),
    (fnReconstructGrammar rPsiZeroChannel).primeAt
      (fnCanonicalCentralPrimeRank O (tUpperPassageLater E hLater)))

/-- **The reconstructed token is the canonical token, on the centrality
reading.** Faithful counterpart of `prov_reconstructedTransition_eq_canonical`,
built from `thm_centralC4_reconstructed_place` applied at both endpoints —
no `TCanonicalPassageLocalization`, no `hT1`. -/
theorem thm_centralReconstructedTransition_eq_canonical
    (hMidpoint : PM9aMidpointIdentity)
    {E : TZeroPassage}
    {hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember}
    {hLater : 0 < rZeroHeight E.zZeroPassageLaterMember}
    (hCardEarlier :
      0 < cellFoundPrimesCard (O.cell (tUpperPassageEarlier E hEarlier)))
    (hCardLater :
      0 < cellFoundPrimesCard (O.cell (tUpperPassageLater E hLater))) :
    fnCanonicalReconstructedTransition O E hEarlier hLater =
      fnCanonicalPrimeTransition O E hEarlier hLater := by
  unfold fnCanonicalReconstructedTransition fnCanonicalPrimeTransition
  rw [thm_centralC4_reconstructed_place hMidpoint hCardEarlier,
    thm_centralC4_reconstructed_place hMidpoint hCardLater]

/-- **§71, on the centrality reading.** Faithful counterpart of
`PTransitionNullityPreserved`, reusing `PPrimeTransitionNull`
(`Master/CanonicalProvenance.lean`) verbatim: it was already `hT1`-free. -/
def PCentralTransitionNullityPreserved (O : TZetaCanonicalTowerOperator) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    PZeroPassageRelationNull E →
      TZetaCanonicalTowerOperator.PPrimeTransitionNull
        (fnCanonicalReconstructedTransition O E hEarlier hLater)

/-- **Under M9a, §71's obligation is `PCentralPassageNullityConservation`.**
Faithful counterpart of `thm_transitionNullityPreserved_iff_nullityConservation`.
`hCard` is the pointwise non-degeneracy of every member's own algebraic
interval — the natural, strictly more general replacement for a global
`hT1`. -/
theorem thm_centralTransitionNullityPreserved_iff_nullityConservation
    (hMidpoint : PM9aMidpointIdentity)
    (hCard : ∀ z : TUpperNonTrivialZetaZero, 0 < cellFoundPrimesCard (O.cell z)) :
    PCentralTransitionNullityPreserved O ↔ PCentralPassageNullityConservation O := by
  constructor
  · intro hToken E hEarlier hLater hNull
    have hTok : (fnCanonicalReconstructedTransition O E hEarlier hLater).1 =
        (fnCanonicalReconstructedTransition O E hEarlier hLater).2 :=
      hToken E hEarlier hLater hNull
    have hEq := thm_centralReconstructedTransition_eq_canonical (O := O) hMidpoint
      (hCard (tUpperPassageEarlier E hEarlier)) (hCard (tUpperPassageLater E hLater))
    rw [hEq] at hTok
    exact hTok
  · intro hNullity E hEarlier hLater hNull
    have hEq := thm_centralReconstructedTransition_eq_canonical (O := O) hMidpoint
      (hCard (tUpperPassageEarlier E hEarlier)) (hCard (tUpperPassageLater E hLater))
    change (fnCanonicalReconstructedTransition O E hEarlier hLater).1 =
      (fnCanonicalReconstructedTransition O E hEarlier hLater).2
    rw [hEq]
    exact hNullity E hEarlier hLater hNull

end CentralTransition

/-! ## 4. Central terminal measurements and the acquired input, without `hT1` -/

section CentralTerminal

variable {O : TZetaCanonicalTowerOperator}

/-- **Nullity conservation, under `RiemannHypothesis`.** Faithful counterpart
of `thm_nullityConservation_of_riemannHypothesis`: `RiemannHypothesis` forces
both endpoints of a null passage to be central and, sharing a height, to
coincide as members. -/
theorem thm_centralNullityConservation_of_riemannHypothesis
    (hRH : RiemannHypothesis) : PCentralPassageNullityConservation O := by
  intro E hEarlier hLater hNull
  have hHeightEq : rZeroHeight E.zZeroPassageEarlierMember =
      rZeroHeight E.zZeroPassageLaterMember :=
    (thm_zeroPassage_heightGap_zero_iff_sameHeight E).mp hNull
  have hRadialEq :
      rZeroRadialPosition (tUpperPassageEarlier E hEarlier).1 =
        rZeroRadialPosition (tUpperPassageLater E hLater).1 :=
    (allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis hRH
        (tUpperPassageEarlier E hEarlier)).trans
      (allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis hRH
        (tUpperPassageLater E hLater)).symm
  have hMembersEq :
      (tUpperPassageEarlier E hEarlier).1 = (tUpperPassageLater E hLater).1 :=
    thm_zeroMember_eq_of_height_eq_and_radialPosition_eq hHeightEq hRadialEq
  exact congrArg (fnCanonicalCentralPrime O) (Subtype.ext hMembersEq)

/-- **The §34 route's remaining entry, exactly measured, on the centrality
reading.** Faithful counterpart of `thm_nullityConservation_iff_riemannHypothesis`.
Forward direction reuses `riemannHypothesis_of_centralTwoComponents`
(`Master/CentralPrimeRoute.lean`) unchanged. -/
theorem thm_centralNullityConservation_iff_riemannHypothesis
    (hLocal : PCentralLocalLawPassageIsPlace O) :
    PCentralPassageNullityConservation O ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_centralTwoComponents hLocal,
    thm_centralNullityConservation_of_riemannHypothesis⟩

/-- **Master §71's obligation is equivalent to `RiemannHypothesis`, on the
centrality reading.** Faithful counterpart of
`thm_transitionNullityPreserved_iff_riemannHypothesis`.
`CONDITIONAL ONLY`, exactly as the retired-law version: no instance of
`PCentralTransitionNullityPreserved` is produced or asserted anywhere in this
development. -/
theorem thm_centralTransitionNullityPreserved_iff_riemannHypothesis
    (hMidpoint : PM9aMidpointIdentity)
    (hCard : ∀ z : TUpperNonTrivialZetaZero, 0 < cellFoundPrimesCard (O.cell z))
    (hLocal : PCentralLocalLawPassageIsPlace O) :
    PCentralTransitionNullityPreserved O ↔ RiemannHypothesis :=
  (thm_centralTransitionNullityPreserved_iff_nullityConservation hMidpoint hCard).trans
    (thm_centralNullityConservation_iff_riemannHypothesis hLocal)

/-- **The RHV2 acquired inputs, on the centrality reading.** Faithful
counterpart of `TRHV2AcquiredInput`. It carries only `tower`, `hLocal` and
`hNullity` — no `t1`, no `m9`, no `placeIndex`, no `nullityToken`. This is
NOT a claim that the acquisition burden has been reduced by mathematical
progress: the deeper production machinery that used to turn `m9` +
`placeIndex` + `nullityToken` into `order`/`corridor`/`nullity`
(`Master/Definitive/CorrespondenceProduction.lean`,
`Master/CanonicalZeroIndex.lean`) is itself built on `hT1`-indexed `c3` and
has not been re-derived for the centrality reading (see `## Coverage`,
items 16 and 33). `hLocal` and `hNullity` therefore remain here exactly as
primitively acquired as they were before that production machinery existed. -/
structure TCentralAcquiredInput where
  /-- The canonical zeta/Tower output operator. -/
  tower : TZetaCanonicalTowerOperator
  /-- The local law of the transport (`PCentralLocalLawPassageIsPlace`),
  acquired. -/
  hLocal : PCentralLocalLawPassageIsPlace tower
  /-- R-PASS, nullity conservation (`PCentralPassageNullityConservation`),
  acquired. -/
  hNullity : PCentralPassageNullityConservation tower

/-- **Terminal composition, on the centrality reading.** Faithful counterpart
of `riemannHypothesis_of_acquiredInput`. Does **not** prove
`RiemannHypothesis` outright: `TCentralAcquiredInput` is not inhabited
anywhere in this development. `RIEMANN_HYPOTHESIS_PROVED` remains `false`. -/
theorem riemannHypothesis_of_centralAcquiredInput
    (I : TCentralAcquiredInput) : RiemannHypothesis :=
  riemannHypothesis_of_centralTwoComponents I.hLocal I.hNullity

end CentralTerminal

/-! ## 5. `thm_centralRoute_supersedes_definitive` — the old branch, as a case of the new -/

section Supersedes

variable {O : TZetaCanonicalTowerOperator}

/-- **Supersedes, C3 primality.** Given `hT1`, `thm_C3_centralPrime_isPrime`'s
exact conclusion is recovered from `thm_centralC3_isPrime` through the
bridge. -/
theorem thm_centralRoute_supersedes_definitive_C3_isPrime
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    Nat.Prime (fnCentralPrime O hT1 z) := by
  rw [← thm_canonicalCentralPrime_eq_fnCentralPrime hT1 z]
  exact thm_centralC3_isPrime (thm_centralHCard_of_hT1 hT1 z)

/-- **Supersedes, C3 membership.** Given `hT1`, `thm_C3_centralPrime_in_cell`'s
exact conclusion is recovered from `thm_centralC3_in_cell` through the
bridge. -/
theorem thm_centralRoute_supersedes_definitive_C3_in_cell
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    O.contactMinus z < (fnCentralPrime O hT1 z : ℝ) ∧
      (fnCentralPrime O hT1 z : ℝ) ≤ O.contactPlus z := by
  rw [← thm_canonicalCentralPrime_eq_fnCentralPrime hT1 z]
  exact thm_centralC3_in_cell (thm_centralHCard_of_hT1 hT1 z)

/-- **Supersedes, C4 place = rank value.** Given `hT1`,
`thm_C4_place_eq_primeAtRank`'s exact conclusion is recovered from
`thm_centralC4_place_eq_primeAtRank` through the bridge, together with
injectivity of the global prime enumeration to identify the two rank
readings (`fnCanonicalCentralPrimeRank` vs. `nCentralPrimeRank`). -/
theorem thm_centralRoute_supersedes_definitive_C4_place_eq_primeAtRank
    (hT1 : O.PCanonicalT1) (z : TUpperNonTrivialZetaZero) :
    fnCentralPrime O hT1 z = fnPrimeAtRank (nCentralPrimeRank O hT1 z) := by
  have hCard := thm_centralHCard_of_hT1 hT1 z
  have hCentral := thm_centralC4_place_eq_primeAtRank (O := O) (z := z) hCard
  rw [thm_canonicalCentralPrime_eq_fnCentralPrime hT1] at hCentral
  have hOld : fnCentralPrime O hT1 z = fnPrimeAtRank (nCentralPrimeRank O hT1 z) :=
    O.c3_eq_primeAtRank hT1 z
  have hRankEq : fnCanonicalCentralPrimeRank O z = nCentralPrimeRank O hT1 z :=
    thm_canonicalPrimeSequence_injective (hCentral.symm.trans hOld)
  rw [hRankEq] at hCentral
  exact hCentral

/-- **Supersedes, the whole C5 correspondence.** Given `hT1`, any central
correspondence transports, field by field through the bridge, into a
`TMemberSensitiveCorrespondence O hT1`: the old structure is exactly the
`hT1`-specialisation of the new one. -/
theorem thm_centralRoute_supersedes_definitive_correspondence
    (Corr : TCentralMemberSensitiveCorrespondence O) (hT1 : O.PCanonicalT1) :
    TMemberSensitiveCorrespondence O hT1 where
  order := by
    intro E hEarlier hLater
    have h := Corr.order E hEarlier hLater
    simpa [thm_canonicalCentralPrime_eq_fnCentralPrime hT1] using h
  corridor := by
    intro E hEarlier hLater q hq hLeft hRight
    refine Corr.corridor E hEarlier hLater q hq ?_ ?_
    · simpa [thm_canonicalCentralPrime_eq_fnCentralPrime hT1] using hLeft
    · simpa [thm_canonicalCentralPrime_eq_fnCentralPrime hT1] using hRight
  nullity := by
    intro E hEarlier hLater hNull
    have h := Corr.nullity E hEarlier hLater hNull
    simpa [thm_canonicalCentralPrime_eq_fnCentralPrime hT1] using h

/-- **Supersedes, C5 endpoints are prime.** Given `hLocal` and `hT1`,
`thm_C5_endpoints_arePrime`'s exact conclusion is recovered from
`thm_centralC5_endpoints_arePrime` through the bridge. -/
theorem thm_centralRoute_supersedes_definitive_C5_endpoints_arePrime
    (hLocal : PCentralLocalLawPassageIsPlace O) (hT1 : O.PCanonicalT1)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    Nat.Prime (fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier)) ∧
      Nat.Prime (fnCentralPrime O hT1 (tUpperPassageLater E hLater)) := by
  have h := thm_centralC5_endpoints_arePrime hLocal E hEarlier hLater
  simpa [thm_canonicalCentralPrime_eq_fnCentralPrime hT1] using h

/-- **Supersedes, the §34 route's terminal measurement.** Given `hT1` and the
old-style local succession hypothesis `hLocalOld` (on `fnCentralPrime O hT1`),
`thm_nullityConservation_iff_riemannHypothesis`'s exact conclusion is
recovered from `thm_centralNullityConservation_iff_riemannHypothesis` through
the bridge: `hLocalOld` transports to `PCentralLocalLawPassageIsPlace`, the
central iff is applied, and its two directions transport back. -/
theorem thm_centralRoute_supersedes_definitive_nullityConservation_iff_riemannHypothesis
    (hT1 : O.PCanonicalT1)
    (hLocalOld : ∀ (E : TZeroPassage)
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
      RiemannHypothesis := by
  have hLocalCentral : PCentralLocalLawPassageIsPlace O := by
    intro E hEarlier hLater
    obtain ⟨r, hE, hL⟩ := hLocalOld E hEarlier hLater
    refine ⟨r, ?_, ?_⟩
    · rw [thm_canonicalCentralPrime_eq_fnCentralPrime hT1]; exact hE
    · rw [thm_canonicalCentralPrime_eq_fnCentralPrime hT1]; exact hL
  have hIffCentral := thm_centralNullityConservation_iff_riemannHypothesis hLocalCentral
  constructor
  · intro hNullOld
    apply hIffCentral.mp
    intro E hEarlier hLater hNull
    have h := hNullOld E hEarlier hLater hNull
    simpa [thm_canonicalCentralPrime_eq_fnCentralPrime hT1] using h
  · intro hRH E hEarlier hLater hNull
    have h := (hIffCentral.mpr hRH) E hEarlier hLater hNull
    simpa [thm_canonicalCentralPrime_eq_fnCentralPrime hT1] using h

end Supersedes

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.thm_canonicalCentralPrime_eq_fnCentralPrime
#check @RHV2Fresh.RHV2Definitive.TCentralMemberSensitiveCorrespondence
#check @RHV2Fresh.RHV2Definitive.thm_centralCorrespondence_of_localSuccession
#check @RHV2Fresh.RHV2Definitive.thm_centralC5_endpoints_arePrime
#check @RHV2Fresh.RHV2Definitive.thm_centralC5_endpoints_areMemberOwn
#check @RHV2Fresh.RHV2Definitive.PCentralTransitionNullityPreserved
#check @RHV2Fresh.RHV2Definitive.thm_centralTransitionNullityPreserved_iff_nullityConservation
#check @RHV2Fresh.RHV2Definitive.thm_centralTransitionNullityPreserved_iff_riemannHypothesis
#check @RHV2Fresh.RHV2Definitive.thm_centralNullityConservation_iff_riemannHypothesis
#check @RHV2Fresh.RHV2Definitive.TCentralAcquiredInput
#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_centralAcquiredInput
#check @RHV2Fresh.RHV2Definitive.thm_centralRoute_supersedes_definitive_C3_isPrime
#check @RHV2Fresh.RHV2Definitive.thm_centralRoute_supersedes_definitive_C3_in_cell
#check @RHV2Fresh.RHV2Definitive.thm_centralRoute_supersedes_definitive_C4_place_eq_primeAtRank
#check @RHV2Fresh.RHV2Definitive.thm_centralRoute_supersedes_definitive_correspondence
#check @RHV2Fresh.RHV2Definitive.thm_centralRoute_supersedes_definitive_C5_endpoints_arePrime
#check @RHV2Fresh.RHV2Definitive.thm_centralRoute_supersedes_definitive_nullityConservation_iff_riemannHypothesis

#print axioms RHV2Fresh.RHV2Definitive.thm_centralRoute_supersedes_definitive_correspondence
#print axioms RHV2Fresh.RHV2Definitive.thm_centralRoute_supersedes_definitive_nullityConservation_iff_riemannHypothesis
#print axioms RHV2Fresh.RHV2Definitive.riemannHypothesis_of_centralAcquiredInput

/-!
## Coverage

Every porteur statement of `RHV2Fresh/Master/Definitive/{Localization,
Correspondence, LocalSuccession, NullPassageEquivalence, RiemannHypothesis}.lean`
(and, transitively, `NullityMeasurement.lean`, which `NullPassageEquivalence.lean`
consumes for its terminal chain), old API -> new faithful API, status, and —
for every NON APPLICABLE entry — the exact reason.

### `Localization.lean` (C3, C4)

* `thm_C3_existsUnique_prime_in_cell` -> **NON APPLICABLE**. This statement
  literally *is* the retired law (`∃!`), not a consequence of it; there is no
  centrality-faithful analogue of "exactly one", since the master requires the
  found-prime set to hold, in general, several elements.
* `fnCentralPrime` (def) -> `fnCanonicalCentralPrime`
  (`Master/CentralPrimeRoute.lean`, reused, not redefined). **TRANSCRIT**.
* `nCentralPrimeRank` (def) -> `fnCanonicalCentralPrimeRank`. **TRANSCRIT**.
* `thm_C3_centralPrime_isPrime` -> `thm_centralC3_isPrime`. **TRANSCRIT**.
* `thm_C3_centralPrime_in_cell` -> `thm_centralC3_in_cell`. **TRANSCRIT**.
* `thm_C3_uniqueness` -> **NON APPLICABLE**. False in general under
  centrality: whenever the found-prime set has more than one element, some
  prime meets the cell without being the central one.
* `thm_C4_internalIncidence_mem_Ioc` -> **NON APPLICABLE**. Technical §64
  coordinate bookkeeping (the internal incidence `l`), never consumed by the
  C1→C12 chain to `RiemannHypothesis`; also its proof depends on the
  `private theorem incidence_dictionary` (`Master/CanonicalT1.lean`), which is
  inaccessible from an additive file that must not modify existing ones. This
  is an honest engineering blocker, reported as such, not worked around.
* `thm_C4_internalState` -> **NON APPLICABLE**, same reason (technical,
  depends on the same internal-incidence apparatus, not porteur of the
  demonstration).
* `thm_C4_reconstructed_place` -> `thm_centralC4_reconstructed_place`.
  **TRANSCRIT**.
* `thm_C4_primeHistory_eq` -> **NON APPLICABLE**. Already fully `hT1`-free
  and mentions no central prime at all (`fnReconstructGrammar rPsiZeroChannel
  = rhv2CanonicalGrammar`); nothing to correct.

### `Correspondence.lean` (C5)

* `TMemberSensitiveCorrespondence` (structure) ->
  `TCentralMemberSensitiveCorrespondence`. **TRANSCRIT**.
* `thm_C5_endpoints_arePrime` -> `thm_centralC5_endpoints_arePrime`.
  **TRANSCRIT**.
* `thm_C5_endpoints_areMemberOwn` -> `thm_centralC5_endpoints_areMemberOwn`.
  **TRANSCRIT** (both sides are `rfl`-level; no bridge needed).

### `LocalSuccession.lean`

* `thm_correspondence_of_localSuccession` ->
  `thm_centralCorrespondence_of_localSuccession`. **TRANSCRIT**.
* `thm_localSuccession_of_placeIndex` -> **NON APPLICABLE**. Its hypothesis
  `PCanonicalPlaceIsMemberIndex` and its supporting objects
  (`fnCanonicalAnchorPrime`, `nUpperZeroIndex`, `Master/CanonicalZeroIndex.lean`)
  are themselves defined only relative to `hT1`-indexed `c3`. A faithful
  `hT1`-free version would require re-deriving that module's whole
  provenance chain — new work beyond an additive restatement, not attempted
  here, and not a mathematical no-go: a reported blocker, not a defect of the
  masters.
* `thm_sameHeightSameCentralPrime_of_riemannHypothesis`,
  `thm_sameHeightSameCentralPrime_iff_riemannHypothesis` (Part 3) ->
  **NON APPLICABLE**. Explicitly flagged `DIAGNOSTIC, not progress toward RH`
  and `AUXILIARY` by the module's own docstring; excluded per the
  porteur-only filter ("ne recopie pas les enonces ... de diagnostic").

### `NullPassageEquivalence.lean` (+ `NullityMeasurement.lean`, consumed by it)

* `thm_existsOffUpperZero_of_not_riemannHypothesis`,
  `thm_nonempty_offUpperZero_iff_not_riemannHypothesis`,
  `thm_existsGenuineNullPassage_of_not_riemannHypothesis`,
  `thm_noGenuineNullPassage_iff_riemannHypothesis`,
  `thm_noGenuinePassageIsNull_of_riemannHypothesis`,
  `thm_C9_C10_off_gives_null_passage` -> **NON APPLICABLE**. All six are
  already fully generic: no `hT1`, no `fnCentralPrime`, no cell at all —
  pure zero-side statements. Nothing to correct; several are already reused
  verbatim inside `Master/CentralPrimeRoute.lean`'s own terminal proof
  (`thm_centralOffCriticalLineZero_impossible`).
* `thm_transitionNullityPreserved_iff_nullityConservation` ->
  `thm_centralTransitionNullityPreserved_iff_nullityConservation`.
  **TRANSCRIT**.
* `thm_transitionNullityPreserved_iff_riemannHypothesis` ->
  `thm_centralTransitionNullityPreserved_iff_riemannHypothesis`. **TRANSCRIT**.
* `thm_nullityConservation_of_riemannHypothesis` ->
  `thm_centralNullityConservation_of_riemannHypothesis`. **TRANSCRIT**.
* `thm_nullityConservation_iff_riemannHypothesis` ->
  `thm_centralNullityConservation_iff_riemannHypothesis`. **TRANSCRIT**.
* `thm_riemannHypothesis_of_localSuccession_and_nullity` -> **TRANSCRIT**,
  via the pre-existing `riemannHypothesis_of_centralTwoComponents`
  (`Master/CentralPrimeRoute.lean`): reused, not reproduced.
* `thm_nullityConservation_of_sameHeightSameCentralPrime` -> **NON
  APPLICABLE**. Bridges to the diagnostic collision route
  (`PSameHeightSameCentralPrime`), itself excluded above; excluded for the
  same reason.

### `RiemannHypothesis.lean` (C9–C12, the acquired input, the terminal theorem)

* `thm_C9_C10_off_gives_null_passage` -> **NON APPLICABLE**, already generic
  (see above).
* `thm_C11_off_impossible`, `thm_C12_allUpperCentral` -> **TRANSCRIT**, via
  the pre-existing `thm_centralOffCriticalLineZero_impossible` /
  `riemannHypothesis_of_centralTwoComponents` (`Master/CentralPrimeRoute.lean`),
  which already inline exactly this contradiction step; reused, not
  reproduced.
* `TRHV2AcquiredInput` (structure) -> `TCentralAcquiredInput`. **TRANSCRIT**,
  with only 3 fields instead of 5 — honestly, not because of mathematical
  progress: the production machinery that turned `m9`/`placeIndex`/
  `nullityToken` into `order`/`corridor`/`nullity`
  (`CorrespondenceProduction.lean`) is itself `hT1`-specific and has not been
  re-derived for the centrality reading, so `hLocal`/`hNullity` remain
  directly acquired here.
* `thm_C5_correspondence` -> **NON APPLICABLE** as a standalone port: its
  production route depends on `CorrespondenceProduction.lean`'s `hT1`-specific
  machinery, itself dependent on `CanonicalZeroIndex.lean` (see the
  `thm_localSuccession_of_placeIndex` entry above). The central structure is
  instead built directly from `hLocal`/`hNullity` by
  `thm_centralCorrespondence_of_localSuccession`.
* `riemannHypothesis_of_acquiredInput` -> `riemannHypothesis_of_centralAcquiredInput`.
  **TRANSCRIT**.

### Bridge (new, not a port of any single old statement)

* `thm_canonicalCentralPrime_eq_fnCentralPrime` (+ helpers
  `thm_centralCardOne_of_hT1`, `thm_centralHCard_of_hT1`): the fact that makes
  every `thm_centralRoute_supersedes_definitive_*` theorem possible. Not
  vacuous: it is proved for an arbitrary `O`/`hT1`/`z`, using only
  `c3_spec`, `thm_primesInCell_membership_iff` and
  `thm_cellCentralPrime_of_card_one`, none of them new.

### Honest residue

* Not attempted: reconstructing `CanonicalZeroIndex.lean` /
  `CorrespondenceProduction.lean` on the centrality reading. Doing so would
  let `TCentralAcquiredInput` drop `hLocal`/`hNullity` as primitively
  acquired fields in favour of a smaller, more upstream set — but that is new
  work on top of an already-acquired module, not a fidelity correction, and
  is out of this module's scope.
* Not attempted: a centrality-faithful `thm_C4_internalIncidence_mem_Ioc` /
  `thm_C4_internalState`. Blocked by the `private` lemma
  `incidence_dictionary` (`Master/CanonicalT1.lean`); reported, not
  worked around.
-/
