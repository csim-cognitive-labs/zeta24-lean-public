/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.LocalSuccession
import RHV2Fresh.Prime.AlgebraicInterval

/-!
# RHV2 — the centrality law (T1), additive over the member's own cell

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`,
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

## Fidelity correction recorded here (audit of 2026-09-09)

This file used to also carry, under the names `PT2LocalLawPassageIsPrimeGrammarPlace`,
`PT2PassageNullityConservation`, `thm_memberSensitiveCorrespondence_of_twoComponents`,
`thm_endpointsDistinct_of_localLaw`, `thm_localLaw_gives_no_null_place`,
`thm_noNullPassage_of_twoComponents` and `thm_offCriticalLineZero_impossible_of_twoComponents`,
a restatement of the two components of T2 through `fnCentralPrime O hT1`, i.e.
`O.c3 hT1` (`Master/CanonicalT1.lean`).  That function requires
`hT1 : O.PCanonicalT1`, i.e. `PCanonicalTerminalPrimeCountOne` — the RETIRED
reading "the terminal cell contains exactly ONE prime" — as a hypothesis
silently auto-bound into every one of those declarations through the
file-level `variable {hT1 : O.PCanonicalT1}`.

A route gated on that retired reading is NOT faithful to the frozen centrality
law (GEL TERMINAL RHV2 — 2026-09-08), whatever it proves: the law is that the
algebraic interval cut by the two contacts holds an ORDERED SET of found
numbers, IN GENERAL SEVERAL, and the canonical prime is the one AT THE CENTRE
of that set — never a set forced to a single element.

That content has been REMOVED from this file as a fidelity correction, because
a fully faithful, `hT1`-free restatement of every one of its load-bearing
theorems already exists, in this same audit perimeter, in
`Master/CentralPrimeRoute.lean`:

```text
PT2LocalLawPassageIsPrimeGrammarPlace       -> PCentralLocalLawPassageIsPlace
PT2PassageNullityConservation               -> PCentralPassageNullityConservation
thm_endpointsDistinct_of_localLaw           -> thm_centralEndpointsDistinct_of_localLaw
thm_localLaw_gives_no_null_place            -> thm_centralLocalLaw_gives_no_null_place
thm_noNullPassage_of_twoComponents          -> thm_centralNoNullPassage
thm_offCriticalLineZero_impossible_of_twoComponents
                                             -> thm_centralOffCriticalLineZero_impossible
```

`thm_memberSensitiveCorrespondence_of_twoComponents` was a bare named
re-export of `thm_correspondence_of_localSuccession`
(`Master/Definitive/LocalSuccession.lean`); it added nothing beyond that
already-named theorem, was consumed nowhere, and was `hT1`-gated for the same
structural reason as `TMemberSensitiveCorrespondence` itself
(`Master/Definitive/Correspondence.lean`, outside this audit's perimeter and
untouched by it). `thm_correspondence_of_localSuccession` remains available,
unchanged, directly from `Master/Definitive/LocalSuccession.lean`.

What remains below, Section D, is exactly the CENTRALITY law itself. It was
already `hT1`-free in its general form (`PCanonicalCentralityT1`) and is not
affected by this correction; only the degenerate-case theorem
`thm_centrality_of_countOne` legitimately mentions the retired reading, and
only to record it as a PARTICULAR CASE, never as the general law, exactly as
the semantic master's §1bis.11 corrections require.

No `sorry`, no `admit`, no new `axiom`, no `native_decide`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-! ## Section D — the centrality law, additive -/

/-- **D1 — the correct T1 law: centrality, never "a single prime".**

For every genuine upper member, the algebraic interval cut by its cell's two
contacts contains an ORDERED set of found numbers — in general several of
them (`cellFoundPrimesCard`, `Prime/AlgebraicInterval.lean`) — and the
member's canonical prime is the prime AT THE CENTRE of that ordered set
(`cellCentralPrime`), which is genuinely prime and genuinely inside the
interval.

The link between the producer `O`'s own per-member cell and the general
algebraic-interval framework of `Prime/AlgebraicInterval.lean` is DIRECT:
`O.cell z` (`Master/ZetaCanonicalTowerOutput.lean`) already IS a
`TCompositeTowerCell`, the exact object `cellCentralPrime`/`cellFoundPrimesCard`
read.  Centrality is therefore stated directly on `O.cell z`, with no
adaptation needed.

This is the GENERAL law: nothing here restricts `cellFoundPrimesCard (O.cell z)`
to `1`.  The retired reading "the cell contains a single prime" is recorded
below, honestly, as the degenerate special case `thm_centrality_of_countOne`,
never as this law itself. -/
def PCanonicalCentralityT1 (O : TZetaCanonicalTowerOperator) : Prop :=
  ∀ z : TUpperNonTrivialZetaZero,
    0 < cellFoundPrimesCard (O.cell z) ∧
      Nat.Prime (cellCentralPrime (O.cell z)) ∧
      (O.cell z).left < (cellCentralPrime (O.cell z) : ℝ) ∧
      (cellCentralPrime (O.cell z) : ℝ) ≤ (O.cell z).right

/-- **D2 — the retired reading is a PARTICULAR CASE, never the general law.**

`O.PCanonicalT1` is exactly the old reading "the cell contains a single
prime" (`PCanonicalTerminalPrimeCountOne`, i.e. `primeCount = 1`), read
through `state_terminalCell : (O.state z).terminalCell = O.cell z`
(`Master/ZetaCanonicalTowerOutput.lean`) as `cellFoundPrimesCard (O.cell z) = 1`.
This theorem exists only to record that the old reading IMPLIES the general
centrality law as its degenerate cardinal-one instance
(`thm_cellCentralPrime_isPrime`, `thm_cellCentralPrime_in_interval`,
`Prime/AlgebraicInterval.lean`); it must never be read backwards, and it must
never be used to reintroduce "the cell contains a single prime" as the
general law. -/
theorem thm_centrality_of_countOne
    (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1) :
    PCanonicalCentralityT1 O := by
  intro z
  have hCardOne : cellFoundPrimesCard (O.cell z) = 1 := by
    have hState := hT1 z
    simpa [PCanonicalTerminalPrimeCountOne,
      TZetaCanonicalTowerOperator.state_terminalCell,
      thm_cellFoundPrimesCard_eq_primeCount] using hState
  have hCardPos : 0 < cellFoundPrimesCard (O.cell z) := hCardOne ▸ Nat.one_pos
  refine ⟨hCardPos, thm_cellCentralPrime_isPrime hCardPos,
    ?_, ?_⟩
  · exact (thm_cellCentralPrime_in_interval hCardPos).1
  · exact (thm_cellCentralPrime_in_interval hCardPos).2

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.PCanonicalCentralityT1
#check @RHV2Fresh.RHV2Definitive.thm_centrality_of_countOne

#print axioms RHV2Fresh.RHV2Definitive.thm_centrality_of_countOne
