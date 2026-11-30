/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.NullityMeasurement
import RHV2Fresh.Master.SemanticProofChain

/-!
# RHV2 Tour 7 — the null passage, and what `PTransitionNullityPreserved` is

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

Tour 6 (`NullityMeasurement.lean`) measured the §34 route's single remaining
decisive entry *inside the Definitive tree*. This file answers the question
asked of Tour 7 directly on the **master obligation itself**, the one
`Master/DirectMasterTranscription.lean` still consumes as the unknown
identifier `thm_master_transitionNullityPreserved`:

> Can `PTransitionNullityPreserved` (`Master/CanonicalProvenance.lean`, master
> §71) be produced from theorems strictly upstream, without `RiemannHypothesis`,
> without nullity conservation, without `PSameHeightSameCentralPrime`, and
> without the gap positivity that is to be proved?

The answer proved here is **no, and for a structural reason that is itself a
theorem**, not a prose diagnosis:

* `thm_nonempty_offUpperZero_iff_not_riemannHypothesis` — the only genuinely
  new step on the zero side: an OFF genuine upper member exists iff
  `RiemannHypothesis` fails. Both directions are contrapositives of
  `Master/Universalization.lean`'s two bridges.
* `thm_existsGenuineNullPassage_of_not_riemannHypothesis` — if
  `RiemannHypothesis` fails there **is** a genuine consecutive passage with
  both endpoints of positive height and null height gap. This is **not** new
  mathematics and is not re-derived here: `Master/SemanticProofChain.lean`
  already proves
  `thm_nullZeroPassage_exists_iff_offCriticalLineUpperZero_exists`, and this
  file consumes it (`docs/RHV2_STRATEGIE_LEAN.md`: reuse the existing parent, never
  duplicate it).
* `thm_noGenuineNullPassage_iff_riemannHypothesis` — hence "no genuine
  consecutive passage is null" is **logically equivalent** to
  `RiemannHypothesis`, unconditionally, with no Tower, T1, M9 or prime input
  whatsoever.
* `thm_transitionNullityPreserved_iff_nullityConservation` — under M9a
  (`PM9aMidpointIdentity`) the master obligation
  `PTransitionNullityPreserved O hT1` is **the same statement** as the
  `nullity` field type of `Correspondence.lean`: `prov_reconstructedTransition_eq_canonical`
  turns the reconstructed token into `(earlier.place, later.place)`, and token
  diagonality is exactly equality of the two `C3`.
* `thm_transitionNullityPreserved_iff_riemannHypothesis` — therefore, given
  M9a and the local per-passage succession, `PTransitionNullityPreserved` is
  logically **equivalent to `RiemannHypothesis`**.

## What this settles, and what it does not

It settles the Tour 7 question §7.3 with a compiled term: the hypothesis
`PTransitionNullityPreserved` carries the whole remaining difficulty. Its
antecedent `PZeroPassageRelationNull P.passage` is *satisfiable exactly when
`RiemannHypothesis` fails*, so no upstream theorem can discharge the
implication without deciding the OFF case. In particular M9 does **not** give
it: `prov_reconstructedTransition_eq_canonical` is an equality of two tokens,
and an equality of tokens is never a conservation of their nullity property —
that second implication is precisely T2/M9-PROV.

It does **not** refute or weaken master §71, and it does not make the route
circular (`docs/RHV2_STRATEGIE_LEAN.md`). What it forbids is exact and operational:
`PTransitionNullityPreserved` must never be posed as a terminal premise, nor
renamed into a token, field or structure, and no theorem consuming it may be
reported as an advance on RH. Every theorem below that consumes it is marked
`CONDITIONAL ONLY`.

`RIEMANN_HYPOTHESIS_PROVED = false`. No `sorry`, no `admit`, no new `axiom`,
no new `def ... : Prop`, no new structure, no new field.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-! ## 1. A failure of `RiemannHypothesis` produces a genuine null passage -/

/-- If `RiemannHypothesis` fails, some genuine upper member is OFF. Pure
contrapositive of `riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine`;
no Tower, T1, M9 or prime input. -/
theorem thm_existsOffUpperZero_of_not_riemannHypothesis
    (hNot : ¬ RiemannHypothesis) :
    Nonempty TOffCriticalLineUpperZero := by
  by_contra hNone
  refine hNot (riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine ?_)
  intro z
  by_contra hOff
  exact hNone ⟨⟨z, hOff⟩⟩

/-- **An OFF genuine upper member exists iff `RiemannHypothesis` fails.**
Both directions are contrapositives of `Master/Universalization.lean`'s
bridges; nothing else is used. -/
theorem thm_nonempty_offUpperZero_iff_not_riemannHypothesis :
    Nonempty TOffCriticalLineUpperZero ↔ ¬ RiemannHypothesis := by
  constructor
  · rintro ⟨zOff⟩ hRH
    exact zOff.hOffCriticalLine
      (allUpperNontrivialZetaZerosOnCriticalLine_of_riemannHypothesis hRH
        zOff.zUpperZero)
  · exact thm_existsOffUpperZero_of_not_riemannHypothesis

/-- **A failure of `RiemannHypothesis` produces a genuine consecutive passage
that is relationally null**, with both endpoints of positive height.

No new mathematics and no re-derivation: `Master/SemanticProofChain.lean`
already proves clause 11 as an exact equivalence
(`thm_nullZeroPassage_exists_iff_offCriticalLineUpperZero_exists`), and this
theorem is that equivalence composed with
`thm_nonempty_offUpperZero_iff_not_riemannHypothesis`. Per `docs/RHV2_STRATEGIE_LEAN.md` the
existing parent is consumed rather than duplicated. -/
theorem thm_existsGenuineNullPassage_of_not_riemannHypothesis
    (hNot : ¬ RiemannHypothesis) :
    ∃ E : TZeroPassage,
      0 < rZeroHeight E.zZeroPassageEarlierMember ∧
        0 < rZeroHeight E.zZeroPassageLaterMember ∧
          PZeroPassageRelationNull E :=
  thm_nullZeroPassage_exists_iff_offCriticalLineUpperZero_exists.mpr
    (thm_nonempty_offUpperZero_iff_not_riemannHypothesis.mpr hNot)

/-- **"No genuine consecutive passage is null" is exactly `RiemannHypothesis`.**

Unconditional, and stated with no Tower, T1, M9, prime, place or rank input at
all. Forward: `thm_existsGenuineNullPassage_of_not_riemannHypothesis`.
Backward: `thm_noGenuinePassageIsNull_of_riemannHypothesis` (Tour 6).

This is the structural fact behind the whole nullity question: the antecedent
`PZeroPassageRelationNull E` of master §71's conservation is satisfiable
precisely when `RiemannHypothesis` fails. -/
theorem thm_noGenuineNullPassage_iff_riemannHypothesis :
    (∀ E : TZeroPassage,
        0 < rZeroHeight E.zZeroPassageEarlierMember →
          0 < rZeroHeight E.zZeroPassageLaterMember →
            ¬ PZeroPassageRelationNull E) ↔ RiemannHypothesis := by
  constructor
  · intro hNone
    by_contra hNot
    obtain ⟨E, hEarlier, hLater, hNull⟩ :=
      thm_existsGenuineNullPassage_of_not_riemannHypothesis hNot
    exact hNone E hEarlier hLater hNull
  · intro hRH E hEarlier hLater
    exact thm_noGenuinePassageIsNull_of_riemannHypothesis hRH E hEarlier hLater

/-! ## 2. What the master obligation `PTransitionNullityPreserved` is -/

variable {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}

/-- **Under M9a, master §71's `PTransitionNullityPreserved` is the same
statement as `Correspondence.lean`'s `nullity` field.**

`prov_reconstructedTransition_eq_canonical` (M9a) rewrites the reconstructed
transition token into `(earlier.place, later.place)`, and `PPrimeTransitionNull`
is diagonality of that pair, i.e. equality of the two `C3`. So the master
obligation is neither stronger nor weaker than the entry Tour 6 measured; the
two are one statement, written on the token and on the endpoints respectively.

Note the direction of what M9a supplies: it makes the two *tokens* equal. It
does **not** supply the implication `zero transition null → prime transition
null`; that implication is exactly T2/M9-PROV and is what remains. -/
theorem thm_transitionNullityPreserved_iff_nullityConservation
    (hMidpoint : PM9aMidpointIdentity) :
    O.PTransitionNullityPreserved hT1 ↔
      (∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        PZeroPassageRelationNull E →
          fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) =
            fnCentralPrime O hT1 (tUpperPassageLater E hLater)) := by
  constructor
  · intro hToken E hEarlier hLater hNull
    exact TZetaCanonicalTowerOperator.prov_nullity_of_transition
      (O := O) (hT1 := hT1) hMidpoint ⟨E, hEarlier, hLater⟩
      (hToken ⟨E, hEarlier, hLater⟩ hNull)
  · intro hNullity P hNull
    have hEq := TZetaCanonicalTowerOperator.prov_reconstructedTransition_eq_canonical
      (O := O) (hT1 := hT1) hMidpoint P
    have hPlaces := hNullity P.passage P.earlierPositive P.laterPositive hNull
    unfold TZetaCanonicalTowerOperator.PPrimeTransitionNull
    rw [hEq]
    exact hPlaces

/-- **`CONDITIONAL ONLY` — the exact measurement of master §71's remaining
obligation.**

Given M9a and the local per-passage succession, master §71's
`PTransitionNullityPreserved` is logically **equivalent to
`RiemannHypothesis`**. It is therefore not a weaker, more upstream or more
tractable target than RH itself, and `thm_master_transitionNullityPreserved`
is not a transcription gap that a Perron/analytic lemma could close.

Per `docs/RHV2_STRATEGIE_LEAN.md` this refutes nothing in the masters and does not make
the route circular. It forbids exactly one thing: posing
`PTransitionNullityPreserved` (or any renaming of it) as a terminal premise
and calling the resulting `RiemannHypothesis` term progress. No instance of
its type is produced or asserted anywhere in this development. -/
theorem thm_transitionNullityPreserved_iff_riemannHypothesis
    (hMidpoint : PM9aMidpointIdentity)
    (hLocal : ∀ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        ∃ r : ℕ,
          fnCentralPrime O hT1 (tUpperPassageEarlier E hEarlier) = fnPrimeAtRank r ∧
            fnCentralPrime O hT1 (tUpperPassageLater E hLater) = fnPrimeSuccessor r) :
    O.PTransitionNullityPreserved hT1 ↔ RiemannHypothesis :=
  (thm_transitionNullityPreserved_iff_nullityConservation hMidpoint).trans
    (thm_nullityConservation_iff_riemannHypothesis hLocal)

end RHV2Definitive

end RHV2Fresh
