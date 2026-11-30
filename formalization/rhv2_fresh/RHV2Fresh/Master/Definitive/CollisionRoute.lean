/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.CorrespondenceProduction
import RHV2Fresh.Master.Definitive.RiemannHypothesis

/-!
# RHV2 Definitive — the E60 collision route (Tour 3bis)

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

**Regulatory status, stated without ambiguity.** This module is the E60
*collision route*. It is **AUXILIARY and CORROBORATING**. The terminal route
of record remains exactly the RHV2 semantic master §34 demonstration — one
genuine passage between two consecutive zeros — as classified by the V3 Lean master. Nothing
in this file replaces, weakens, or reopens `Master/Definitive/RiemannHypothesis.lean`;
`riemannHypothesis_of_acquiredInput` there stays the terminal theorem of the
active route.

## What this module contains

E60 separates two distinct properties of the central-prime assignment
`C3(rho)`:

```text
FUNCTIONALITY  ∀ρ ∃!p, C3(ρ) = p        -- given by T1 (singleton cell)
INJECTIVITY    C3(ρ₁) = C3(ρ₂) → ρ₁ = ρ₂ -- strictly stronger
```

and the collision contradiction:

```text
(b) same height  →  same central prime :  C3(ρ) = C3(ρ*)
(c) member-sensitive left inverse       :  C3(ρ) = C3(ρ*) → ρ = ρ*
OFF gives ρ ≠ ρ*.  Contradiction.  Hence β = 1/2.
```

**Tour 3bis result: (c) is a THEOREM, with no new acquired input.** Under the
§71 bridge `PCanonicalPlaceIsMemberIndex` already present in
`TRHV2AcquiredInput` since Tour 2, `C3(ρ) = fnPrimeAtRank (nUpperZeroIndex ρ)`;
`fnPrimeAtRank` is injective (`Prime/Canonical.lean`); `nUpperZeroIndex` is
strictly monotone on the upper branch
(`Master/CanonicalZeroIndex.lean`, Tour 3bis addendum); hence `C3` restricted
to the upper branch is injective, by trichotomy of the member order. This
costs no acquired input beyond `placeIndex`.

What remains is exactly one input, `PSameHeightSameCentralPrime` (E60 §3, the
common-capture observation), which together with `placeIndex` implies RH.
Neither M9 nor the §71/§12 transition-nullity token is needed by this route:

```text
route §34        inputs: tower, t1, m9, placeIndex, nullityToken   (5)
route collision  inputs: tower, t1, placeIndex, sameHeight         (4)
```

This is not a closure. `PSameHeightSameCentralPrime` remains acquired, and
E60's 75/75 finite control at the first common stage is not a proof of it.
Neither route is inhabited. `RIEMANN_HYPOTHESIS_PROVED = false`.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

variable {O : TZetaCanonicalTowerOperator} {hT1 : O.PCanonicalT1}

/-! ## (a)-(b) The member-sensitive left inverse — E60 §6, PROVED -/

/-- **The member-sensitive left inverse of `C3` on the upper branch (E60 §6).**
No new acquired input: under the §71 provenance bridge
`PCanonicalPlaceIsMemberIndex`, `C3` reads off `fnPrimeAtRank` at the member's
own zero-side index `nUpperZeroIndex`; `fnPrimeAtRank` is injective
(`thm_canonicalPrimeSequence_injective`) and `nUpperZeroIndex` is injective on
the upper branch (`thm_upperZeroIndex_injective`), so their composite is
injective. -/
theorem thm_centralPrime_injective_of_placeIndex
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    {z₁ z₂ : TUpperNonTrivialZetaZero}
    (h : fnCentralPrime O hT1 z₁ = fnCentralPrime O hT1 z₂) : z₁ = z₂ := by
  rw [thm_C5_centralPrime_eq_anchor hPlace, thm_C5_centralPrime_eq_anchor hPlace] at h
  unfold fnCanonicalAnchorPrime at h
  exact thm_upperZeroIndex_injective (thm_canonicalPrimeSequence_injective h)

/-- **The same left inverse, as a global injectivity statement.** -/
theorem thm_centralPrime_leftInverse_exists
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1) :
    Function.Injective (fun z : TUpperNonTrivialZetaZero => fnCentralPrime O hT1 z) := by
  intro z₁ z₂ h
  exact thm_centralPrime_injective_of_placeIndex hPlace h

/-! ## (c) The single remaining input of the collision route — E60 §3 -/

/-- **Same-height common capture (E60 §3), ACQUIRED.** Two upper members at
exactly the same height share the same central prime. This is the one input
the collision route still needs: together with `PCanonicalPlaceIsMemberIndex`
it implies `RiemannHypothesis` (via `thm_off_impossible_by_collision` below).
E60's 75/75 finite control at the first common stage is empirical
corroboration, never a proof of this proposition. It is not discharged by
this module and carries the same residual mathematical content as any other
acquired RHV2 input. -/
def PSameHeightSameCentralPrime
    (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1) : Prop :=
  ∀ z₁ z₂ : TUpperNonTrivialZetaZero,
    rZeroHeight z₁.1 = rZeroHeight z₂.1 →
      fnCentralPrime O hT1 z₁ = fnCentralPrime O hT1 z₂

/-! ## (d) The collision contradiction -/

/-- **The collision contradiction (E60 §1–§6).** A genuine upper OFF zero and
its functional mirror sit at exactly the same height (reusing the mirror
already built in `Zeta/MirrorSystem.lean`, via
`thm_offCriticalLineUpperZero_hasDistinctSameHeightMirror`), so
`PSameHeightSameCentralPrime` forces their central primes to coincide; the
member-sensitive left inverse (a) then forces the two members themselves to
coincide; but off-criticality gives them as distinct. Contradiction. -/
theorem thm_off_impossible_by_collision
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (hSameHeight : PSameHeightSameCentralPrime O hT1)
    (zOff : TOffCriticalLineUpperZero) : False := by
  obtain ⟨_, _, hDistinct, hOrigPos, hMirrorPos, hHeightEq, _⟩ :=
    thm_offCriticalLineUpperZero_hasDistinctSameHeightMirror zOff
  let zU1 : TUpperNonTrivialZetaZero := ⟨zOffUpperOriginal zOff, hOrigPos⟩
  let zU2 : TUpperNonTrivialZetaZero := ⟨zOffUpperMirror zOff, hMirrorPos⟩
  have hHeight : rZeroHeight zU1.1 = rZeroHeight zU2.1 := hHeightEq.symm
  have hCentralEq : fnCentralPrime O hT1 zU1 = fnCentralPrime O hT1 zU2 :=
    hSameHeight zU1 zU2 hHeight
  have hEqMembers : zU1 = zU2 :=
    thm_centralPrime_injective_of_placeIndex hPlace hCentralEq
  exact hDistinct (Subtype.ext_iff.mp hEqMembers)

/-- **All upper members are central, by collision.** The collision route's
own version of C12: under `placeIndex` and `sameHeight`, no genuine upper zero
can be off the critical line. -/
theorem thm_allUpperCentral_by_collision
    (hPlace : PCanonicalPlaceIsMemberIndex O hT1)
    (hSameHeight : PSameHeightSameCentralPrime O hT1) :
    ∀ z : TUpperNonTrivialZetaZero, rZeroRadialPosition z.1 = 1 / 2 := by
  intro z
  by_contra hOff
  exact thm_off_impossible_by_collision hPlace hSameHeight ⟨z, hOff⟩

/-! ## (f) The auxiliary terminal composition -/

/-- **The collision route's acquired inputs.** Four fields, none inhabited
anywhere in this development: `tower` (C1), `t1` (C3), `placeIndex` (the §71
provenance bridge, M9-PROV — already required by the §34 route), and
`sameHeight` (`PSameHeightSameCentralPrime`, E60 §3). Unlike
`TRHV2AcquiredInput`, this structure needs neither `m9` nor a
transition-nullity token. -/
structure TCollisionRouteAcquiredInput where
  /-- The canonical zeta/Tower output operator (C1). -/
  tower : TZetaCanonicalTowerOperator
  /-- The canonical T1 hypothesis on that operator (C3). -/
  t1 : tower.PCanonicalT1
  /-- The single provenance bridge of §71 (M9-PROV). -/
  placeIndex : PCanonicalPlaceIsMemberIndex tower t1
  /-- The same-height common-capture input of E60 §3. -/
  sameHeight : PSameHeightSameCentralPrime tower t1

/-- **Auxiliary terminal composition of the collision route.** This theorem
does **not** prove `RiemannHypothesis`: `TCollisionRouteAcquiredInput` is not
inhabited anywhere in this development, and none of its four fields is
proved here. It is AUXILIARY and CORROBORATING in the sense of
`docs/RHV2_STRATEGIE_LEAN.md` and of TOUR 3bis of
`docs/RHV2_STRATEGIE_LEAN.md`: the terminal route of
record remains `riemannHypothesis_of_acquiredInput`
(`Master/Definitive/RiemannHypothesis.lean`), built on the §34 two-zero
passage. `RIEMANN_HYPOTHESIS_PROVED = false`. -/
theorem riemannHypothesis_of_collisionRouteInput
    (I : TCollisionRouteAcquiredInput) : RiemannHypothesis :=
  riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
    (thm_allUpperCentral_by_collision I.placeIndex I.sameHeight)

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.thm_centralPrime_injective_of_placeIndex
#check @RHV2Fresh.RHV2Definitive.thm_centralPrime_leftInverse_exists
#check @RHV2Fresh.RHV2Definitive.PSameHeightSameCentralPrime
#check @RHV2Fresh.RHV2Definitive.thm_off_impossible_by_collision
#check @RHV2Fresh.RHV2Definitive.thm_allUpperCentral_by_collision
#check @RHV2Fresh.RHV2Definitive.TCollisionRouteAcquiredInput
#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_collisionRouteInput
