/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.Definitive.CollisionRoute

/-!
# RHV2 Definitive — Tour 4: the state is existential, not a free datum

Authority: RHV2 V3 masters — `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, `docs/RHV2_STRATEGIE_LEAN.md`.

## 4.1 What the mathematical master says

`kappa(rho) : ℤ` and `m(rho) : ℕ`, `m(rho) > 0`, are components of the
**same already-closed canonical state** attached to a genuine member. They
are never free parameters, never prime selectors, never references to search
for, and never the output of a Lean-side optimisation. No prime, no rank, no
midpoint and no counting may ever be used to choose `(kappa, m, C-, C+)`.

```text
T1_MASTER_STATUS   = CLOSED / ACQUIRED
T1_LEAN_OBLIGATION = PRODUCE_THE_CLOSED_BODY
```

## 4.2 The defect this file removes

Before this file, every downstream theorem of `Master/Definitive/*` was
stated `∀ O : TZetaCanonicalTowerOperator, ...`: the operator was a free,
universally-quantified datum threaded through the whole chain. The master
gives the state as **existing and attached to the member**, not as a
universally-quantified parameter a caller must supply from outside. The
defect was the quantifier, never the mathematics.

## 4.3 The correction

`PMemberCarriesCanonicalStateAtItsPlace` reads §69 (count-one) and §71
(place identification) on the member's own grid: for every genuine member
`z` there **exists** an entry address `k` and a positive stage count `m` such
that the half-open cell `(rTowerRay z k, rTowerRay z (k+m)]` — written from
`beta` and `T` alone, via `rTowerRay`, exactly the master's §68 formula
`exp((phi+k*pi)/T)` — contains exactly one prime, and that prime is the
member's own canonical anchor `fnPrimeAtRank (nUpperZeroIndex z.1)`.

**CORRECTION (Tour 7).** An earlier version of this comment argued that the
prime and the rank "cannot influence the choice of `k` and `m` because they
appear after the quantifiers". That argument is withdrawn: the syntactic
order of quantifiers inside a `Prop` does not establish causal independence.
`Classical.choose` is applied to the *whole* property, the identification of
the captured prime with `fnPrimeAtRank (nUpperZeroIndex z.1)` included.
`PMemberCarriesCanonicalStateAtItsPlace` therefore still bundles the
mathematical burden of state production **together with** T1 (count one) and
the place identification. It reduces the number of formal fields; it does
not produce C1, T1 or `placeIndex` from geometry alone.

`thm_towerOperator_t1_placeIndex_of_memberState` then produces, from a single
inhabitant of this Prop, an operator `O`, a proof `hT1 : O.PCanonicalT1` and a
proof of `PCanonicalPlaceIsMemberIndex O hT1` — the two entries that used to
be carried as separate free fields of `TRHV2AcquiredInput` /
`TCollisionRouteAcquiredInput`.

Effect on the two routes:

```text
route §34         5 entries -> 3 : memberState, m9, nullityToken
route collision   4 entries -> 2 : memberState, sameHeight
```

## 4.4 The exact limitation, without euphemism

`Classical.choose` applied to `h z` produces **A** state with the required
properties, **not THE** canonical state of master §68. This file does
**not** establish uniqueness of the canonical state, and this construction
must **never** be reported as "C1 produced". What is removed here is exact
and nothing more:

```text
SUPPRIME    : O is a free, universally-quantified datum
NON PROUVE  : the chosen state is THE canonical state of §68
              (uniqueness of the canonical state is not established)
NON PROUVE  : C1, T1 or placeIndex from the zero-side geometry alone
              (Tour 7 correction: PMemberCarriesCanonicalStateAtItsPlace
               still carries state production + T1 + place together)
```

## 4.5 The upstream obligation that remains, in master order (Tour 7)

The genuine obligation of §§68–69 is the causal chain, in this order and no
other:

```text
genuine zero
-> zero-only canonical state
-> kappa, m
-> contacts C-, C+
-> terminal cell
-> ONLY THEN T1 (prime count = 1)
-> ONLY THEN C3, rank, place
```

`PMemberCarriesCanonicalStateAtItsPlace` collapses the last three arrows into
one acquired statement. No new semantic law for `kappa` or `m` is required here. They are closed derived coordinates of the canonical Tower occurrence: `kappa` indexes the entry ray and `m>0` counts the incidence steps to the terminal ray. This module only exposes their Lean projections and must not reopen their mathematical status.

This is legitimate only because every downstream theorem of the active
route consumes `T1` and `placeIndex` alone, never the canonicity of the
state that produced them. Nothing constructed in this file is inhabited:
`PMemberCarriesCanonicalStateAtItsPlace`, `PM9aMidpointIdentity`, the
transition-nullity token and `PSameHeightSameCentralPrime` are all still
acquired, undischarged hypotheses.

```text
RIEMANN_HYPOTHESIS_PROVED = false
```

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

namespace RHV2Definitive

/-! ## 1. The member's own ray, and its bridge to the contacts -/

/-- **The member's own ray (master §68, literal).**
`rTowerRay z k = exp((phi_z + k*pi)/T_z)`. This is not a new formula: it is
`rTowerIncidence` under the master's own name, so that the bridge to
`contactMinus`/`contactPlus` below holds at the definitional level and is
never re-derived. -/
noncomputable def rTowerRay (z : TUpperNonTrivialZetaZero) (k : ℤ) : ℝ :=
  rTowerIncidence z k

/-- **The entry contact is the ray at the entry address.** Immediate from
`contactMinus_eq_incidence`; stated under the master's `rTowerRay` name so
that `PMemberCarriesCanonicalStateAtItsPlace` below can be read directly
against `contactMinus`/`contactPlus`. -/
theorem thm_towerRay_eq_contactMinus
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) :
    O.contactMinus z = rTowerRay z (O.kappa z) :=
  O.contactMinus_eq_incidence z

/-- **The terminal contact is the ray at the terminal address `kappa + m`.**
Immediate from `contactPlus_eq_incidence`, since `O.terminalAddress z`
unfolds to `O.kappa z + O.span z` by definition. -/
theorem thm_towerRay_eq_contactPlus
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero) :
    O.contactPlus z = rTowerRay z (O.kappa z + (O.span z : ℤ)) :=
  O.contactPlus_eq_incidence z

/-! ## 2. The acquired statement of §68 + §69 + §71 on the member itself -/

/-- **§68-69+§71 read on the member's own state.**

The member carries a state whose cell contains exactly one canonical prime,
and that prime is exactly the one fixed by the member's own zero-side place
(`fnCanonicalAnchorPrime` / `fnPrimeAtRank (nUpperZeroIndex z.1)`). `k` and
`m` are existentially quantified and the cell is written from `rTowerRay`
alone, i.e. from `beta` and `T` of the member alone. **Tour 7 correction:**
that syntactic shape is *not* a proof that the prime and rank do not
influence `k` and `m` — `Classical.choose` is applied to the whole property,
identification included, so this `Prop` still bundles state production, T1
and the place identification. This proposition is exactly
the conjunction of the master's §69 count-one theorem and the §71 place
identification, read on the member itself rather than on a universally
supplied operator. It is ACQUIRED, not proved here. -/
def PMemberCarriesCanonicalStateAtItsPlace : Prop :=
  ∀ z : TUpperNonTrivialZetaZero,
    ∃ (k : ℤ) (m : ℕ), 0 < m ∧
      ∀ p : ℕ,
        (Nat.Prime p ∧ rTowerRay z k < (p : ℝ) ∧
            (p : ℝ) ≤ rTowerRay z (k + (m : ℤ)))
          ↔ p = fnPrimeAtRank (nUpperZeroIndex z.1)

/-! ## 3. The producer: existential state -> operator, T1, placeIndex

`Classical.choose` extracts, from each `h z`, ONE entry address and ONE
positive stage count satisfying the required cell property; threading those
choices over `z` builds an operator. The three lemmas below unpack exactly
what that buys, and no more. -/

/-- **The operator obtained by choice from a member-state witness.** Its
`kappa`/`span` coordinates at each `z` are exactly the entry address and
stage count `Classical.choose` extracts from `h z` — **a** state with the
required properties, not asserted to be **the** canonical state of §68. -/
noncomputable def fnTowerOperatorOfMemberState
    (h : PMemberCarriesCanonicalStateAtItsPlace) : TZetaCanonicalTowerOperator where
  kappa := fun z => (h z).choose
  span := fun z => (h z).choose_spec.choose
  span_pos := fun z => (h z).choose_spec.choose_spec.1

/-- **The chosen operator's cell membership condition, unpacked.** A direct
restatement of `h z`'s inner `∀ p, ... ↔ ...` clause through the bridge
lemmas `thm_towerRay_eq_contactMinus`/`thm_towerRay_eq_contactPlus`, so that
it reads on `contactMinus`/`contactPlus` rather than on the raw rays. -/
theorem thm_towerOperatorOfMemberState_cell_iff
    (h : PMemberCarriesCanonicalStateAtItsPlace)
    (z : TUpperNonTrivialZetaZero) (p : ℕ) :
    (Nat.Prime p ∧
        (fnTowerOperatorOfMemberState h).contactMinus z < (p : ℝ) ∧
        (p : ℝ) ≤ (fnTowerOperatorOfMemberState h).contactPlus z)
      ↔ p = fnPrimeAtRank (nUpperZeroIndex z.1) := by
  rw [thm_towerRay_eq_contactMinus (fnTowerOperatorOfMemberState h) z,
    thm_towerRay_eq_contactPlus (fnTowerOperatorOfMemberState h) z]
  exact (h z).choose_spec.choose_spec.2 p

/-- **T1 on the chosen operator.** Existence and uniqueness of the prime of
the member's own cell are exactly the two halves of
`thm_towerOperatorOfMemberState_cell_iff`. -/
theorem thm_towerOperatorOfMemberState_t1
    (h : PMemberCarriesCanonicalStateAtItsPlace) :
    (fnTowerOperatorOfMemberState h).PCanonicalT1 := by
  rw [(fnTowerOperatorOfMemberState h).canonicalT1_iff_existsUnique]
  intro z
  exact ⟨fnPrimeAtRank (nUpperZeroIndex z.1),
    (thm_towerOperatorOfMemberState_cell_iff h z _).mpr rfl,
    fun q hq => (thm_towerOperatorOfMemberState_cell_iff h z q).mp hq⟩

/-- **The single provenance bridge, on the chosen operator.** The central
prime's canonical rank of the chosen operator is exactly the member's own
zero-side index. Derived from `thm_towerOperatorOfMemberState_cell_iff`
together with the uniqueness half of T1 (`prime_in_cell_eq_c3`) and the
injectivity of `fnPrimeAtRank` (`thm_canonicalPrimeSequence_injective`); no
new acquired input beyond `h`. -/
theorem thm_towerOperatorOfMemberState_placeIndex
    (h : PMemberCarriesCanonicalStateAtItsPlace) :
    PCanonicalPlaceIsMemberIndex (fnTowerOperatorOfMemberState h)
      (thm_towerOperatorOfMemberState_t1 h) := by
  unfold PCanonicalPlaceIsMemberIndex nCentralPrimeRank
  intro z
  have hSpecPrime :
      Nat.Prime (fnPrimeAtRank (nUpperZeroIndex z.1)) ∧
        (fnTowerOperatorOfMemberState h).contactMinus z <
          ((fnPrimeAtRank (nUpperZeroIndex z.1) : ℕ) : ℝ) ∧
        ((fnPrimeAtRank (nUpperZeroIndex z.1) : ℕ) : ℝ) ≤
          (fnTowerOperatorOfMemberState h).contactPlus z :=
    (thm_towerOperatorOfMemberState_cell_iff h z _).mpr rfl
  have hEq :
      fnPrimeAtRank (nUpperZeroIndex z.1) =
        (fnTowerOperatorOfMemberState h).c3
          (thm_towerOperatorOfMemberState_t1 h) z :=
    (fnTowerOperatorOfMemberState h).prime_in_cell_eq_c3
      (thm_towerOperatorOfMemberState_t1 h) z
      hSpecPrime.1 hSpecPrime.2.1 hSpecPrime.2.2
  rw [(fnTowerOperatorOfMemberState h).c3_eq_primeAtRank
    (thm_towerOperatorOfMemberState_t1 h) z] at hEq
  exact (thm_canonicalPrimeSequence_injective hEq).symm

/-- **The producer (Tour 4 deliverable).** From a single inhabitant of
`PMemberCarriesCanonicalStateAtItsPlace`, an operator, a T1 proof and a
placeIndex proof exist together. `Classical.choose` yields **a** state with
the required properties, **not THE** canonical state of master §68:
uniqueness of the canonical state is **not** established here, and this
theorem must **never** be reported as "C1 produced". What it removes is
exactly that `O` is no longer a free, universally-quantified datum; it is
never a claim that the canonicity of the state has been proved. This is
legitimate only because every downstream theorem of the active route
consumes `T1` and `placeIndex` alone, never the canonicity of the state.
Nothing here is inhabited: `RIEMANN_HYPOTHESIS_PROVED = false`. -/
theorem thm_towerOperator_t1_placeIndex_of_memberState
    (h : PMemberCarriesCanonicalStateAtItsPlace) :
    ∃ (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1),
      PCanonicalPlaceIsMemberIndex O hT1 :=
  ⟨fnTowerOperatorOfMemberState h, thm_towerOperatorOfMemberState_t1 h,
    thm_towerOperatorOfMemberState_placeIndex h⟩

/-! ## 4. The reduced acquired inputs of the two routes -/

/-- **Reduced acquired input for the §34 route (Tour 4).**

Three entries instead of five: `tower`, `t1` and `placeIndex` are no longer
carried as separate free fields of `TRHV2AcquiredInput` — they are produced
from `memberState` alone by `fnTowerOperatorOfMemberState`,
`thm_towerOperatorOfMemberState_t1` and
`thm_towerOperatorOfMemberState_placeIndex`. `nullityToken` is stated only
for the specific operator/T1 pair produced from `memberState`, never
universally quantified over every operator: the reduced structure is no
stronger than what `riemannHypothesis_of_reducedInput` actually consumes.
As with `TRHV2AcquiredInput`, no field here is proved; `memberState`, `m9`
and `nullityToken` all remain acquired, and `nullityToken` in particular
still carries residual RH-strength. -/
structure TRHV2ReducedInput where
  /-- §68-69+§71 read on the member's own state (Tour 4, §4.3). -/
  memberState : PMemberCarriesCanonicalStateAtItsPlace
  /-- The M9a midpoint explicit-formula identity (C4, §11). -/
  m9 : PM9aMidpointIdentity
  /-- The §71/§12 transition-nullity-preservation token, stated only for the
  operator/T1 pair produced from `memberState`. -/
  nullityToken :
    (fnTowerOperatorOfMemberState memberState).PTransitionNullityPreserved
      (thm_towerOperatorOfMemberState_t1 memberState)

/-- **Terminal composition on the reduced §34 input.** Builds the full
`TRHV2AcquiredInput` from the three reduced fields and re-uses
`riemannHypothesis_of_acquiredInput` verbatim. This does **not** prove
`RiemannHypothesis`: `TRHV2ReducedInput` is not inhabited anywhere in this
development. `RIEMANN_HYPOTHESIS_PROVED = false`. -/
theorem riemannHypothesis_of_reducedInput (I : TRHV2ReducedInput) :
    RiemannHypothesis :=
  riemannHypothesis_of_acquiredInput
    { tower := fnTowerOperatorOfMemberState I.memberState
      t1 := thm_towerOperatorOfMemberState_t1 I.memberState
      m9 := I.m9
      placeIndex := thm_towerOperatorOfMemberState_placeIndex I.memberState
      nullityToken := I.nullityToken }

/-- **Reduced acquired input for the E60 collision route (Tour 4).**

Two entries instead of four. `tower`, `t1` and `placeIndex` are obtained by
`Classical.choose` from
`memberState` exactly as for `TRHV2ReducedInput`; `sameHeight` is stated only
for the operator/T1 pair produced from `memberState`. This route is
AUXILIARY and CORROBORATING per `docs/RHV2_STRATEGIE_LEAN.md`; it never replaces
`TRHV2ReducedInput` / `riemannHypothesis_of_acquiredInput`. -/
structure TCollisionReducedInput where
  /-- §68-69+§71 read on the member's own state (Tour 4, §4.3). -/
  memberState : PMemberCarriesCanonicalStateAtItsPlace
  /-- The same-height common-capture input of E60 §3, stated only for the
  operator/T1 pair produced from `memberState`. -/
  sameHeight :
    PSameHeightSameCentralPrime (fnTowerOperatorOfMemberState memberState)
      (thm_towerOperatorOfMemberState_t1 memberState)

/-- **Terminal composition on the reduced collision input.** Builds the full
`TCollisionRouteAcquiredInput` from the two reduced fields and re-uses
`riemannHypothesis_of_collisionRouteInput` verbatim. AUXILIARY and
CORROBORATING per `docs/RHV2_STRATEGIE_LEAN.md`: the terminal route of record remains
`riemannHypothesis_of_reducedInput` / `riemannHypothesis_of_acquiredInput`.
This does **not** prove `RiemannHypothesis`: `TCollisionReducedInput` is not
inhabited anywhere in this development. `RIEMANN_HYPOTHESIS_PROVED = false`. -/
theorem riemannHypothesis_of_collisionReducedInput
    (I : TCollisionReducedInput) : RiemannHypothesis :=
  riemannHypothesis_of_collisionRouteInput
    { tower := fnTowerOperatorOfMemberState I.memberState
      t1 := thm_towerOperatorOfMemberState_t1 I.memberState
      placeIndex := thm_towerOperatorOfMemberState_placeIndex I.memberState
      sameHeight := I.sameHeight }

end RHV2Definitive

end RHV2Fresh

/-! ## Surface audit -/

#check @RHV2Fresh.RHV2Definitive.rTowerRay
#check @RHV2Fresh.RHV2Definitive.thm_towerRay_eq_contactMinus
#check @RHV2Fresh.RHV2Definitive.thm_towerRay_eq_contactPlus
#check @RHV2Fresh.RHV2Definitive.PMemberCarriesCanonicalStateAtItsPlace
#check @RHV2Fresh.RHV2Definitive.fnTowerOperatorOfMemberState
#check @RHV2Fresh.RHV2Definitive.thm_towerOperatorOfMemberState_cell_iff
#check @RHV2Fresh.RHV2Definitive.thm_towerOperatorOfMemberState_t1
#check @RHV2Fresh.RHV2Definitive.thm_towerOperatorOfMemberState_placeIndex
#check @RHV2Fresh.RHV2Definitive.thm_towerOperator_t1_placeIndex_of_memberState
#check @RHV2Fresh.RHV2Definitive.TRHV2ReducedInput
#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_reducedInput
#check @RHV2Fresh.RHV2Definitive.TCollisionReducedInput
#check @RHV2Fresh.RHV2Definitive.riemannHypothesis_of_collisionReducedInput
