/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalOccurrenceConstraints

/-!
# RHV2 Fresh — M4-EU, entry half: the first incidence after a zero-only reference

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

Mathematical master §49.1 and the Lean master's active appendix §C require, as
step 3 of the obligatory geometric programme, a *general* zero-only entry
operator

    firstIncidenceAfter (z, A)   for every reference `A > 0`,

together with its existence and uniqueness, **before** any particular reference
is proposed as the master's entry event.

This module produces exactly that operator.  It is unconditional geometry of
the member's own Tower: only the member's height `T` and tangential phase `phi`
enter, plus the reference `A`.  No prime, no `primeCount`, no `C3`, no `psi`,
no prime rank occurs anywhere in this file.

## What is produced

* `rEntryParameter z A` — the exact real address threshold `(T log A - phi)/pi`.
* `thm_reference_lt_incidence_iff` — the exact incidence/address dictionary.
* `fnFirstAddressAfter z A` — the constructed entry address `⌊·⌋ + 1`.
* `thm_firstAddressAfter_spec` / `thm_existsUnique_firstAddressAfter` —
  **existence and uniqueness** of the least address strictly to the right of
  `A`, i.e. the entry event of the Tower relative to `A`.
* `thm_firstAddressAfter_predecessor_le` — the entry is genuinely an entry: the
  previous incidence is at or below the reference.
* `thm_firstAddressAfter_one_eq_zero` — the multiplicative origin `A = 1`
  produces address `0`, which reproduces
  `Master/CanonicalEntryOriginCandidate.lean` as a special case of the general
  operator instead of as an isolated coincidence.

The negative audit of that origin candidate against the retired reading used to
live here as section 4.  It was relocated on 2026-09-09 to
`Master/CanonicalEntryOriginRefutation.lean`: a candidate study must not sit
inside a module of the final route, and a statement of the retired law must not
be reachable from the certification surface.  Nothing of the general operator
changed.

This module studies one entry-address normalization only. It does not govern the semantic or mathematical status of `m`. In RHV2, `kappa` and `m` are closed derived coordinates of the same Tower occurrence: entry address and positive incidence-span to the terminal contact. This module cannot reopen or redefine them.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

variable (zZero : TUpperNonTrivialZetaZero)

/-! ## 1. The exact address threshold of a zero-only reference -/

/-- Real address threshold of the reference `A` on the member's own Tower:
`(T log A - phi) / pi`.  Only `T`, `phi` and `A` enter. -/
noncomputable def rEntryParameter (rReference : ℝ) : ℝ :=
  (rZeroHeight zZero.1 * Real.log rReference - rTowerPhase zZero) / Real.pi

/-- **Incidence/address dictionary.**  An integer address lies strictly to the
right of a positive reference exactly when it exceeds the reference's address
threshold. -/
theorem thm_reference_lt_incidence_iff
    {rReference : ℝ} (hRef : 0 < rReference) (kAddress : ℤ) :
    rReference < rTowerIncidence zZero kAddress ↔
      rEntryParameter zZero rReference < (kAddress : ℝ) := by
  have hHeight : 0 < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hPi : 0 < Real.pi := Real.pi_pos
  have hKey :
      rReference < rTowerIncidence zZero kAddress ↔
        Real.log rReference < rTowerLogIncidence zZero kAddress := by
    rw [rTowerIncidence]
    constructor
    · intro h
      have hLog := Real.log_lt_log hRef h
      rwa [Real.log_exp] at hLog
    · intro h
      have hExp := Real.exp_lt_exp.mpr h
      rwa [Real.exp_log hRef] at hExp
  rw [hKey, rTowerLogIncidence, lt_div_iff₀ hHeight, rEntryParameter,
    div_lt_iff₀ hPi]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Contrapositive form: an address at or below the threshold has its incidence
at or below the reference. -/
theorem thm_incidence_le_reference_iff
    {rReference : ℝ} (hRef : 0 < rReference) (kAddress : ℤ) :
    rTowerIncidence zZero kAddress ≤ rReference ↔
      (kAddress : ℝ) ≤ rEntryParameter zZero rReference := by
  rw [← not_lt, ← not_lt, not_iff_not]
  exact thm_reference_lt_incidence_iff zZero hRef kAddress

/-! ## 2. The constructed entry address -/

/-- **The entry operator.**  The least integer address whose incidence is
strictly to the right of the reference. -/
noncomputable def fnFirstAddressAfter (rReference : ℝ) : ℤ :=
  ⌊rEntryParameter zZero rReference⌋ + 1

/-- The constructed address really does lie strictly to the right of the
reference. -/
theorem thm_firstAddressAfter_gt
    {rReference : ℝ} (hRef : 0 < rReference) :
    rReference < rTowerIncidence zZero (fnFirstAddressAfter zZero rReference) := by
  rw [thm_reference_lt_incidence_iff zZero hRef]
  have hFloor := Int.lt_floor_add_one (rEntryParameter zZero rReference)
  rw [fnFirstAddressAfter]
  push_cast
  linarith

/-- The constructed address is minimal with that property. -/
theorem thm_firstAddressAfter_le_of_gt
    {rReference : ℝ} (hRef : 0 < rReference) (kAddress : ℤ)
    (hGt : rReference < rTowerIncidence zZero kAddress) :
    fnFirstAddressAfter zZero rReference ≤ kAddress := by
  rw [thm_reference_lt_incidence_iff zZero hRef] at hGt
  have hFloorLt : ⌊rEntryParameter zZero rReference⌋ < kAddress :=
    Int.floor_lt.mpr (by exact_mod_cast hGt)
  simpa [fnFirstAddressAfter] using hFloorLt

/-- **Entry event, existence half.** -/
theorem thm_firstAddressAfter_spec
    {rReference : ℝ} (hRef : 0 < rReference) :
    rReference < rTowerIncidence zZero (fnFirstAddressAfter zZero rReference) ∧
      ∀ kAddress : ℤ,
        rReference < rTowerIncidence zZero kAddress →
          fnFirstAddressAfter zZero rReference ≤ kAddress :=
  ⟨thm_firstAddressAfter_gt zZero hRef,
    thm_firstAddressAfter_le_of_gt zZero hRef⟩

/-- **Entry event, existence and uniqueness.**  For every zero-only reference
`A > 0` the member's own Tower has exactly one entry address relative to `A`.

This is the entry half of the master's `M4-EU`, produced as a theorem from the
Tower geometry alone. -/
theorem thm_existsUnique_firstAddressAfter
    {rReference : ℝ} (hRef : 0 < rReference) :
    ∃! kAddress : ℤ,
      rReference < rTowerIncidence zZero kAddress ∧
        ∀ jAddress : ℤ,
          rReference < rTowerIncidence zZero jAddress → kAddress ≤ jAddress := by
  refine ⟨fnFirstAddressAfter zZero rReference,
    thm_firstAddressAfter_spec zZero hRef, ?_⟩
  rintro kAddress ⟨hGt, hMin⟩
  have hLe₁ := hMin _ (thm_firstAddressAfter_gt zZero hRef)
  have hLe₂ := thm_firstAddressAfter_le_of_gt zZero hRef kAddress hGt
  omega

/-- The entry is a genuine entry: the previous incidence has not yet passed the
reference. -/
theorem thm_firstAddressAfter_predecessor_le
    {rReference : ℝ} (hRef : 0 < rReference) :
    rTowerIncidence zZero (fnFirstAddressAfter zZero rReference - 1) ≤
      rReference := by
  rw [thm_incidence_le_reference_iff zZero hRef]
  have := Int.floor_le (rEntryParameter zZero rReference)
  simpa [fnFirstAddressAfter] using this

/-- The entry operator is monotone in its reference: a larger reference never
produces an earlier entry. -/
theorem thm_firstAddressAfter_monotone
    {rLeft rRight : ℝ} (hLeft : 0 < rLeft) (hLe : rLeft ≤ rRight) :
    fnFirstAddressAfter zZero rLeft ≤ fnFirstAddressAfter zZero rRight := by
  have hRight : 0 < rRight := lt_of_lt_of_le hLeft hLe
  refine thm_firstAddressAfter_le_of_gt zZero hLeft _ ?_
  exact lt_of_le_of_lt hLe (thm_firstAddressAfter_gt zZero hRight)

/-! ## 3. The multiplicative origin `A = 1` as one instance of the operator -/

/-- At the multiplicative origin the address threshold is `-phi/pi`. -/
theorem thm_entryParameter_one :
    rEntryParameter zZero 1 = -(rTowerPhase zZero) / Real.pi := by
  rw [rEntryParameter, Real.log_one, mul_zero]
  ring_nf

/-- **The origin candidate is the operator at `A = 1`.**  Address `0` is the
Tower's entry relative to the multiplicative origin. -/
theorem thm_firstAddressAfter_one_eq_zero :
    fnFirstAddressAfter zZero 1 = 0 := by
  have hPi : 0 < Real.pi := Real.pi_pos
  have hPhasePos : 0 < rTowerPhase zZero := thm_rTowerPhase_positive zZero
  have hPhaseLt : rTowerPhase zZero < Real.pi := thm_rTowerPhase_lt_pi zZero
  have hParam : rEntryParameter zZero 1 = -(rTowerPhase zZero) / Real.pi :=
    thm_entryParameter_one zZero
  have hLow : (-1 : ℝ) ≤ -(rTowerPhase zZero) / Real.pi := by
    rw [le_div_iff₀ hPi]; linarith
  have hHigh : -(rTowerPhase zZero) / Real.pi < 0 := by
    rw [div_neg_iff]
    exact Or.inr ⟨by linarith, hPi⟩
  have hFloor : ⌊rEntryParameter zZero 1⌋ = -1 := by
    rw [hParam]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
  simp [fnFirstAddressAfter, hFloor]

/-! Surface audit. -/

#check thm_reference_lt_incidence_iff
#check fnFirstAddressAfter
#check thm_existsUnique_firstAddressAfter
#check thm_firstAddressAfter_predecessor_le
#check thm_firstAddressAfter_one_eq_zero

end RHV2Fresh
