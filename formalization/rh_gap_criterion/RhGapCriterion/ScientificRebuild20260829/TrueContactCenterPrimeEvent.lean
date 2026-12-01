/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/

import RhGapCriterion.ScientificRebuild20260828.E44LocalVonMangoldtPivot
import RhGapCriterion.ScientificRebuild20260828.SameEventPivotVonMangoldtContactComposition

/-!
# The true contact pair of a member, its unique center, and the precise prime it points at

`docs/RH_STRATEGIE_SEMANTIQUE.md` is authoritative.  Master §5–§6:

```text
each true member has ONE ordered pair of true contacts;
that pair has a UNIQUE center;
the center belongs to the SAME event and points at the PRECISE prime of that event;
no neighbouring prime, no prime power and no analogous rank may be substituted.
```

`CLAUDE.md` §3 fixes the center as the exact algebraic center

```text
P = (C₋ + C₊)/2.
```

This module represents exactly that, and nothing more.

## What is proved here

* the center is a FUNCTION of the member's contact pair — never an independent free object;
* the contact pair is a geometric progression, so the center factors as
  `contact · stageFactor(gamma, m)` with a strictly positive, member-independent stage factor;
* consequently the center is reflection-invariant EXACTLY on the critical line, so under OFF the
  member and its functional mirror have DISTINCT centers;
* the typed event cell `TrueContactCenterPrimeEventCell`, whose pointing field is the EXACT
  equality `center = p primeIndex` — strictly stronger than
  `E44SelectedPrimePivotCell.pivot_inside`,
  which this module derives rather than assumes;
* the pointed index is UNIQUELY determined (no choice, no nearest-prime selector);
* on that cell: von-Mangoldt position/gap locks, `gnat > 0`, and `EncZ = M`.

## What is NOT proved here

The cell's INHABITATION for an arbitrary genuine member.  That is the exact first missing typed
theorem and it is recorded below as `TrueContactCenterHitsCanonicalPrime`, used as a premise
nowhere in the repository.

## Force audit of every declaration below

```text
USES_RH=false
USES_BETA_HALF=false
USES_FALSE=false
USES_RAW_ZERO_PRIME_RANK_EQUALITY=false
USES_NEAREST_PRIME=false
USES_ARBITRARY_SELECTED_BLOCK=false
USES_PAIR_SENSITIVE_DEFECT_COLUMN=false
CONTACTS_DETERMINE_EVENT_PRIME=true
CONTAINS_TERMINAL_PROPERTY_AS_FIELD=false
```
-/

open Complex Real

noncomputable section

namespace RhGap.ScientificRebuild20260829

open RhGap.ScientificRebuild20260828

/-! ## 1. The center of an ordered contact pair -/

/-- Exact algebraic center of an ordered contact pair, `CLAUDE.md` §3: `P = (C₋ + C₊)/2`.

It is a FUNCTION of the pair.  There is no independent "pivot" object: two members with the same
contact pair necessarily have the same center, by `congrArg`. -/
def contactPairCenter (C : ℝ × ℝ) : ℝ := (C.1 + C.2) / 2

/-- The unique center of the ONE true contact pair of a genuine nontrivial zero. -/
noncomputable def trueContactCenter
    (k : ℤ) (m : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℝ :=
  contactPairCenter (nontrivialContactSignature k m rho)

/-- The center is determined by the contact pair alone: same pair, same center. -/
theorem trueContactCenter_congr
    {k : ℤ} {m : ℕ} {rho sigma : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (h : nontrivialContactSignature k m rho = nontrivialContactSignature k m sigma) :
    trueContactCenter k m rho = trueContactCenter k m sigma :=
  congrArg contactPairCenter h

@[simp] theorem contactSignature_fst
    (k : ℤ) (m : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    (nontrivialContactSignature k m rho).1 = RhGap.trueZeroTangentContact rho k := rfl

@[simp] theorem contactSignature_snd
    (k : ℤ) (m : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    (nontrivialContactSignature k m rho).2 = RhGap.trueZeroTangentStageRight rho k m := rfl

/-! ## 2. Exact geometry of the contact pair -/

/-- The stage-`m` right contact is the left contact scaled by a factor that depends only on the
member's height and on the stage. -/
theorem tangentStageRight_eq_contact_mul
    {beta gamma : ℝ} (hgamma : gamma ≠ 0) (k : ℤ) (m : ℕ) :
    RhGap.tangentStageRight beta gamma k m
      = RhGap.tangentContact beta gamma k * Real.exp ((m : ℝ) * Real.pi / gamma) := by
  unfold RhGap.tangentStageRight RhGap.tangentContact
  rw [← Real.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- Member-independent stage factor: `(1 + e^{m·pi/gamma})/2`. -/
noncomputable def stageFactor (gamma : ℝ) (m : ℕ) : ℝ :=
  (1 + Real.exp ((m : ℝ) * Real.pi / gamma)) / 2

theorem stageFactor_pos (gamma : ℝ) (m : ℕ) : 0 < stageFactor gamma m := by
  unfold stageFactor
  have := Real.exp_pos ((m : ℝ) * Real.pi / gamma)
  linarith

/-- **Exact factorization of the center.**  The center of the member's true contact pair is its
left contact times the stage factor of its own height.  Nothing is averaged and nothing is
approximated. -/
theorem trueContactCenter_eq_contact_mul_stageFactor
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (k : ℤ) (m : ℕ) :
    trueContactCenter k m rho
      = RhGap.trueZeroTangentContact rho k * stageFactor (rho : ℂ).im m := by
  have hgamma : (rho : ℂ).im ≠ 0 := RhGap.nontrivial_zeta_zero_im_ne_zero rho.property
  unfold trueContactCenter contactPairCenter stageFactor
  rw [contactSignature_fst, contactSignature_snd]
  unfold RhGap.trueZeroTangentStageRight RhGap.trueZeroTangentContact
  rw [tangentStageRight_eq_contact_mul hgamma]
  ring

theorem trueContactCenter_pos
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (k : ℤ) (m : ℕ) :
    0 < trueContactCenter k m rho := by
  rw [trueContactCenter_eq_contact_mul_stageFactor]
  exact mul_pos (RhGap.tangentContact_pos _ _ _) (stageFactor_pos _ _)

/-- On a positive-height member with a positive stage the contact pair is strictly ordered. -/
theorem contact_lt_stageRight
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : ℂ).im) {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    RhGap.trueZeroTangentContact rho k < RhGap.trueZeroTangentStageRight rho k m := by
  have hgne : (rho : ℂ).im ≠ 0 := ne_of_gt hgamma
  unfold RhGap.trueZeroTangentStageRight RhGap.trueZeroTangentContact
  rw [tangentStageRight_eq_contact_mul hgne]
  have hL : 0 < RhGap.tangentContact (rho : ℂ).re (rho : ℂ).im k :=
    RhGap.tangentContact_pos _ _ _
  have hexp : 1 < Real.exp ((m : ℝ) * Real.pi / (rho : ℂ).im) := by
    have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm
    exact Real.one_lt_exp_iff.mpr (by positivity)
  nlinarith

/-- The center lies STRICTLY between the two true contacts. -/
theorem trueContactCenter_strictly_between
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : ℂ).im) {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    RhGap.trueZeroTangentContact rho k < trueContactCenter k m rho
      ∧ trueContactCenter k m rho < RhGap.trueZeroTangentStageRight rho k m := by
  have h := contact_lt_stageRight rho hgamma hm k
  unfold trueContactCenter contactPairCenter
  rw [contactSignature_fst, contactSignature_snd]
  constructor <;> linarith

/-! ## 3. The center is a member-faithful observable -/

/-- **The center sees beta.**  Member and functional mirror share the height, hence the stage
factor, so their centers coincide EXACTLY on the critical line.  Master §5: same height does NOT
give same contacts, and therefore does not give the same center either. -/
theorem trueContactCenter_eq_mirror_iff_critical
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : ℂ).im) (k : ℤ) (m : ℕ) :
    trueContactCenter k m rho = trueContactCenter k m (RhGap.reflectConjZero rho)
      ↔ (rho : ℂ).re = 1 / 2 := by
  rw [trueContactCenter_eq_contact_mul_stageFactor,
    trueContactCenter_eq_contact_mul_stageFactor,
    RhGap.reflectConjZero_im]
  constructor
  · intro h
    have hcontacts :
        RhGap.trueZeroTangentContact rho k
          = RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) k :=
      mul_right_cancel₀ (ne_of_gt (stageFactor_pos (rho : ℂ).im m)) h
    exact (RhGap.trueZeroTangentContact_eq_mirror_iff_critical rho hgamma k).mp hcontacts
  · intro hhalf
    have hcontacts :
        RhGap.trueZeroTangentContact rho k
          = RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) k :=
      (RhGap.trueZeroTangentContact_eq_mirror_iff_critical rho hgamma k).mpr hhalf
    rw [hcontacts]

/-- Under OFF the two same-height members have DISTINCT centers. -/
theorem trueOffline_center_ne_mirror_center
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hgamma : 0 < (rho : ℂ).im)
    (hoff : (rho : ℂ).re ≠ 1 / 2) (k : ℤ) (m : ℕ) :
    trueContactCenter k m rho ≠ trueContactCenter k m (RhGap.reflectConjZero rho) := by
  intro h
  exact hoff ((trueContactCenter_eq_mirror_iff_critical rho hgamma k m).mp h)

/-! ## 4. The true contact-center prime event cell -/

/-- **`TrueContactCenterPrimeEventCell`.**  One genuine nontrivial zero, its ONE true contact
pair at index `k` and stage `m`, the unique center of that pair, and the PRECISE canonical prime
that this center points at.

The pointing field is an EXACT equality.  It is strictly stronger than
`E44SelectedPrimePivotCell.pivot_inside`, which §4 below derives from it.

The structure has no RH field, no nullity field, no `beta = 1/2` field and no mirror-equality
field.  It fixes no prime block by hand: the index is forced by the center. -/
structure TrueContactCenterPrimeEventCell
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (k : ℤ) (m : ℕ) where
  /-- Positive stage: the contact pair is a genuine ordered pair. -/
  stage_pos : 1 ≤ m
  /-- Upper representative of the quartet. -/
  gamma_pos : 0 < (rho : ℂ).im
  /-- The contact cell sits where the von-Mangoldt locks apply. -/
  left_ge_two : 2 ≤ RhGap.trueZeroTangentContact rho k
  /-- The canonical prime index pointed at by the center. -/
  primeIndex : ℕ
  /-- The event column is placed in the region `n ≥ 2`, the same convention as the historical
  junction; it is a placement convention, not a selection of the column. -/
  primeIndex_ge_two : 2 ≤ primeIndex
  /-- **The pointing.**  The exact center of the member's true contact pair IS this canonical
  prime.  No nearest prime, no prime inside an interval, no rank matching. -/
  center_eq_prime : trueContactCenter k m rho = (RhGap.p primeIndex : ℝ)

namespace TrueContactCenterPrimeEventCell

variable {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} {k : ℤ} {m : ℕ}
  (C : TrueContactCenterPrimeEventCell rho k m)

include C

/-- **No choice is involved.**  The center determines the pointed index uniquely: two event cells
for the same member, contact index and stage carry the SAME prime index. -/
theorem primeIndex_unique (D : TrueContactCenterPrimeEventCell rho k m) :
    C.primeIndex = D.primeIndex := by
  have h : (RhGap.p C.primeIndex : ℝ) = (RhGap.p D.primeIndex : ℝ) := by
    rw [← C.center_eq_prime, ← D.center_eq_prime]
  have hnat : RhGap.p C.primeIndex = RhGap.p D.primeIndex := by exact_mod_cast h
  exact RhGap.p_strictMono.injective hnat

/-- The pointed object is a genuine canonical prime, never a prime power. -/
theorem event_prime_isPrime : Nat.Prime (RhGap.p C.primeIndex) :=
  RhGap.p_prime C.primeIndex

/-- The right contact is also in the von-Mangoldt region. -/
theorem right_ge_two : 2 ≤ RhGap.trueZeroTangentStageRight rho k m := by
  have hb := trueContactCenter_strictly_between rho C.gamma_pos C.stage_pos k
  linarith [C.left_ge_two, hb.1, hb.2]

/-- The center — hence the event prime — lies strictly inside the member's own contact cell. -/
theorem event_prime_strictly_inside :
    RhGap.trueZeroTangentContact rho k < (RhGap.p C.primeIndex : ℝ)
      ∧ (RhGap.p C.primeIndex : ℝ) < RhGap.trueZeroTangentStageRight rho k m := by
  have hb := trueContactCenter_strictly_between rho C.gamma_pos C.stage_pos k
  rw [C.center_eq_prime] at hb
  exact hb

/-- **Strengthening, not duplication.**  Every true contact-center event cell IS an
`E44SelectedPrimePivotCell`; the converse fails, because `pivot_inside` allows any prime of the
cell whereas the center pins exactly one. -/
def toSelectedPivotCell : E44SelectedPrimePivotCell rho k m where
  primeIndex := C.primeIndex
  stage_pos := C.stage_pos
  left_ge_two := C.left_ge_two
  pivot_inside := C.event_prime_strictly_inside

@[simp] theorem toSelectedPivotCell_primeIndex :
    C.toSelectedPivotCell.primeIndex = C.primeIndex := rfl

/-- The same contact pair recovers the member's actual height. -/
theorem recovers_gamma :
    RhGap.e44RecoveredGamma
      (RhGap.trueZeroTangentContact rho k)
      (RhGap.trueZeroTangentStageRight rho k m) m = (rho : ℂ).im :=
  C.toSelectedPivotCell.recovers_gamma

/-- The same contact pair recovers the member's actual real coordinate. -/
theorem recovers_beta :
    RhGap.e44TangentRecoveredBeta
      (RhGap.trueZeroTangentContact rho k)
      (RhGap.trueZeroTangentStageRight rho k m) m = (rho : ℂ).re :=
  C.toSelectedPivotCell.recovers_beta

/-! ### Arithmetic side of the SAME event -/

/-- The zero channel reconstructs the event prime's position exactly. -/
theorem vonMangoldt_event_position :
    RhGap.zerosPrimePosition C.primeIndex = RhGap.p C.primeIndex :=
  RhGap.zeros_prime_positions_eq_prime_positions C.primeIndex

/-- The zero channel reconstructs the event cell's canonical gap exactly. -/
theorem vonMangoldt_event_gap :
    RhGap.zerosPrimeGap C.primeIndex = RhGap.gnat C.primeIndex :=
  RhGap.zeros_prime_gaps_eq_prime_gaps C.primeIndex

/-- Master §11 on the event cell: the canonical consecutive-prime gap is strictly positive. -/
theorem event_gap_pos : 0 < RhGap.gnat C.primeIndex :=
  RhGap.gnat_pos C.primeIndex

/-- The one-column canonical prime block of the SAME event. -/
def eventBlock : RhGap.SelectedPrimeBlock where
  pStart := C.primeIndex
  pLen := 1
  start_ge_two := C.primeIndex_ge_two
  len_pos := by norm_num

@[simp] theorem eventBlock_start : C.eventBlock.pStart = C.primeIndex := rfl
@[simp] theorem eventBlock_length : C.eventBlock.pLen = 1 := rfl

/-- **`EncZ = M` on the true event cell.**  The prime grammar reconstructed from the canonical
zero SOURCE agrees with the canonical prime grammar on the block that the member's own contact
center points at. -/
theorem encZ_eq_M_on_event_block :
    RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource C.primeIndex 1
      = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat C.primeIndex 1 :=
  RhGap.encodeZeroGrammar_canonical_eq_prime_grammar _ _

/-- The selected `EncZ` cell of the true event block. -/
def eventEncZCell : ℕ :=
  (RhGap.encodeZeroGrammar RhGap.canonicalZetaZeroSource C.primeIndex 1).gaps ⟨0, by omega⟩

theorem eventEncZCell_eq_gnat : C.eventEncZCell = RhGap.gnat C.primeIndex := by
  unfold eventEncZCell
  simp only [RhGap.encodeZeroGrammar, RhGap.completeGrammarBlockOf]
  rw [RhGap.sourcePrimeGap_canonical]
  exact RhGap.zeros_prime_gaps_eq_prime_gaps _

theorem eventEncZCell_pos : 0 < C.eventEncZCell := by
  rw [C.eventEncZCell_eq_gnat]
  exact C.event_gap_pos

/-! ### The contact cell really contains the event prime -/

/-- The member's own contact cell contains at least the event prime: its arithmetic prime-count
increment is at least one.  This is a genuine local arithmetic consequence of the pointing, and it
does NOT identify the contact cell's Chebyshev increment with the event cell's. -/
theorem contactCell_contains_event_prime :
    (1 : ℝ) ≤ localArithmeticPrimeCountIncrement
      (RhGap.trueZeroTangentContact rho k)
      (RhGap.trueZeroTangentStageRight rho k m) := by
  obtain ⟨hlt, hgt⟩ := C.event_prime_strictly_inside
  have hL0 : (0 : ℝ) ≤ RhGap.trueZeroTangentContact rho k := by linarith [C.left_ge_two]
  have hfloorL : ⌊RhGap.trueZeroTangentContact rho k⌋₊ < RhGap.p C.primeIndex := by
    have hle : (⌊RhGap.trueZeroTangentContact rho k⌋₊ : ℝ)
        ≤ RhGap.trueZeroTangentContact rho k := Nat.floor_le hL0
    exact_mod_cast lt_of_le_of_lt hle hlt
  have hfloorR : RhGap.p C.primeIndex ≤ ⌊RhGap.trueZeroTangentStageRight rho k m⌋₊ :=
    Nat.le_floor (le_of_lt hgt)
  have hleft : RhGap.piCount ⌊RhGap.trueZeroTangentContact rho k⌋₊ ≤ C.primeIndex :=
    RhGap.piCount_lt_p hfloorL
  have hright : C.primeIndex + 1
      ≤ RhGap.piCount ⌊RhGap.trueZeroTangentStageRight rho k m⌋₊ := by
    have hmono : RhGap.piCount (RhGap.p C.primeIndex)
        ≤ RhGap.piCount ⌊RhGap.trueZeroTangentStageRight rho k m⌋₊ := by
      unfold RhGap.piCount
      exact Nat.count_monotone Nat.Prime (by omega)
    rw [RhGap.piCount_p] at hmono
    exact hmono
  unfold localArithmeticPrimeCountIncrement RhGap.piReal
  have : (C.primeIndex : ℝ) + 1
      ≤ (RhGap.piCount ⌊RhGap.trueZeroTangentStageRight rho k m⌋₊ : ℝ) := by
    exact_mod_cast hright
  have hl : (RhGap.piCount ⌊RhGap.trueZeroTangentContact rho k⌋₊ : ℝ)
      ≤ (C.primeIndex : ℝ) := by exact_mod_cast hleft
  linarith

/-! ### Tour-window identification -/

/-- If the center additionally falls inside a two-transition Tour window, the prime it points at
is exactly that window's unique central prime.  This composes the existing uniqueness theorem; the
window is supplied by the Tour, never derived from the center. -/
theorem event_prime_eq_tourPivot
    {n : ℕ}
    (hL : (RhGap.p n : ℝ) < trueContactCenter k m rho)
    (hR : trueContactCenter k m rho < (RhGap.p (n + 2) : ℝ)) :
    RhGap.p C.primeIndex = tourPivotPrime n := by
  rw [C.center_eq_prime] at hL hR
  exact tourPivotPrime_unique C.event_prime_isPrime (by exact_mod_cast hL) (by exact_mod_cast hR)

end TrueContactCenterPrimeEventCell

/-! ## 5. Force audit -/

/-- The pointing constraint SHAPE is satisfiable by an ordered pair of reals, so the field
`center_eq_prime` hides no `RiemannHypothesis`, no `beta = 1/2` and no `False`. -/
theorem contactPairCenter_pointing_shape_satisfiable (N : ℕ) :
    ∃ C : ℝ × ℝ, C.1 < C.2 ∧ contactPairCenter C = (RhGap.p N : ℝ) := by
  refine ⟨((RhGap.p N : ℝ) - 1, (RhGap.p N : ℝ) + 1), by linarith, ?_⟩
  unfold contactPairCenter
  ring

/-- **Strength audit, not a closure.**  A member and its functional mirror can only point at the
SAME event prime on the critical line.  The hypothesis is exactly the historical
`ReflectionSameE44Pivot` bridge, restricted to center-derived pivots; the theorem shows that this
bridge is incompatible with OFF, so the center-derived event prime is a MEMBER-indexed object and
may never be used as a shared pair pivot. -/
theorem critical_of_shared_center_event_prime
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} {k : ℤ} {m : ℕ}
    (C : TrueContactCenterPrimeEventCell rho k m)
    (D : TrueContactCenterPrimeEventCell (RhGap.reflectConjZero rho) k m)
    (hshared : C.primeIndex = D.primeIndex) :
    (rho : ℂ).re = 1 / 2 := by
  have hcenters :
      trueContactCenter k m rho = trueContactCenter k m (RhGap.reflectConjZero rho) := by
    rw [C.center_eq_prime, D.center_eq_prime, hshared]
  exact (trueContactCenter_eq_mirror_iff_critical rho C.gamma_pos k m).mp hcenters

/-- Contrapositive form: under OFF the two same-height members point at DIFFERENT event primes. -/
theorem offline_center_event_primes_distinct
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} {k : ℤ} {m : ℕ}
    (C : TrueContactCenterPrimeEventCell rho k m)
    (D : TrueContactCenterPrimeEventCell (RhGap.reflectConjZero rho) k m)
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    C.primeIndex ≠ D.primeIndex := by
  intro hshared
  exact hoff (critical_of_shared_center_event_prime C D hshared)

/-! ## 6. The exact first missing typed theorem

The whole chain above is unconditional.  What is NOT available is the INHABITATION of the event
cell for an arbitrary genuine member: that the member's own contact geometry admits a contact
index and a stage whose exact center lands on a canonical prime.

It is recorded as a named proposition and is used as a premise NOWHERE in the repository. -/

/-- **EXACT_FIRST_MISSING_TYPED_THEOREM.**  For a genuine nontrivial zero of positive height there
exist a contact index `k`, a positive stage `m` and a canonical prime index `N ≥ 2` such that the
member's contact cell lies in the von-Mangoldt region and the exact center of its true contact pair
IS `p N`.

Non-terminal by inspection of the statement: it mentions no `beta`, no mirror, no nullity, no
grammar entry and no `RiemannHypothesis`; it constrains only the member's own contact geometry
against the canonical prime sequence, and it remains an open statement of the same shape on the
critical line. -/
def TrueContactCenterHitsCanonicalPrime
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : Prop :=
  0 < (rho : ℂ).im →
    ∃ (k : ℤ) (m N : ℕ),
      1 ≤ m ∧ 2 ≤ N
        ∧ 2 ≤ RhGap.trueZeroTangentContact rho k
        ∧ trueContactCenter k m rho = (RhGap.p N : ℝ)

/-- The missing theorem is EXACTLY what the event cell needs: nothing else is required. -/
theorem trueContactCenterPrimeEventCell_of_hit
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}
    (hgamma : 0 < (rho : ℂ).im)
    (hhit : TrueContactCenterHitsCanonicalPrime rho) :
    ∃ (k : ℤ) (m : ℕ), Nonempty (TrueContactCenterPrimeEventCell rho k m) := by
  obtain ⟨k, m, N, hm, hN, hleft, hcenter⟩ := hhit hgamma
  exact ⟨k, m, ⟨{
    stage_pos := hm
    gamma_pos := hgamma
    left_ge_two := hleft
    primeIndex := N
    primeIndex_ge_two := hN
    center_eq_prime := hcenter
  }⟩⟩

/-! ## 7. The local contact / prime-cell compatibility boundary, restated on the true event

`ScientificRebuild20260828/LocalGapVonMangoldtContactSpine.lean` states the first missing local
weld on the PAIR-SENSITIVE DEFECT column.  The corrected statement is on the true event column.
It is defined here and proved NOWHERE; §4 above supplies only the strictly weaker count fact. -/

/-- Corrected `LocalContactPrimeCellCompatibility`: the member's own contact cell and the cell of
the prime its center points at carry the same Chebyshev increment. -/
def TrueEventContactPrimeCellCompatibility
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} {k : ℤ} {m : ℕ}
    (C : TrueContactCenterPrimeEventCell rho k m) : Prop :=
  RhGap.e44DeltaPsi
      (RhGap.trueZeroTangentContact rho k)
      (RhGap.trueZeroTangentStageRight rho k m)
    = RhGap.e44DeltaPsi (RhGap.p C.primeIndex : ℝ) (RhGap.p (C.primeIndex + 1) : ℝ)

/-- **Not a parallel duplicate: the canonical upgrade of the existing boundary.**  Whenever a real
object state and a true contact-center event cell share the same contact index, stage and prime
column, the historical `LocalContactPrimeCellCompatibility` and the corrected
`TrueEventContactPrimeCellCompatibility` are the SAME proposition.  The only change is which
column the boundary is stated on: the historical one uses the stored pair-sensitive defect column,
the corrected one uses the prime the member's own contact center points at. -/
theorem trueEventCompatibility_eq_localCompatibility
    {T : ℝ} (S : RealObjectBoundaryState T)
    (C : TrueContactCenterPrimeEventCell S.zero S.contactIndex S.stage)
    (hcol : localPrimeIndex S = C.primeIndex) :
    LocalContactPrimeCellCompatibility S ↔ TrueEventContactPrimeCellCompatibility C := by
  unfold LocalContactPrimeCellCompatibility TrueEventContactPrimeCellCompatibility
    localPrimeDeltaPsi localPrimeLeft localPrimeRight localContactLeft localContactRight
  rw [hcol]

/-- What the pointing DOES give on that boundary: the complete zero channel reads the member's own
contact cell exactly, and that cell contains the event prime.  The Chebyshev equality above is
strictly stronger and is not derived. -/
theorem trueEvent_contactCell_exact_readout
    {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}} {k : ℤ} {m : ℕ}
    (C : TrueContactCenterPrimeEventCell rho k m) :
    RhGap.e44RecoveredDeltaPsi
        (RhGap.trueZeroTangentContact rho k)
        (RhGap.trueZeroTangentStageRight rho k m)
      = (RhGap.e44DeltaPsi
          (RhGap.trueZeroTangentContact rho k)
          (RhGap.trueZeroTangentStageRight rho k m) : ℂ)
    ∧ (1 : ℝ) ≤ localArithmeticPrimeCountIncrement
        (RhGap.trueZeroTangentContact rho k)
        (RhGap.trueZeroTangentStageRight rho k m) :=
  ⟨vonMangoldt_local_psi_lock C.left_ge_two C.right_ge_two,
    C.contactCell_contains_event_prime⟩

end RhGap.ScientificRebuild20260829

#print axioms RhGap.ScientificRebuild20260829.trueContactCenter_eq_contact_mul_stageFactor
#print axioms RhGap.ScientificRebuild20260829.trueContactCenter_strictly_between
#print axioms RhGap.ScientificRebuild20260829.trueContactCenter_eq_mirror_iff_critical
#print axioms RhGap.ScientificRebuild20260829.trueOffline_center_ne_mirror_center
#print axioms RhGap.ScientificRebuild20260829.TrueContactCenterPrimeEventCell.primeIndex_unique
open RhGap.ScientificRebuild20260829.TrueContactCenterPrimeEventCell in
#print axioms event_prime_strictly_inside
#print axioms RhGap.ScientificRebuild20260829.TrueContactCenterPrimeEventCell.recovers_beta
open RhGap.ScientificRebuild20260829.TrueContactCenterPrimeEventCell in
#print axioms encZ_eq_M_on_event_block
#print axioms RhGap.ScientificRebuild20260829.TrueContactCenterPrimeEventCell.eventEncZCell_pos
open RhGap.ScientificRebuild20260829.TrueContactCenterPrimeEventCell in
#print axioms contactCell_contains_event_prime
open RhGap.ScientificRebuild20260829.TrueContactCenterPrimeEventCell in
#print axioms event_prime_eq_tourPivot
#print axioms RhGap.ScientificRebuild20260829.contactPairCenter_pointing_shape_satisfiable
#print axioms RhGap.ScientificRebuild20260829.critical_of_shared_center_event_prime
#print axioms RhGap.ScientificRebuild20260829.offline_center_event_primes_distinct
#print axioms RhGap.ScientificRebuild20260829.trueContactCenterPrimeEventCell_of_hit
#print axioms RhGap.ScientificRebuild20260829.trueEventCompatibility_eq_localCompatibility
#print axioms RhGap.ScientificRebuild20260829.trueEvent_contactCell_exact_readout
