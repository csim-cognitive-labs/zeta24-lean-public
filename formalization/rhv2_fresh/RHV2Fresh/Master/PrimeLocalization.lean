/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.AxisWeld
import RHV2Fresh.Prime.CellCounting

/-!
# RHV2 Fresh: local prime localization on a transport readout

This module contains only the arithmetic theorem that follows from an exact
unit count on an already-produced geometric readout.

It does NOT:
* choose a Tower;
* choose an address or span;
* call a free assignment "canonical";
* assume a global T1 theorem as a field of the Tower.

The master terminal-localization theorem must eventually identify the actual
terminal readout and prove the unit count there.  That theorem is not hidden
inside a data structure here.
-/

namespace RHV2Fresh

/-- Exact local T1 predicate on one explicit geometric readout. -/
def PUniquePrimeLocalizationAt
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) : Prop :=
  readout.cell.primeCount = 1


/-! ## Kernel audit: a generic readout is not the master terminal cell -/

/-- An explicit address whose one-step readout lies strictly below the first
prime.  This is an audit coordinate only; it is never a canonical Tower
selector. -/
noncomputable def subPrimeAuditAddress
    (zZero : TUpperNonTrivialZetaZero) : ℤ :=
  ⌊(rZeroHeight zZero.1 * Real.log 2 - rTowerPhase zZero) / Real.pi⌋ - 2

/-- One-step audit readout at a deliberately far-left address. -/
noncomputable def subPrimeAuditReadout
    (zZero : TUpperNonTrivialZetaZero) :
    TTransportReadout (tHarmonicTowerTransport zZero) where
  startAddress := subPrimeAuditAddress zZero
  span := 1
  span_pos := by norm_num

/-- The right boundary of the audit readout is strictly below 2. -/
theorem subPrimeAuditReadout_contactPlus_lt_two
    (zZero : TUpperNonTrivialZetaZero) :
    (subPrimeAuditReadout zZero).contactPlus < 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hT : 0 < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  let A : ℝ :=
    (rZeroHeight zZero.1 * Real.log 2 - rTowerPhase zZero) / Real.pi
  have hfloor : (((⌊A⌋ : ℤ) : ℝ)) ≤ A := Int.floor_le A
  have hshift : (((⌊A⌋ : ℤ) : ℝ) - 1) < A := by
    linarith
  have hmul :
      (((⌊A⌋ : ℤ) : ℝ) - 1) * Real.pi <
        rZeroHeight zZero.1 * Real.log 2 - rTowerPhase zZero := by
    have hscaled := mul_lt_mul_of_pos_right hshift hpi
    dsimp only [A] at hscaled
    rw [div_mul_cancel₀ _ hpi.ne'] at hscaled
    exact hscaled
  have hlog :
      (rTowerPhase zZero +
          ((((⌊A⌋ : ℤ) : ℝ) - 1) * Real.pi)) /
          rZeroHeight zZero.1 < Real.log 2 := by
    rw [div_lt_iff₀ hT]
    linarith
  have haddr :
      (subPrimeAuditReadout zZero).startAddress +
          ((subPrimeAuditReadout zZero).span : ℤ) =
        (⌊A⌋ : ℤ) - 1 := by
    change (⌊A⌋ : ℤ) - 2 + 1 = (⌊A⌋ : ℤ) - 1
    omega
  rw [TTransportReadout.contactPlus_eq_incidence, haddr]
  unfold THarmonicTowerTransport.incidenceAt rTowerIncidence
  simp only [THarmonicTowerTransport.source_tHarmonicTowerTransport]
  rw [show rTowerLogIncidence zZero ((⌊A⌋ : ℤ) - 1) =
      (rTowerPhase zZero +
        ((((⌊A⌋ : ℤ) : ℝ) - 1) * Real.pi)) /
          rZeroHeight zZero.1 by
      simp [rTowerLogIncidence]]
  have hexp :
      Real.exp
          ((rTowerPhase zZero +
            ((((⌊A⌋ : ℤ) : ℝ) - 1) * Real.pi)) /
            rZeroHeight zZero.1) <
        Real.exp (Real.log 2) :=
    Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  exact hexp

/-- Therefore this generic readout has no prime at all. -/
theorem subPrimeAuditReadout_primeCount_eq_zero
    (zZero : TUpperNonTrivialZetaZero) :
    (subPrimeAuditReadout zZero).cell.primeCount = 0 := by
  apply
    (thm_primeCount_zero_iff_no_prime_in_cell
      (subPrimeAuditReadout zZero).cell).2
  rintro ⟨p, hpPrime, _hpLeft, hpRight⟩
  have hpTwo : (2 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast hpPrime.two_le
  have hRightLtTwo := subPrimeAuditReadout_contactPlus_lt_two zZero
  change (p : ℝ) ≤ (subPrimeAuditReadout zZero).contactPlus at hpRight
  linarith

/-- In particular, the generic readout family contains occurrences that cannot
satisfy T1.  Hence T1 must be stated on the intrinsic terminal readout of the
member, never on an arbitrary `TTransportReadout`. -/
theorem subPrimeAuditReadout_not_uniquePrimeLocalization
    (zZero : TUpperNonTrivialZetaZero) :
    ¬ PUniquePrimeLocalizationAt (subPrimeAuditReadout zZero) := by
  intro hOne
  unfold PUniquePrimeLocalizationAt at hOne
  rw [subPrimeAuditReadout_primeCount_eq_zero] at hOne
  omega

/-- Unit count is equivalent to one unique prime in the same contact cell. -/
theorem thm_uniquePrimeLocalizationAt_iff_existsUnique
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower) :
    PUniquePrimeLocalizationAt readout ↔
      ∃! p : ℕ,
        Nat.Prime p ∧
          readout.contactMinus < (p : ℝ) ∧
          (p : ℝ) ≤ readout.contactPlus := by
  unfold PUniquePrimeLocalizationAt
  simpa [TTransportReadout.contactMinus,
    TTransportReadout.contactPlus] using
    thm_primeCount_one_iff_existsUnique_prime_in_cell readout.cell

/-- The unique prime value of a readout after its unit count has been proved. -/
noncomputable def centralPrimeAt
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower)
    (hLocal : PUniquePrimeLocalizationAt readout) : ℕ :=
  Exists.choose
    ((thm_uniquePrimeLocalizationAt_iff_existsUnique readout).mp hLocal)

/-- Complete specification of the locally recovered prime. -/
theorem centralPrimeAt_spec
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower)
    (hLocal : PUniquePrimeLocalizationAt readout) :
    Nat.Prime (centralPrimeAt readout hLocal) ∧
      readout.contactMinus < (centralPrimeAt readout hLocal : ℝ) ∧
      (centralPrimeAt readout hLocal : ℝ) ≤ readout.contactPlus := by
  exact
    (Exists.choose_spec
      ((thm_uniquePrimeLocalizationAt_iff_existsUnique readout).mp hLocal)).1

/-- Any prime in the same unit-count cell is the same local C3. -/
theorem centralPrimeAt_unique
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower)
    (hLocal : PUniquePrimeLocalizationAt readout)
    (p : ℕ)
    (hp :
      Nat.Prime p ∧
        readout.contactMinus < (p : ℝ) ∧
        (p : ℝ) ≤ readout.contactPlus) :
    p = centralPrimeAt readout hLocal := by
  exact
    (Exists.choose_spec
      ((thm_uniquePrimeLocalizationAt_iff_existsUnique readout).mp hLocal)).2 p hp

/-- Zero-based canonical prime rank of the locally recovered C3. -/
noncomputable def centralPrimeRankAt
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower)
    (hLocal : PUniquePrimeLocalizationAt readout) : ℕ :=
  Nat.count Nat.Prime (centralPrimeAt readout hLocal)

/-- The local C3 is exactly the canonical prime at its recovered rank. -/
theorem centralPrimeAt_eq_primeAtRank
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower)
    (hLocal : PUniquePrimeLocalizationAt readout) :
    centralPrimeAt readout hLocal =
      fnPrimeAtRank (centralPrimeRankAt readout hLocal) := by
  unfold centralPrimeRankAt fnPrimeAtRank
  exact
    (Nat.nth_count (centralPrimeAt_spec readout hLocal).1).symm

/-- The local arithmetic readout is welded to the same two contact bounds. -/
theorem localPrimeLocalization_uses_same_axis_cell
    {tower : THarmonicTowerTransport}
    (readout : TTransportReadout tower)
    (hLocal : PUniquePrimeLocalizationAt readout) :
    readout.contactMinus < (centralPrimeAt readout hLocal : ℝ) ∧
      (centralPrimeAt readout hLocal : ℝ) ≤ readout.contactPlus :=
  (centralPrimeAt_spec readout hLocal).2


/-! ## RHV2 terminal T1 shape on the intrinsic Tower state -/

/-- Exact T1 proposition on the intrinsic terminal cell of one member. -/
def PCanonicalTerminalPrimeCountOne
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) : Prop :=
  state.terminalCell.primeCount = 1

/-- T1 is equivalent to existence of exactly one prime in the same intrinsic terminal cell. -/
theorem thm_canonicalTerminalPrimeCountOne_iff_existsUnique
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero) :
    PCanonicalTerminalPrimeCountOne state ↔
      ∃! p : ℕ,
        Nat.Prime p ∧
          state.contactMinus < (p : ℝ) ∧
          (p : ℝ) ≤ state.contactPlus := by
  change state.terminalCell.primeCount = 1 ↔
    ∃! p : ℕ,
      Nat.Prime p ∧ state.terminalCell.left < (p : ℝ) ∧
        (p : ℝ) ≤ state.terminalCell.right
  exact thm_primeCount_one_iff_existsUnique_prime_in_cell state.terminalCell

/-- C3 extracted from a proved terminal T1 statement.  This is a local eliminator,
not a replacement for the master theorem that must produce T1 from the member. -/
noncomputable def canonicalC3OfState
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state) : ℕ :=
  Exists.choose
    ((thm_canonicalTerminalPrimeCountOne_iff_existsUnique state).mp hT1)

/-- The extracted C3 is prime and lies in the same terminal cell. -/
theorem canonicalC3OfState_spec
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state) :
    Nat.Prime (canonicalC3OfState state hT1) ∧
      state.contactMinus < (canonicalC3OfState state hT1 : ℝ) ∧
      (canonicalC3OfState state hT1 : ℝ) ≤ state.contactPlus :=
  (Exists.choose_spec
    ((thm_canonicalTerminalPrimeCountOne_iff_existsUnique state).mp hT1)).1

/-- Zero-based canonical rank of the intrinsic-state C3. -/
noncomputable def canonicalC3RankOfState
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state) : ℕ :=
  Nat.count Nat.Prime (canonicalC3OfState state hT1)

/-- The intrinsic-state C3 is exactly the canonical prime at its rank. -/
theorem canonicalC3OfState_eq_primeAtRank
    {zZero : TUpperNonTrivialZetaZero}
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state) :
    canonicalC3OfState state hT1 =
      fnPrimeAtRank (canonicalC3RankOfState state hT1) := by
  unfold canonicalC3RankOfState fnPrimeAtRank
  exact (Nat.nth_count (canonicalC3OfState_spec state hT1).1).symm

end RHV2Fresh
