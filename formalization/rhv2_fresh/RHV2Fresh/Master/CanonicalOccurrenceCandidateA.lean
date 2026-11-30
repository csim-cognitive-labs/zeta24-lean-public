/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalOccurrenceConstraints
import RHV2Fresh.Master.PassageRigidities

/-!
# RHV2 Fresh — candidate architecture A for the canonical occurrence

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

Mathematical master §12 posits `kappa(rho)` and `m(rho) > 0` without a defining
equation.  Rather than store them as certificate fields, this module actually
**constructs** a zero-only occurrence and tests it against T1 and against the
T2 rigidities.

## The construction

`anchorKappa z` is the largest integer address whose incidence lies strictly
below the real number `2`, and the span is one half-turn:

    kappa(rho) = ceil( (T * log 2 - phi) / pi ) - 1 ,    m(rho) = 1 .

Only `T` and `phi` — the member's own height and tangential phase — enter.  No
prime, no prime count, no `psi`, no `C3` is used as an input, so the causal
order `zero -> Tower -> kappa,m -> contacts -> cell -> count` is respected.

## What is proved here

* `thm_anchorState_terminalPrimeCountOne` — **T1 holds for this construction**,
  for every member of height at least `pi / log (3/2)`.  This is the first
  actual production of a `TCanonicalTowerState` in the project: T1 is a
  theorem about a constructed object, not a field and not a hypothesis.

* `thm_anchorState_C3_eq_two` — the resulting `C3` is the constant prime `2`.

* `thm_anchorState_violates_order_rigidity` — therefore the construction
  **cannot** satisfy the order rigidity of `Master/PassageRigidities.lean`, so
  it cannot support T2.

Candidate A is therefore *refuted as a full RHV2 occurrence*, but it settles a
question that had been open in the project: **T1 alone is satisfiable by a
zero-only rule.**  The obstruction is not T1; it is T1 together with T2.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

variable (zZero : TUpperNonTrivialZetaZero)

/-- The exact real threshold above which one half-turn cannot reach from `2`
to `3`. -/
noncomputable def rAnchorHeightThreshold : ℝ :=
  Real.pi / Real.log (3 / 2)

/-- Address parameter: `(T log 2 - phi) / pi`. -/
noncomputable def rAnchorAddressParameter : ℝ :=
  (rZeroHeight zZero.1 * Real.log 2 - rTowerPhase zZero) / Real.pi

/-- Candidate entry address: the largest address whose incidence is below `2`. -/
noncomputable def anchorKappa : ℤ :=
  ⌈rAnchorAddressParameter zZero⌉ - 1

/-- Candidate canonical Tower state: entry address `anchorKappa`, span one. -/
noncomputable def anchorState : TCanonicalTowerState zZero where
  kappa := anchorKappa zZero
  span := 1
  span_pos := Nat.one_pos

/-! ## Exact occurrence predicate and selection audit

The candidate must first meet SEM-1 on its own terms before it is tested
against the later arrows.  The predicate below is deliberately stated on the
dependent state type: its source member is therefore preserved by typing, not
by a detached equality added afterwards. -/

/-- Candidate A's exact, prime-free occurrence predicate.  Its definition uses
only the member's Tower coordinates through `anchorState`; no prime, prime
rank, cell count, `C3`, `T1`, or downstream rigidity occurs in it. -/
def PAnchorCanonicalOccurrence
    (state : TCanonicalTowerState zZero) : Prop :=
  state = anchorState zZero

/-- Candidate A supplies exactly one occurrence for each source member.  This
proves existence and uniqueness of the occurrence without importing any
arithmetic observation. -/
theorem thm_existsUnique_anchorCanonicalOccurrence :
    ∃! state : TCanonicalTowerState zZero,
      PAnchorCanonicalOccurrence zZero state := by
  refine ⟨anchorState zZero, rfl, ?_⟩
  intro state hState
  exact hState

/-- The unique occurrence has the advertised entry address and positive span.
This exposes the exact `(kappa,m)` selected by the predicate. -/
theorem thm_anchorCanonicalOccurrence_coordinates
    {state : TCanonicalTowerState zZero}
    (hState : PAnchorCanonicalOccurrence zZero state) :
    state.kappa = anchorKappa zZero ∧ state.span = 1 := by
  subst state
  exact ⟨rfl, rfl⟩

/-- The terminal cell of the selected occurrence still has the same member as
its source.  The dependent type prevents cross-member substitution. -/
theorem thm_anchorCanonicalOccurrence_sameMember
    {state : TCanonicalTowerState zZero}
    (hState : PAnchorCanonicalOccurrence zZero state) :
    state.terminalCell.sourceZero = zZero := by
  subst state
  rfl

/-! ## The two contacts straddle `2` -/

private theorem logIncidence_eq
    (k : ℤ) :
    rTowerLogIncidence zZero k =
      (rTowerPhase zZero + (k : ℝ) * Real.pi) / rZeroHeight zZero.1 := rfl

/-- `C_- < 2`. -/
theorem thm_anchorState_contactMinus_lt_two :
    (anchorState zZero).contactMinus < 2 := by
  have hHeight : 0 < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hPi : 0 < Real.pi := Real.pi_pos
  set A : ℝ := rAnchorAddressParameter zZero with hA
  have hCeilLt : ((⌈A⌉ : ℤ) : ℝ) - 1 < A := by
    have := Int.ceil_lt_add_one A
    linarith
  have hKappaLt : ((anchorKappa zZero : ℤ) : ℝ) < A := by
    have : ((anchorKappa zZero : ℤ) : ℝ) = ((⌈A⌉ : ℤ) : ℝ) - 1 := by
      simp [anchorKappa, hA]
    rw [this]; exact hCeilLt
  have hLog :
      rTowerLogIncidence zZero (anchorKappa zZero) < Real.log 2 := by
    rw [logIncidence_eq, div_lt_iff₀ hHeight]
    have hMul :
        ((anchorKappa zZero : ℤ) : ℝ) * Real.pi <
          rZeroHeight zZero.1 * Real.log 2 - rTowerPhase zZero := by
      have := mul_lt_mul_of_pos_right hKappaLt hPi
      rwa [hA, rAnchorAddressParameter, div_mul_cancel₀ _ hPi.ne'] at this
    linarith
  have hExp := Real.exp_lt_exp.mpr hLog
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at hExp
  exact hExp

/-- `2 ≤ C_+`. -/
theorem thm_anchorState_two_le_contactPlus :
    (2 : ℝ) ≤ (anchorState zZero).contactPlus := by
  have hHeight : 0 < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hPi : 0 < Real.pi := Real.pi_pos
  set A : ℝ := rAnchorAddressParameter zZero with hA
  have hLeCeil : A ≤ ((⌈A⌉ : ℤ) : ℝ) := Int.le_ceil A
  have hAddr :
      (anchorState zZero).kappa + ((anchorState zZero).span : ℤ) = ⌈A⌉ := by
    change anchorKappa zZero + (1 : ℤ) = ⌈A⌉
    simp [anchorKappa, hA]
  have hLog :
      Real.log 2 ≤ rTowerLogIncidence zZero (⌈A⌉ : ℤ) := by
    rw [logIncidence_eq, le_div_iff₀ hHeight]
    have hMul :
        rZeroHeight zZero.1 * Real.log 2 - rTowerPhase zZero ≤
          ((⌈A⌉ : ℤ) : ℝ) * Real.pi := by
      have := mul_le_mul_of_nonneg_right hLeCeil hPi.le
      rwa [hA, rAnchorAddressParameter, div_mul_cancel₀ _ hPi.ne'] at this
    linarith
  have hExp := Real.exp_le_exp.mpr hLog
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at hExp
  have hEq :
      (anchorState zZero).contactPlus = rTowerIncidence zZero (⌈A⌉ : ℤ) := by
    change rTowerIncidence zZero
      ((anchorState zZero).kappa + ((anchorState zZero).span : ℤ)) = _
    rw [hAddr]
  rw [hEq]
  exact hExp

/-- `C_+ < 3` for every member whose height passes the threshold. -/
theorem thm_anchorState_contactPlus_lt_three
    (hTall : rAnchorHeightThreshold ≤ rZeroHeight zZero.1) :
    (anchorState zZero).contactPlus < 3 := by
  have hHeight : 0 < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hPi : 0 < Real.pi := Real.pi_pos
  have hLogPos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  -- one half-turn multiplies the incidence by exp(pi/T) <= 3/2
  have hStep :
      Real.log (anchorState zZero).contactPlus -
          Real.log (anchorState zZero).contactMinus =
        Real.pi / rZeroHeight zZero.1 := by
    have hCellRightPos : 0 < (anchorState zZero).terminalCell.right :=
      thm_compositeTowerCell_right_positive (anchorState zZero).terminalCell
    have hCellLeftPos : 0 < (anchorState zZero).terminalCell.left :=
      thm_compositeTowerCell_left_positive (anchorState zZero).terminalCell
    have hCell := (anchorState zZero).logDiameter_eq_span_pi_over_height
    rw [TCompositeTowerCell.logDiameter,
      Real.log_div hCellRightPos.ne' hCellLeftPos.ne'] at hCell
    have hCell' :
        Real.log (anchorState zZero).contactPlus -
            Real.log (anchorState zZero).contactMinus =
          ((anchorState zZero).span : ℝ) * Real.pi /
            rZeroHeight zZero.1 := hCell
    have hSpanOne : ((anchorState zZero).span : ℝ) = 1 := by
      norm_num [anchorState]
    rw [hSpanOne, one_mul] at hCell'
    exact hCell'
  have hRatioLe : Real.pi / rZeroHeight zZero.1 ≤ Real.log (3 / 2) := by
    rw [div_le_iff₀ hHeight]
    have hThreshold : Real.pi / Real.log (3 / 2) ≤ rZeroHeight zZero.1 := by
      simpa [rAnchorHeightThreshold] using hTall
    rw [div_le_iff₀ hLogPos] at hThreshold
    linarith
  have hLeftPos : 0 < (anchorState zZero).contactMinus :=
    thm_compositeTowerCell_left_positive (anchorState zZero).terminalCell
  have hRightPos : 0 < (anchorState zZero).contactPlus :=
    thm_compositeTowerCell_right_positive (anchorState zZero).terminalCell
  have hLeftLt : Real.log (anchorState zZero).contactMinus < Real.log 2 := by
    exact Real.log_lt_log hLeftPos (thm_anchorState_contactMinus_lt_two zZero)
  have hLogThree : Real.log 2 + Real.log (3 / 2) = Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hBound : Real.log (anchorState zZero).contactPlus < Real.log 3 := by
    have : Real.log (anchorState zZero).contactPlus <
        Real.log 2 + Real.log (3 / 2) := by linarith
    linarith [hLogThree]
  have := (Real.log_lt_log_iff hRightPos (by norm_num : (0:ℝ) < 3)).mp hBound
  exact this

/-! ## T1 holds for the constructed occurrence -/

/-- **T1 as a theorem about a constructed object.**  For every member whose
height passes the threshold, the constructed terminal cell contains exactly one
prime. -/
theorem thm_anchorState_terminalPrimeCountOne
    (hTall : rAnchorHeightThreshold ≤ rZeroHeight zZero.1) :
    PCanonicalTerminalPrimeCountOne (anchorState zZero) := by
  rw [thm_canonicalTerminalPrimeCountOne_iff_existsUnique]
  refine ⟨2, ⟨Nat.prime_two, ?_, ?_⟩, ?_⟩
  · exact_mod_cast thm_anchorState_contactMinus_lt_two zZero
  · exact_mod_cast thm_anchorState_two_le_contactPlus zZero
  · rintro q ⟨hqPrime, _hqLeft, hqRight⟩
    have hLtThree : (q : ℝ) < 3 :=
      lt_of_le_of_lt hqRight (thm_anchorState_contactPlus_lt_three zZero hTall)
    have hqLtThree : q < 3 := by exact_mod_cast hLtThree
    have hqTwoLe : 2 ≤ q := hqPrime.two_le
    omega

/-- The recovered `C3` of the constructed occurrence is the constant prime `2`. -/
theorem thm_anchorState_C3_eq_two
    (hTall : rAnchorHeightThreshold ≤ rZeroHeight zZero.1) :
    canonicalC3OfState (anchorState zZero)
        (thm_anchorState_terminalPrimeCountOne zZero hTall) = 2 := by
  have hT1 := thm_anchorState_terminalPrimeCountOne zZero hTall
  refine (thm_T1_prime_in_cell_eq_C3 (anchorState zZero) hT1
    Nat.prime_two ?_ ?_).symm
  · exact_mod_cast thm_anchorState_contactMinus_lt_two zZero
  · exact_mod_cast thm_anchorState_two_le_contactPlus zZero

/-! ## Candidate A cannot satisfy T2 -/

/-- The member image produced by candidate A is constant. -/
noncomputable def anchorMemberImage : TMemberPrimeImage :=
  fun z =>
    if h : rAnchorHeightThreshold ≤ rZeroHeight z.1 then
      canonicalC3OfState (anchorState z)
        (thm_anchorState_terminalPrimeCountOne z h)
    else 2

theorem thm_anchorMemberImage_eq_two
    (z : TUpperNonTrivialZetaZero) :
    anchorMemberImage z = 2 := by
  unfold anchorMemberImage
  split
  · exact thm_anchorState_C3_eq_two z ‹_›
  · rfl

/-- **Candidate A is refuted as a full RHV2 occurrence.**

Its member image is constant, so the order rigidity of §23 — which every
passage must satisfy, because every passage carries the zero-side strict order
— fails outright.  Candidate A therefore satisfies T1 but can never support
T2. -/
theorem thm_anchorState_violates_order_rigidity
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ¬ (anchorMemberImage (tUpperPassageEarlier E hEarlier) <
        anchorMemberImage (tUpperPassageLater E hLater)) := by
  rw [thm_anchorMemberImage_eq_two, thm_anchorMemberImage_eq_two]
  omega

/-- Consequently no rigidity object can be built over candidate A. -/
theorem thm_anchorState_admits_no_rigidities
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ¬ Nonempty (TPassageRigidities anchorMemberImage E hEarlier hLater) := by
  rintro ⟨R⟩
  have hStrict := R.endpoints_strictOrder
  rw [R.earlierEndpoint_eq, R.laterEndpoint_eq] at hStrict
  exact thm_anchorState_violates_order_rigidity E hEarlier hLater hStrict

/-! Surface audit. -/

#check anchorState
#check PAnchorCanonicalOccurrence
#check thm_existsUnique_anchorCanonicalOccurrence
#check thm_anchorCanonicalOccurrence_coordinates
#check thm_anchorCanonicalOccurrence_sameMember
#check thm_anchorState_terminalPrimeCountOne
#check thm_anchorState_C3_eq_two
#check thm_anchorState_admits_no_rigidities

end RHV2Fresh
