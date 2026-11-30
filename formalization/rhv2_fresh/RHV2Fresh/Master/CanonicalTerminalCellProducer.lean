/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalT1

/-!
# RHV2 Fresh — anchored-cell test producer (NOT the zero-only canonical E1 producer)

Authority: `docs/RHV2_STRATEGIE_SEMANTIQUE.md` §34, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` §§68–69, then
`docs/RHV2_STRATEGIE_LEAN.md`.

This module produces an ANCHORED Tower state as a real Lean term and proves `T1`
under explicit arithmetic separation guards.  It does NOT produce the master's
zero-only canonical E1 state.  The anchored construction is a test/corollary surface, not the terminal E1
producer.  A prime/anchor may occur in its T1 guards; therefore nothing in this
module may be cited as `directCanonicalStateProducer`: the entry address is the member's own last incidence
strictly below an anchor, read on the member's own ray grid.

Causal order, unchanged:

    zeta member -> T, phi -> ray grid x_k = exp((phi + k pi)/T)
                -> entry address kappa -> contacts C-, C+ -> cell -> count.

The anchor is a *parameter of the producer*, not a constant baked into the
route.  That is exactly what §71 needs downstream: a constant anchor gives a
constant `C3` and cannot carry the member-sensitive passage correspondence, so
the producer is stated for an arbitrary member-sensitive anchor and the two
separation guards are carried explicitly.

Master §68 identities are untouched: the state has `span = 1 > 0`, its two
contacts are the tangential incidences at `kappa` and `kappa + 1`, and the
inverse formulas of §68.1 apply verbatim because they are theorems about any
`TCanonicalTowerState`.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

/-! ## 1. The member's own entry address below an anchor -/

/-- Address parameter of the anchor on the member's own ray grid:
`(T log a - phi) / pi`.  Only the member's height and tangential phase enter. -/
noncomputable def rTowerAnchorAddressParameter
    (z : TUpperNonTrivialZetaZero) (rAnchor : ℝ) : ℝ :=
  (rZeroHeight z.1 * Real.log rAnchor - rTowerPhase z) / Real.pi

/-- **Entry address.**  The largest address of the member's own ray grid whose
incidence stays strictly below the anchor. -/
noncomputable def zTowerEntryAddressBelow
    (z : TUpperNonTrivialZetaZero) (rAnchor : ℝ) : ℤ :=
  ⌈rTowerAnchorAddressParameter z rAnchor⌉ - 1

/-- **The anchored canonical Tower state**: entry at that address, one
half-turn of canonical span. -/
noncomputable def tAnchoredTowerState
    (z : TUpperNonTrivialZetaZero) (rAnchor : ℝ) :
    TCanonicalTowerState z where
  kappa := zTowerEntryAddressBelow z rAnchor
  span := 1
  span_pos := Nat.one_pos

@[simp]
theorem thm_anchoredTowerState_kappa
    (z : TUpperNonTrivialZetaZero) (rAnchor : ℝ) :
    (tAnchoredTowerState z rAnchor).kappa =
      zTowerEntryAddressBelow z rAnchor := rfl

@[simp]
theorem thm_anchoredTowerState_span
    (z : TUpperNonTrivialZetaZero) (rAnchor : ℝ) :
    (tAnchoredTowerState z rAnchor).span = 1 := rfl

private theorem logIncidence_eq
    (z : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerLogIncidence z kAddress =
      (rTowerPhase z + (kAddress : ℝ) * Real.pi) / rZeroHeight z.1 := rfl

/-! ## 2. The two contacts straddle the anchor -/

/-- `C_- < a`: the entry contact is strictly below the anchor. -/
theorem thm_anchoredTowerState_contactMinus_lt
    (z : TUpperNonTrivialZetaZero) {rAnchor : ℝ} (hAnchor : 0 < rAnchor) :
    (tAnchoredTowerState z rAnchor).contactMinus < rAnchor := by
  have hHeight : 0 < rZeroHeight z.1 := thm_towerHeight_positive z
  have hPi : 0 < Real.pi := Real.pi_pos
  set A : ℝ := rTowerAnchorAddressParameter z rAnchor with hA
  have hKappaLt : ((zTowerEntryAddressBelow z rAnchor : ℤ) : ℝ) < A := by
    have hCeil := Int.ceil_lt_add_one A
    have hCast :
        ((zTowerEntryAddressBelow z rAnchor : ℤ) : ℝ) = ((⌈A⌉ : ℤ) : ℝ) - 1 := by
      simp [zTowerEntryAddressBelow, hA]
    rw [hCast]
    linarith
  have hLog :
      rTowerLogIncidence z (zTowerEntryAddressBelow z rAnchor) <
        Real.log rAnchor := by
    rw [logIncidence_eq, div_lt_iff₀ hHeight]
    have hMul :
        ((zTowerEntryAddressBelow z rAnchor : ℤ) : ℝ) * Real.pi <
          rZeroHeight z.1 * Real.log rAnchor - rTowerPhase z := by
      have hStep := mul_lt_mul_of_pos_right hKappaLt hPi
      rwa [hA, rTowerAnchorAddressParameter,
        div_mul_cancel₀ _ hPi.ne'] at hStep
    linarith
  have hExp := Real.exp_lt_exp.mpr hLog
  rw [Real.exp_log hAnchor] at hExp
  exact hExp

/-- `a <= C_+`: the anchor is reached inside the same half-turn. -/
theorem thm_anchoredTowerState_le_contactPlus
    (z : TUpperNonTrivialZetaZero) {rAnchor : ℝ} (hAnchor : 0 < rAnchor) :
    rAnchor ≤ (tAnchoredTowerState z rAnchor).contactPlus := by
  have hHeight : 0 < rZeroHeight z.1 := thm_towerHeight_positive z
  have hPi : 0 < Real.pi := Real.pi_pos
  set A : ℝ := rTowerAnchorAddressParameter z rAnchor with hA
  have hLeCeil : A ≤ ((⌈A⌉ : ℤ) : ℝ) := Int.le_ceil A
  have hAddr :
      (tAnchoredTowerState z rAnchor).kappa +
          ((tAnchoredTowerState z rAnchor).span : ℤ) = ⌈A⌉ := by
    change zTowerEntryAddressBelow z rAnchor + (1 : ℤ) = ⌈A⌉
    simp [zTowerEntryAddressBelow, hA]
  have hLog :
      Real.log rAnchor ≤ rTowerLogIncidence z (⌈A⌉ : ℤ) := by
    rw [logIncidence_eq, le_div_iff₀ hHeight]
    have hMul :
        rZeroHeight z.1 * Real.log rAnchor - rTowerPhase z ≤
          ((⌈A⌉ : ℤ) : ℝ) * Real.pi := by
      have hStep := mul_le_mul_of_nonneg_right hLeCeil hPi.le
      rwa [hA, rTowerAnchorAddressParameter,
        div_mul_cancel₀ _ hPi.ne'] at hStep
    linarith
  have hExp := Real.exp_le_exp.mpr hLog
  rw [Real.exp_log hAnchor] at hExp
  have hEq :
      (tAnchoredTowerState z rAnchor).contactPlus =
        rTowerIncidence z (⌈A⌉ : ℤ) := by
    change rTowerIncidence z
      ((tAnchoredTowerState z rAnchor).kappa +
        ((tAnchoredTowerState z rAnchor).span : ℤ)) = _
    rw [hAddr]
  rw [hEq]
  exact hExp

/-! ## 3. One half-turn is exactly the factor `exp(pi/T)` -/

/-- The logarithmic diameter of the anchored cell is exactly `pi / T`. -/
theorem thm_anchoredTowerState_logStep
    (z : TUpperNonTrivialZetaZero) (rAnchor : ℝ) :
    Real.log (tAnchoredTowerState z rAnchor).contactPlus -
        Real.log (tAnchoredTowerState z rAnchor).contactMinus =
      Real.pi / rZeroHeight z.1 := by
  have hRightPos : 0 < (tAnchoredTowerState z rAnchor).terminalCell.right :=
    thm_compositeTowerCell_right_positive
      (tAnchoredTowerState z rAnchor).terminalCell
  have hLeftPos : 0 < (tAnchoredTowerState z rAnchor).terminalCell.left :=
    thm_compositeTowerCell_left_positive
      (tAnchoredTowerState z rAnchor).terminalCell
  have hCell := (tAnchoredTowerState z rAnchor).logDiameter_eq_span_pi_over_height
  rw [TCompositeTowerCell.logDiameter,
    Real.log_div hRightPos.ne' hLeftPos.ne'] at hCell
  have hCell' :
      Real.log (tAnchoredTowerState z rAnchor).contactPlus -
          Real.log (tAnchoredTowerState z rAnchor).contactMinus =
        (((tAnchoredTowerState z rAnchor).span : ℕ) : ℝ) * Real.pi /
          rZeroHeight z.1 := hCell
  simpa using hCell'

/-- `C_+ < a * exp(pi/T)`: the exit contact cannot overshoot one half-turn
past the anchor. -/
theorem thm_anchoredTowerState_contactPlus_lt
    (z : TUpperNonTrivialZetaZero) {rAnchor : ℝ} (hAnchor : 0 < rAnchor) :
    (tAnchoredTowerState z rAnchor).contactPlus <
      rAnchor * Real.exp (Real.pi / rZeroHeight z.1) := by
  have hLeftPos : 0 < (tAnchoredTowerState z rAnchor).contactMinus :=
    thm_compositeTowerCell_left_positive
      (tAnchoredTowerState z rAnchor).terminalCell
  have hRightPos : 0 < (tAnchoredTowerState z rAnchor).contactPlus :=
    thm_compositeTowerCell_right_positive
      (tAnchoredTowerState z rAnchor).terminalCell
  have hStep := thm_anchoredTowerState_logStep z rAnchor
  have hLeft :
      Real.log (tAnchoredTowerState z rAnchor).contactMinus <
        Real.log rAnchor :=
    Real.log_lt_log hLeftPos (thm_anchoredTowerState_contactMinus_lt z hAnchor)
  have hTarget :
      Real.log (tAnchoredTowerState z rAnchor).contactPlus <
        Real.log (rAnchor * Real.exp (Real.pi / rZeroHeight z.1)) := by
    rw [Real.log_mul hAnchor.ne' (Real.exp_ne_zero _), Real.log_exp]
    linarith
  exact
    (Real.log_lt_log_iff hRightPos
      (by positivity)).mp hTarget

/-- `a * exp(-pi/T) <= C_-`: the entry contact cannot lag more than one
half-turn behind the anchor. -/
theorem thm_anchoredTowerState_le_contactMinus
    (z : TUpperNonTrivialZetaZero) {rAnchor : ℝ} (hAnchor : 0 < rAnchor) :
    rAnchor * Real.exp (-(Real.pi / rZeroHeight z.1)) ≤
      (tAnchoredTowerState z rAnchor).contactMinus := by
  have hLeftPos : 0 < (tAnchoredTowerState z rAnchor).contactMinus :=
    thm_compositeTowerCell_left_positive
      (tAnchoredTowerState z rAnchor).terminalCell
  have hRightPos : 0 < (tAnchoredTowerState z rAnchor).contactPlus :=
    thm_compositeTowerCell_right_positive
      (tAnchoredTowerState z rAnchor).terminalCell
  have hStep := thm_anchoredTowerState_logStep z rAnchor
  have hRight :
      Real.log rAnchor ≤
        Real.log (tAnchoredTowerState z rAnchor).contactPlus :=
    Real.log_le_log hAnchor (thm_anchoredTowerState_le_contactPlus z hAnchor)
  have hTarget :
      Real.log (rAnchor * Real.exp (-(Real.pi / rZeroHeight z.1))) ≤
        Real.log (tAnchoredTowerState z rAnchor).contactMinus := by
    rw [Real.log_mul hAnchor.ne' (Real.exp_ne_zero _), Real.log_exp]
    linarith
  exact
    (Real.log_le_log_iff (by positivity) hLeftPos).mp hTarget

/-! ## 4. T1 on the anchored cell

The two guards are exactly the master's separation conditions: on the member's
own grid, one half-turn must not reach the next prime above the anchor, and
must not reach back to the previous prime below it.  Both are conditions on
the member and its anchor, never on a search. -/

/-- **T1 for the anchored canonical state.**  The member's own terminal cell
carries exactly one canonical prime, namely the anchor. -/
theorem thm_anchoredTowerState_terminalPrimeCountOne
    (z : TUpperNonTrivialZetaZero) {nAnchorPrime : ℕ}
    (hPrime : Nat.Prime nAnchorPrime)
    (hBelow : ∀ s : ℕ, Nat.Prime s → s < nAnchorPrime →
      (s : ℝ) ≤ (nAnchorPrime : ℝ) *
        Real.exp (-(Real.pi / rZeroHeight z.1)))
    (hAbove : ∀ s : ℕ, Nat.Prime s → nAnchorPrime < s →
      (nAnchorPrime : ℝ) * Real.exp (Real.pi / rZeroHeight z.1) ≤ (s : ℝ)) :
    PCanonicalTerminalPrimeCountOne
      (tAnchoredTowerState z ((nAnchorPrime : ℕ) : ℝ)) := by
  have hAnchorPos : (0 : ℝ) < ((nAnchorPrime : ℕ) : ℝ) := by
    exact_mod_cast hPrime.pos
  rw [thm_canonicalTerminalPrimeCountOne_iff_existsUnique]
  refine ⟨nAnchorPrime, ⟨hPrime, ?_, ?_⟩, ?_⟩
  · exact thm_anchoredTowerState_contactMinus_lt z hAnchorPos
  · exact thm_anchoredTowerState_le_contactPlus z hAnchorPos
  · rintro s ⟨hsPrime, hsLeft, hsRight⟩
    rcases lt_trichotomy s nAnchorPrime with hLt | hEq | hGt
    · exfalso
      have hLe := hBelow s hsPrime hLt
      have hContact :=
        thm_anchoredTowerState_le_contactMinus z hAnchorPos
      have : (s : ℝ) ≤
          (tAnchoredTowerState z ((nAnchorPrime : ℕ) : ℝ)).contactMinus :=
        le_trans hLe hContact
      exact absurd hsLeft (not_lt.mpr this)
    · exact hEq
    · exfalso
      have hGe := hAbove s hsPrime hGt
      have hContact :=
        thm_anchoredTowerState_contactPlus_lt z hAnchorPos
      have : (tAnchoredTowerState z ((nAnchorPrime : ℕ) : ℝ)).contactPlus <
          (s : ℝ) := lt_of_lt_of_le hContact hGe
      exact absurd hsRight (not_le.mpr this)

/-- **`C3` of the anchored cell is the anchor prime itself.**  This is the
identity the member-sensitive passage correspondence consumes downstream: the
anchor function *is* the central-prime function. -/
theorem thm_anchoredTowerState_c3_eq_anchor
    (z : TUpperNonTrivialZetaZero) {nAnchorPrime : ℕ}
    (hPrime : Nat.Prime nAnchorPrime)
    (hT1 : PCanonicalTerminalPrimeCountOne
      (tAnchoredTowerState z ((nAnchorPrime : ℕ) : ℝ))) :
    canonicalC3OfState (tAnchoredTowerState z ((nAnchorPrime : ℕ) : ℝ)) hT1 =
      nAnchorPrime := by
  have hAnchorPos : (0 : ℝ) < ((nAnchorPrime : ℕ) : ℝ) := by
    exact_mod_cast hPrime.pos
  exact
    (thm_T1_prime_in_cell_eq_C3
      (tAnchoredTowerState z ((nAnchorPrime : ℕ) : ℝ)) hT1 hPrime
      (thm_anchoredTowerState_contactMinus_lt z hAnchorPos)
      (thm_anchoredTowerState_le_contactPlus z hAnchorPos)).symm

/-! ## 5. The internal coordinate of §64: `C3 = exp((kappa + alpha + l)/nu)`

Master §69 does not put `C3` at a midpoint: it gives it a real internal
incidence `l` with `0 < l <= m`, and the algebraic position of `C3` is then
*produced* by the member's own state.  The two statements below are the direct
and the inverse form of that production, so the canonical prime is read at a
position the zero has already fixed, never used to fix it. -/

/-- **Algebraic position produced by the member's internal state**:
`exp((kappa + alpha + l) / nu)`. -/
noncomputable def rInternalCoordinate
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero)
    (rIncidence : ℝ) : ℝ :=
  Real.exp
    (((O.kappa z : ℝ) + O.reducedPhase z + rIncidence) / O.density z)

/-- The produced position is exactly the entry contact advanced by `l`
half-turns. -/
theorem thm_internalCoordinate_eq_incidence
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero)
    (rIncidence : ℝ) :
    rInternalCoordinate O z rIncidence =
      Real.exp
        ((O.phase z + ((O.kappa z : ℝ) + rIncidence) * Real.pi) /
          O.height z) := by
  have hHeight : (0 : ℝ) < O.height z := O.height_positive z
  have hPi : (0 : ℝ) < Real.pi := Real.pi_pos
  unfold rInternalCoordinate
  congr 1
  rw [TZetaCanonicalTowerOperator.reducedPhase_eq_phase_div_pi,
    TZetaCanonicalTowerOperator.density_eq_height_div_pi]
  field_simp
  ring

/-- **§64, direct form.**  Every internal incidence in `(0, m]` produces a
position strictly inside the member's own terminal cell. -/
theorem thm_internalCoordinate_mem_terminalCell
    (O : TZetaCanonicalTowerOperator) (z : TUpperNonTrivialZetaZero)
    {rIncidence : ℝ}
    (hPositive : 0 < rIncidence)
    (hSpan : rIncidence ≤ (O.span z : ℝ)) :
    O.contactMinus z < rInternalCoordinate O z rIncidence ∧
      rInternalCoordinate O z rIncidence ≤ O.contactPlus z := by
  have hHeight : (0 : ℝ) < O.height z := O.height_positive z
  have hPi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [thm_internalCoordinate_eq_incidence,
    O.contactMinus_exp_formula z, O.contactPlus_exp_formula z]
  constructor
  · apply Real.exp_lt_exp.mpr
    gcongr
    nlinarith
  · apply Real.exp_le_exp.mpr
    gcongr

/-! ## 6. The operator built from a zero-side algebraic anchor

The anchor is a **real position produced by the member's own zeta/Tower
state**, never a prime and never a rank.  The canonical prime is then *read* at
that position; that is the direction §69 fixes:

    zero -> A(z) -> kappa, m -> C-, C+ -> the prime found there.

A producer that took a prime as its anchor would let the prime build the cell
that is meant to discover it, so the anchor stays real-valued here and the
primality of the position is a separate, downstream fact. -/

/-- The canonical Tower operator produced by a zero-side algebraic anchor. -/
noncomputable def fnAnchoredTowerOperator
    (fnAnchor : TUpperNonTrivialZetaZero → ℝ) :
    TZetaCanonicalTowerOperator where
  kappa := fun z => zTowerEntryAddressBelow z (fnAnchor z)
  span := fun _ => 1
  span_pos := fun _ => Nat.one_pos

@[simp]
theorem thm_anchoredTowerOperator_state
    (fnAnchor : TUpperNonTrivialZetaZero → ℝ)
    (z : TUpperNonTrivialZetaZero) :
    (fnAnchoredTowerOperator fnAnchor).state z =
      tAnchoredTowerState z (fnAnchor z) := rfl

/-- **Anchored conditional T1 theorem (not terminal E2).**  The anchor is a supplied position; the prime
read at that position is `fnPrimeAtAnchor`; the two guards say that one
half-turn on the member's own grid reaches neither neighbouring canonical
prime.  T1 is then a theorem about the operator, not a hypothesis. -/
theorem thm_anchoredTowerOperator_canonicalT1
    (fnAnchor : TUpperNonTrivialZetaZero → ℝ)
    (fnPrimeAtAnchor : TUpperNonTrivialZetaZero → ℕ)
    (hPrime : ∀ z, Nat.Prime (fnPrimeAtAnchor z))
    (hAtAnchor : ∀ z, ((fnPrimeAtAnchor z : ℕ) : ℝ) = fnAnchor z)
    (hBelow : ∀ (z : TUpperNonTrivialZetaZero) (s : ℕ), Nat.Prime s →
      s < fnPrimeAtAnchor z →
      (s : ℝ) ≤ (fnPrimeAtAnchor z : ℝ) *
        Real.exp (-(Real.pi / rZeroHeight z.1)))
    (hAbove : ∀ (z : TUpperNonTrivialZetaZero) (s : ℕ), Nat.Prime s →
      fnPrimeAtAnchor z < s →
      (fnPrimeAtAnchor z : ℝ) * Real.exp (Real.pi / rZeroHeight z.1) ≤
        (s : ℝ)) :
    (fnAnchoredTowerOperator fnAnchor).PCanonicalT1 := by
  intro z
  rw [thm_anchoredTowerOperator_state, ← hAtAnchor z]
  exact
    thm_anchoredTowerState_terminalPrimeCountOne z (hPrime z)
      (hBelow z) (hAbove z)

/-- The prime the operator reads in the member's own cell is exactly the prime
sitting at the produced anchor position. -/
theorem thm_anchoredTowerOperator_c3_eq_primeAtAnchor
    (fnAnchor : TUpperNonTrivialZetaZero → ℝ)
    (fnPrimeAtAnchor : TUpperNonTrivialZetaZero → ℕ)
    (hPrime : ∀ z, Nat.Prime (fnPrimeAtAnchor z))
    (hAtAnchor : ∀ z, ((fnPrimeAtAnchor z : ℕ) : ℝ) = fnAnchor z)
    (hT1 : (fnAnchoredTowerOperator fnAnchor).PCanonicalT1)
    (z : TUpperNonTrivialZetaZero) :
    TZetaCanonicalTowerOperator.c3 hT1 z = fnPrimeAtAnchor z := by
  have hAnchorPos : (0 : ℝ) < ((fnPrimeAtAnchor z : ℕ) : ℝ) := by
    exact_mod_cast (hPrime z).pos
  refine
    (thm_T1_prime_in_cell_eq_C3
      ((fnAnchoredTowerOperator fnAnchor).state z) (hT1 z) (hPrime z)
      ?_ ?_).symm
  · change (tAnchoredTowerState z (fnAnchor z)).contactMinus <
      ((fnPrimeAtAnchor z : ℕ) : ℝ)
    rw [← hAtAnchor z]
    exact thm_anchoredTowerState_contactMinus_lt z hAnchorPos
  · change ((fnPrimeAtAnchor z : ℕ) : ℝ) ≤
      (tAnchoredTowerState z (fnAnchor z)).contactPlus
    rw [← hAtAnchor z]
    exact thm_anchoredTowerState_le_contactPlus z hAnchorPos

#check thm_anchoredTowerState_terminalPrimeCountOne
#check thm_anchoredTowerOperator_canonicalT1
#check thm_internalCoordinate_mem_terminalCell
#check thm_anchoredTowerOperator_c3_eq_primeAtAnchor

end RHV2Fresh
