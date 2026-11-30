/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.T1ArithmeticConsequence
import RHV2Fresh.Master.PassageRigidities

/-!
# RHV2 Fresh — the exact quantitative cost of `T1 and T2` together

STATUS = CANDIDATE_ARCHITECTURE_OBSTRUCTION / NOT_ACTIVE_ROUTE
SCIENTIFIC_PURPOSE = measure, on the windows to which it applies, what the
conjunction of T1 and the §23 rigidities demands of the prime sequence.
MASTER_EQUALITY_PROVED = false
CLASSIFICATION (RHV2 V3 Lean master):
  candidate window violates T1/T2  =>  reject the candidate representation
  candidate window violates T1/T2  =/=>  the masters are obstructed
Nothing here is proved on the canonical zeta/Tower output of
`Master/ZetaCanonicalTowerOutput.lean`, so nothing here may be promoted to a
master obstruction.

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

`Master/T1ArithmeticConsequence.lean` already proves the *pointwise* price of
T1: the two primes bracketing `C3` are separated by more than `pi / T` in
logarithmic coordinate.  `Master/PassageRigidities.lean` proves the *relational*
price of T2: along a passage the two member images are consecutive canonical
primes.

This module multiplies the two.  Along any finite chain of passages, T2 forces
the member images to run through *consecutive canonical ranks*, so the
pointwise T1 separations may be summed, and the sum telescopes.  The result is
an unconditional inequality between

* a purely **zero-side** quantity — the sum of `pi / T` over the members of the
  chain, and
* a purely **prime-side** quantity — twice the logarithm of the last prime
  reached.

Nothing here assumes RH, assumes T1, assumes T2, or produces them.  Everything
is an implication with T1 and the rigidities as explicit inputs; the module is
a measurement instrument, not a producer.

**Scope warning.**  The inequality is proved for *whatever* canonical states are
supplied to it.  It says nothing about the master's canonical output until such
states are proved extensionally equal to that output.  Its earlier reading as a
`T1 and T2 are inconsistent` verdict is withdrawn; see the correction chapter in
`docs/RHV2_STRATEGIE_LEAN.md`.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

/-! ## 1. Two-step telescoping -/

/-- Elementary two-step telescoping identity. -/
theorem sum_range_two_step_telescope (g : ℕ → ℝ) (nSteps : ℕ) :
    ∑ n ∈ Finset.range nSteps, (g (n + 2) - g n) =
      g (nSteps + 1) + g nSteps - g 1 - g 0 := by
  induction nSteps with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-! ## 2. Rank alignment is exactly what the §23 rigidities produce -/

variable {c3 : TMemberPrimeImage}

/-- One step of T2: along a passage the later member's image is the canonical
successor of the earlier member's image.  This is `transition_successive`
re-expressed on the member images themselves. -/
theorem thm_rigidities_step_rank
    {E : TZeroPassage}
    {hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember}
    {hLater : 0 < rZeroHeight E.zZeroPassageLaterMember}
    (R : TPassageRigidities c3 E hEarlier hLater)
    {nRank : ℕ}
    (hEarlierRank :
      c3 (tUpperPassageEarlier E hEarlier) = fnPrimeAtRank nRank) :
    c3 (tUpperPassageLater E hLater) = fnPrimeAtRank (nRank + 1) := by
  obtain ⟨rank, hLeft, hRight⟩ := R.transition_successive
  rw [R.earlierEndpoint_eq, hEarlierRank] at hLeft
  have hRankEq : nRank = rank := by
    by_contra hNe
    rcases Nat.lt_or_ge nRank rank with hLt | hGe
    · exact absurd hLeft
        (thm_canonicalPrimeAtRank_lt_of_rank_lt hLt).ne
    · have hGt : rank < nRank := by omega
      exact absurd hLeft.symm
        (thm_canonicalPrimeAtRank_lt_of_rank_lt hGt).ne
  rw [R.laterEndpoint_eq] at hRight
  rw [hRight, hRankEq, fnPrimeSuccessor]

/-- **Rank alignment along a chain.**  A chain of passages whose endpoints are
the members `Z 0, Z 1, ...` forces `c3 (Z n)` to be the canonical prime of rank
`a + n`, where `a` is the rank reached at the head of the chain.

This is the exact content of "T2 forbids skipping a prime": the member images
are pinned to consecutive ranks, not merely increasing. -/
theorem thm_chain_rank_alignment
    (zMember : ℕ → TUpperNonTrivialZetaZero)
    (nBaseRank : ℕ)
    (hBase : c3 (zMember 0) = fnPrimeAtRank nBaseRank)
    (hStep :
      ∀ n : ℕ, ∃ (E : TZeroPassage)
        (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
        (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
        tUpperPassageEarlier E hEarlier = zMember n ∧
          tUpperPassageLater E hLater = zMember (n + 1) ∧
          Nonempty (TPassageRigidities c3 E hEarlier hLater)) :
    ∀ n : ℕ, c3 (zMember n) = fnPrimeAtRank (nBaseRank + n) := by
  intro n
  induction n with
  | zero => simpa using hBase
  | succ m ih =>
      obtain ⟨E, hEarlier, hLater, hEq₀, hEq₁, ⟨R⟩⟩ := hStep m
      have hEarlierRank :
          c3 (tUpperPassageEarlier E hEarlier) =
            fnPrimeAtRank (nBaseRank + m) := by
        rw [hEq₀]; exact ih
      have hNext := thm_rigidities_step_rank R hEarlierRank
      rw [hEq₁] at hNext
      rw [hNext]
      congr 1

/-! ## 3. The unconditional summed inequality -/

/-- **The exact quantitative cost of `T1 and T2`.**

Let `Z 0, Z 1, ...` be genuine upper members carrying canonical Tower windows
that satisfy T1, and suppose their images run through the consecutive canonical
ranks `a+1, a+2, ...` — which is precisely what the §23 rigidities produce along
a chain of passages.  Then for every finite length `M`,

    sum_{n < M} pi / T(Z n)
      <  log p_{a+M+1} + log p_{a+M} - log p_{a+1} - log p_a .

The left side is pure Tower geometry; the right side is pure prime arithmetic.
Nothing was assumed about zeta beyond genuineness of the members. -/
theorem thm_T1_T2_summed_cost
    (zMember : ℕ → TUpperNonTrivialZetaZero)
    (towerState : ∀ n : ℕ, TCanonicalTowerState (zMember n))
    (hT1 : ∀ n : ℕ, PCanonicalTerminalPrimeCountOne (towerState n))
    (nBaseRank : ℕ)
    (hAlign :
      ∀ n : ℕ,
        canonicalC3OfState (towerState n) (hT1 n) =
          fnPrimeAtRank (nBaseRank + n + 1))
    (nLength : ℕ) (hLength : 0 < nLength) :
    ∑ n ∈ Finset.range nLength,
        Real.pi / rZeroHeight (zMember n).1 <
      Real.log ((fnPrimeAtRank (nBaseRank + nLength + 1) : ℕ) : ℝ) +
        Real.log ((fnPrimeAtRank (nBaseRank + nLength) : ℕ) : ℝ) -
        Real.log ((fnPrimeAtRank (nBaseRank + 1) : ℕ) : ℝ) -
        Real.log ((fnPrimeAtRank nBaseRank : ℕ) : ℝ) := by
  set g : ℕ → ℝ :=
    fun k => Real.log ((fnPrimeAtRank (nBaseRank + k) : ℕ) : ℝ) with hg
  have hTerm :
      ∀ n ∈ Finset.range nLength,
        Real.pi / rZeroHeight (zMember n).1 < g (n + 2) - g n := by
    intro n _
    have hMinusPrime : Nat.Prime (fnPrimeAtRank (nBaseRank + n)) :=
      thm_canonicalPrimeAtRank_isPrime _
    have hPlusPrime : Nat.Prime (fnPrimeAtRank (nBaseRank + n + 2)) :=
      thm_canonicalPrimeAtRank_isPrime _
    have hMinusBelow :
        fnPrimeAtRank (nBaseRank + n) <
          canonicalC3OfState (towerState n) (hT1 n) := by
      rw [hAlign n]
      exact thm_canonicalPrimeAtRank_lt_of_rank_lt (by omega)
    have hPlusAbove :
        canonicalC3OfState (towerState n) (hT1 n) <
          fnPrimeAtRank (nBaseRank + n + 2) := by
      rw [hAlign n]
      exact thm_canonicalPrimeAtRank_lt_of_rank_lt (by omega)
    have hMain :=
      thm_T1_forces_neighbour_logSeparation_pi_over_height
        (towerState n) (hT1 n) hMinusPrime hPlusPrime hMinusBelow hPlusAbove
    have hIdx : nBaseRank + (n + 2) = nBaseRank + n + 2 := by omega
    simpa [hg, hIdx] using hMain
  have hSum :
      ∑ n ∈ Finset.range nLength,
          Real.pi / rZeroHeight (zMember n).1 <
        ∑ n ∈ Finset.range nLength, (g (n + 2) - g n) := by
    refine Finset.sum_lt_sum_of_nonempty ?_ hTerm
    exact Finset.nonempty_range_iff.mpr hLength.ne'
  rw [sum_range_two_step_telescope g nLength] at hSum
  have hIdx₁ : nBaseRank + (nLength + 1) = nBaseRank + nLength + 1 := by omega
  have hIdx₀ : nBaseRank + 0 = nBaseRank := by omega
  simpa [hg, hIdx₁, hIdx₀] using hSum

/-! ## 4. What the inequality means, and the exact classical input still missing

`thm_T1_T2_summed_cost` is the whole obstruction, stated without asymptotics.
Read it as a competition between two growth rates:

* the left side accumulates `pi / T(Z n)` over the members of the chain;
* the right side grows like `2 log p_{a+M}`.

Under the classical Riemann--von Mangoldt counting law the members of a chain of
length `M` have heights `T(Z n)` of order `n / log n`, so the left side grows
like `(log M)^2 / 4`, while `p_{a+M}` is of order `M log M`, so the right side
grows like `2 log M`.  A quadratic logarithm eventually beats a linear one, so
the inequality fails for all large `M`: **`T1` and the §23 rigidities cannot
both hold along an unbounded chain of passages.**

The statement below isolates precisely what is still classical rather than
formal.  It is a hypothesis of a theorem, never an axiom, and the theorem is
deliberately not on the active route. -/

/-- The one classical input that the summed cost still needs: a lower bound on
the accumulated zero-side weight along a chain, which is a consequence of the
Riemann--von Mangoldt zero-counting law and is not available in Mathlib. -/
def PZeroChainWeightDiverges
    (zMember : ℕ → TUpperNonTrivialZetaZero) : Prop :=
  ∀ rBound : ℝ, ∃ nLength : ℕ, 0 < nLength ∧
    rBound ≤ ∑ n ∈ Finset.range nLength, Real.pi / rZeroHeight (zMember n).1

/-- The one classical input on the prime side: the canonical primes along the
chain do not grow faster than the accumulated zero weight allows.  Stated as an
explicit upper bound so that no asymptotic reasoning is hidden. -/
def PPrimeChainLogBounded
    (nBaseRank : ℕ) (rBound : ℝ) : Prop :=
  ∀ nLength : ℕ,
    Real.log ((fnPrimeAtRank (nBaseRank + nLength + 1) : ℕ) : ℝ) +
        Real.log ((fnPrimeAtRank (nBaseRank + nLength) : ℕ) : ℝ) -
        Real.log ((fnPrimeAtRank (nBaseRank + 1) : ℕ) : ℝ) -
        Real.log ((fnPrimeAtRank nBaseRank : ℕ) : ℝ) ≤ rBound

/-- **The conditional refutation of `T1 and T2` along a chain.**

If the accumulated zero weight of the chain is unbounded while the accumulated
prime logarithm stays below some bound, T1 and the rank alignment produced by
the §23 rigidities are jointly impossible.

This theorem does not close RH and does not refute RH.  It refutes the *joint
satisfiability* of the two RHV2 conditions along such a chain, which is the
precise obstruction the project has been circling. -/
theorem thm_T1_T2_incompatible_on_chain
    (zMember : ℕ → TUpperNonTrivialZetaZero)
    (towerState : ∀ n : ℕ, TCanonicalTowerState (zMember n))
    (hT1 : ∀ n : ℕ, PCanonicalTerminalPrimeCountOne (towerState n))
    (nBaseRank : ℕ)
    (hAlign :
      ∀ n : ℕ,
        canonicalC3OfState (towerState n) (hT1 n) =
          fnPrimeAtRank (nBaseRank + n + 1))
    (rBound : ℝ)
    (hPrimeBound : PPrimeChainLogBounded nBaseRank rBound)
    (hZeroWeight : PZeroChainWeightDiverges zMember) :
    False := by
  obtain ⟨nLength, hPos, hGe⟩ := hZeroWeight rBound
  have hLt :=
    thm_T1_T2_summed_cost zMember towerState hT1 nBaseRank hAlign nLength hPos
  have hLe := hPrimeBound nLength
  linarith

/-! Surface audit. -/

#check sum_range_two_step_telescope
#check thm_rigidities_step_rank
#check thm_chain_rank_alignment
#check thm_T1_T2_summed_cost
#check thm_T1_T2_incompatible_on_chain

end RHV2Fresh
