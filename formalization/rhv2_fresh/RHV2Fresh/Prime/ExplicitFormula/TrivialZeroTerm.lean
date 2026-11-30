/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.ExplicitFormula.RightContinuousRecovery

/-!
# RHV2 Fresh — M9a step 4: the trivial-zero term of the master's channel

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` (§51), then
`docs/RHV2_STRATEGIE_LEAN.md` (V4 §I).

The master's zero channel

```text
psi_{Z,0}(x) = x
             - lim_{R -> inf} sum_{|Im rho| <= R} x^rho / rho
             - log(2 pi)
             - (1/2) log(1 - x^{-2})
```

has four terms.  Three of them have a zero-theoretic meaning that is *not*
visible in the formula as written, and the analytic work of M9a-1 is exactly to
account for all four:

| term                       | origin                                       |
|----------------------------|----------------------------------------------|
| `x`                        | residue of the pole of `-zeta'/zeta` at `s=1` |
| `- sum x^rho / rho`        | the genuine non-trivial zeros, with multiplicity |
| `- log(2 pi)`              | the constant `zeta'(0)/zeta(0)`               |
| `- (1/2) log(1 - x^{-2})`  | **the trivial zeros** `rho = -2n`              |

This module proves the last line.  The trivial zeros of `zeta` are the negative
even integers, and their contribution to `- sum_rho x^rho / rho` is

```text
- sum_{n >= 1} x^{-2n} / (-2n)  =  sum_{n >= 1} x^{-2n} / (2n),
```

which is exactly `- (1/2) log(1 - x^{-2})` for `x > 1`.

The point is not the identity itself, which is a classical power series.  The
point is that the master's fourth term is thereby *identified* as a zero sum
rather than an unexplained correction, so the remaining content of M9a-1 is
precisely the pole, the constant, and the non-trivial zeros.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open Filter

/-- The fourth term of the master's channel, named. -/
noncomputable def rTrivialZeroTerm (rArgument : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 - rArgument⁻¹ ^ 2)

/-- Contribution of the trivial zero `rho = -2(n+1)` to `- x^rho / rho`. -/
noncomputable def rTrivialZeroContribution (rArgument : ℝ) (n : ℕ) : ℝ :=
  (rArgument⁻¹ ^ 2) ^ (n + 1) / (2 * ((n : ℝ) + 1))

/-- For `x > 1` the reduced variable `x^{-2}` lies strictly inside the unit
interval, so the logarithmic series converges. -/
theorem thm_reducedVariable_abs_lt_one
    {rArgument : ℝ} (hArgument : 1 < rArgument) :
    |rArgument⁻¹ ^ 2| < 1 := by
  have hPos : 0 < rArgument := lt_trans zero_lt_one hArgument
  have hInvLt : rArgument⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr hArgument
  have hInvPos : 0 < rArgument⁻¹ := inv_pos.mpr hPos
  have hSqLt : rArgument⁻¹ ^ 2 < 1 := by nlinarith
  have hSqNonneg : (0 : ℝ) ≤ rArgument⁻¹ ^ 2 := sq_nonneg _
  rw [abs_of_nonneg hSqNonneg]
  exact hSqLt

/-- **The fourth term is the trivial-zero sum.**

`- (1/2) log(1 - x^{-2})` is exactly the sum over the trivial zeros
`rho = -2, -4, -6, ...` of `- x^rho / rho`. -/
theorem thm_trivialZeroTerm_hasSum
    {rArgument : ℝ} (hArgument : 1 < rArgument) :
    HasSum (rTrivialZeroContribution rArgument) (rTrivialZeroTerm rArgument) := by
  have hAbs := thm_reducedVariable_abs_lt_one hArgument
  have hSeries :=
    (Real.hasSum_pow_div_log_of_abs_lt_one hAbs).mul_left (1 / 2)
  have hTerm :
      (fun n : ℕ => (1 / 2) *
          ((rArgument⁻¹ ^ 2) ^ (n + 1) / ((n : ℝ) + 1))) =
        rTrivialZeroContribution rArgument := by
    funext n
    unfold rTrivialZeroContribution
    have hNe : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hValue :
      (1 / 2) * -Real.log (1 - rArgument⁻¹ ^ 2) =
        rTrivialZeroTerm rArgument := by
    unfold rTrivialZeroTerm
    ring
  rw [hTerm, hValue] at hSeries
  exact hSeries

/-- Series form of the same identification. -/
theorem thm_trivialZeroTerm_eq_tsum
    {rArgument : ℝ} (hArgument : 1 < rArgument) :
    rTrivialZeroTerm rArgument =
      ∑' n : ℕ, rTrivialZeroContribution rArgument n :=
  (thm_trivialZeroTerm_hasSum hArgument).tsum_eq.symm

/-- Every trivial-zero contribution is strictly positive above `1`, so the
fourth term is a genuine positive correction and not a bookkeeping artefact. -/
theorem thm_trivialZeroContribution_positive
    {rArgument : ℝ} (hArgument : 1 < rArgument) (n : ℕ) :
    0 < rTrivialZeroContribution rArgument n := by
  have hPos : 0 < rArgument := lt_trans zero_lt_one hArgument
  have hInvPos : 0 < rArgument⁻¹ := inv_pos.mpr hPos
  unfold rTrivialZeroContribution
  positivity

/-- The master's channel approximant, with the trivial-zero term displayed as
the sum it is.  This is the exact residual shape of M9a-1: pole, constant, and
the genuine non-trivial zeros. -/
theorem thm_zeroChannelApprox_trivialZero_expansion
    {rArgument : ℝ} (hArgument : 1 < rArgument) (rCutoff : ℝ) :
    rZeroChannelApprox rArgument rCutoff =
      rArgument - (cSymmetricZeroSum rArgument rCutoff).re -
        Real.log (2 * Real.pi) +
        ∑' n : ℕ, rTrivialZeroContribution rArgument n := by
  unfold rZeroChannelApprox
  rw [← thm_trivialZeroTerm_eq_tsum hArgument]
  unfold rTrivialZeroTerm
  ring

/-! Surface audit. -/

#check rTrivialZeroTerm
#check rTrivialZeroContribution
#check thm_trivialZeroTerm_hasSum
#check thm_trivialZeroTerm_eq_tsum
#check thm_zeroChannelApprox_trivialZero_expansion

end RHV2Fresh
