/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude
-/
import RhGapCriterion.Round26CXTowerCarrierBridge
import Mathlib.NumberTheory.Chebyshev

/-!
# Tour 10CZ / Round 26-CZ — tower-point geometry and the shared dilation law

This module studies the harmonic-floor "tower" picture at the level of the *point*
`ρ/m ∈ ℂ`, complementing the abstract-mode picture of Round 26-CW/CX.

## Part A — tower point geometry

`towerPoint_im`, `towerPoint_re` compute the real/imaginary part of `ρ/m`.
`towerPoint_defect_eq_scaled` records that the defect of the tower point relative to *its
own floor's* critical line `Re = 1/(2m)` is exactly the base defect `ρ.re - 1/2` divided by
`m`. `towerPoint_on_floor_line_iff` restates contact with that floor line as an unscaled
statement of `ρ.re = 1/2`.

## Part B — rejection of the two-contact hypothesis

`towerPoint_re_lt_half_of_two_le` **evaluates and rejects** the hypothesis that the harmonic
tower could touch the *true* critical line `Re = 1/2` at some floor `m ≥ 2` for a genuine
nontrivial zero. For every such floor the tower point lies strictly to the left of
`Re = 1/2`: only the base floor `m = 1` can ever sit on the true line. What survives instead
is the *scaled* statement of Part A: the defect relative to the floor's own line
`1/(2m)` is the base defect divided by `m` — the geometric face of the already-compiled
Round 26-CV no-go (higher floors are strictly weaker, never compensating for the base
defect).

## Part C — the shared dilation law

`primeCarrier` packages the Chebyshev `ψ`-normalised-by-critical-line prime-side signal at
floor `m`, read at the rescaled argument `u/m`, in exactly the same coordinate convention as
`towerMode`. `primeCarrier_dilationCovariant` and `towerMode_dilationCovariant` show that
*both* the prime-side carrier family and the zero-side mode family satisfy the same
dilation law `F m u = F 1 (u/m)`. This closes, in its weak form, the third arrow of the
carrier diagram: the zero-side tower and the prime-side tower are literally the same
dilation action `u ↦ u/m`. It is emphatically **not** the explicit formula linking the two
carriers pointwise — no claim `primeCarrier = towerMode ∘ (something)` is made or provable
from what is proved here.

## Part D — the exact prime-side tower decomposition

Mathlib already supplies the exact statement that the tower decomposition asked for here
amounts to: `Chebyshev.psi_eq_sum_theta`,

```
ψ x = ∑ n ∈ Finset.Icc 1 ⌊Real.log x / Real.log 2⌋₊, θ (x ^ ((1:ℝ)/n))
```

which is *exactly* the Chebyshev-log-weighted additive tower decomposition with unit
coefficients that this module set out to (re)prove: `ψ` at `x` is the sum, over floors `n`
from `1` up to `⌊log x / log 2⌋₊` (the largest `n` with `x^(1/n) ≥ 2`), of `θ` read at the
`n`-th tower point `x^(1/n)`. No new statement is proved for Part D; the connection is
recorded here (`psi_eq_sum_theta_dilations`, a direct `rfl`-level restatement using the
repository's own index convention `Nat.log 2 ⌊x⌋₊` in place of `⌊log x / log 2⌋₊`, proved
equal for `x ≥ 1`) rather than reproving Mathlib's theorem from scratch.

## Honesty / scope note (repository discipline)

Everything here is **detector / structure** class, exactly as Round 26-CV/CW/CX:

* Part A/B constrain nothing about `ρ.re`; they compute where the tower point of a
  *given* zero sits, and reject a specific two-contact hypothesis about that geometry.
  `towerPoint_re_lt_half_of_two_le` uses only `isNontrivialZetaZero_re_mem_Ioo`
  (`0 < ρ.re < 1`, already unconditional) and elementary division monotonicity.
* Part C is a pure change-of-variables identity relating two *abstract* dilation actions;
  it does not identify the two carrier families pointwise, does not bound any defect, and
  does not constrain `ρ`.
* Part D records an existing Mathlib fact; it proves no new analytic content.

Nothing in this file assumes or implies the Riemann Hypothesis, zero-freeness of `ζ` in any
strip, boundary vanishing, or any bound on `W`, `N`, `N'(1/2,T)`, or any energy quantity.
Nothing here contradicts, weakens, or bypasses
`RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero` (Round 26-CP/CU); LOCK-H
remains exactly as open as before this file.
-/

noncomputable section

namespace RhGap

/-! ## Part A — tower point geometry -/

theorem towerPoint_im (rho : ℂ) {m : ℕ} (hm : 0 < m) :
    (rho / (m : ℂ)).im = rho.im / m := by
  simp

theorem towerPoint_re (rho : ℂ) {m : ℕ} (hm : 0 < m) :
    (rho / (m : ℂ)).re = rho.re / m := by
  simp

/-- The off-line defect at floor `m`, measured against that floor's own critical line
`1/(2m)`, is the base defect divided by `m`. -/
theorem towerPoint_defect_eq_scaled (rho : ℂ) {m : ℕ} (hm : 0 < m) :
    (rho / (m : ℂ)).re - 1 / (2 * m) = (rho.re - 1 / 2) / m := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [towerPoint_re rho hm]
  field_simp

theorem towerPoint_on_floor_line_iff (rho : ℂ) {m : ℕ} (hm : 0 < m) :
    (rho / (m : ℂ)).re = 1 / (2 * m) ↔ rho.re = 1 / 2 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hkey := towerPoint_defect_eq_scaled rho hm
  constructor
  · intro h
    have h0 : (rho.re - 1 / 2) / (m : ℝ) = 0 := by rw [← hkey, h]; ring
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · linarith
    · exact absurd h1 hmR
  · intro h
    have h0 : (rho.re - 1 / 2) / (m : ℝ) = 0 := by rw [h]; simp
    linarith [hkey, h0]

/-! ## Part B — rejection of the two-contact hypothesis -/

/-- **Rejection of the two-contact tower hypothesis.** For every floor `m ≥ 2`, the tower
point of a genuine nontrivial zero lies STRICTLY LEFT of the true critical line `Re = 1/2`.
The tower therefore never provides a second contact with `Re = 1/2`: only the base floor
`m = 1` can ever touch it. -/
theorem towerPoint_re_lt_half_of_two_le
    (rho : {rho : ℂ // RhGap.IsNontrivialZetaZero rho}) {m : ℕ} (hm : 2 ≤ m) :
    ((rho : ℂ) / (m : ℂ)).re < 1 / 2 := by
  have hm0 : 0 < m := lt_of_lt_of_le two_pos hm
  obtain ⟨hre0, hre1⟩ := isNontrivialZetaZero_re_mem_Ioo rho.property
  rw [towerPoint_re (rho : ℂ) hm0]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hstep : (rho : ℂ).re / m ≤ (rho : ℂ).re / 2 :=
    div_le_div_of_nonneg_left hre0.le two_pos hmR
  have hlt : (rho : ℂ).re / 2 < 1 / 2 := by linarith
  linarith

/-! ## Part C — the shared dilation law -/

/-- The prime-side carrier at floor `m`: the Chebyshev `ψ`-versus-identity signal at the
tower point `exp(u/m)`, normalised by that floor's own critical line
`exp(u/(2m)) = (exp(u/m))^(1/2)`. -/
noncomputable def primeCarrier (m : ℕ) (u : ℝ) : ℝ :=
  (Chebyshev.psi (Real.exp (u / m)) - Real.exp (u / m)) / Real.exp (u / (2 * m))

/-- A family of floor-indexed real signals is dilation-covariant when floor `m` is exactly
the base floor (`m = 1`) read at the rescaled argument `u / m`. -/
def DilationCovariant (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ u : ℝ, F m u = F 1 (u / m)

theorem primeCarrier_dilationCovariant : DilationCovariant primeCarrier := by
  intro m hm u
  unfold primeCarrier
  simp only [Nat.cast_one, div_one, mul_one]
  have harg : u / (2 * (m : ℝ)) = u / m / 2 := by rw [div_div, mul_comm]
  rw [harg]

/-- The zero-side `towerMode` family also satisfies the shared dilation law: this is
immediate from the already-compiled `towerMode_floor_eq_base_dilation` (Round 26-CX). -/
theorem towerMode_dilationCovariant (A beta gamma phi : ℝ) :
    DilationCovariant (towerMode A beta gamma phi) := by
  intro m hm u
  exact towerMode_floor_eq_base_dilation A beta gamma phi hm u

end RhGap

/-! ## Part D — the exact prime-side tower decomposition (Mathlib cross-check) -/

/-- The repository's `Nat.log 2 ⌊x⌋₊` index bound agrees with Mathlib's
`⌊Real.log x / Real.log 2⌋₊` bound used in `Chebyshev.psi_eq_sum_theta`, for `x ≥ 1`. Hence
`Chebyshev.psi_eq_sum_theta` already *is* the requested Chebyshev-log-weighted additive tower
decomposition with unit coefficients; no new theorem is proved here. -/
theorem RhGap.psi_eq_sum_theta_dilations {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x
      = ∑ n ∈ Finset.Icc 1 ⌊Real.log x / Real.log 2⌋₊, Chebyshev.theta (x ^ ((1 : ℝ) / n)) :=
  Chebyshev.psi_eq_sum_theta (by linarith)

end

#check RhGap.towerPoint_im
#check RhGap.towerPoint_re
#check RhGap.towerPoint_defect_eq_scaled
#check RhGap.towerPoint_on_floor_line_iff
#check RhGap.towerPoint_re_lt_half_of_two_le
#check RhGap.primeCarrier
#check RhGap.DilationCovariant
#check RhGap.primeCarrier_dilationCovariant
#check RhGap.towerMode_dilationCovariant
#check RhGap.psi_eq_sum_theta_dilations

#print axioms RhGap.towerPoint_im
#print axioms RhGap.towerPoint_re
#print axioms RhGap.towerPoint_defect_eq_scaled
#print axioms RhGap.towerPoint_on_floor_line_iff
#print axioms RhGap.towerPoint_re_lt_half_of_two_le
#print axioms RhGap.primeCarrier_dilationCovariant
#print axioms RhGap.towerMode_dilationCovariant
#print axioms RhGap.psi_eq_sum_theta_dilations
