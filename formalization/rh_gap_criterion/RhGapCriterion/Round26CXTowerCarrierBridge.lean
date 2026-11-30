/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude
-/
import RhGapCriterion.Round26CWTowerContactRigidity
import RhGapCriterion.Round26AVReflectedDifferenceClosedForm

/-!
# Tour 10CX / Round 26-CX — soldering the tower carrier to the genuine Perron row

Round 26-CW's `towerMode` and `contactRatio` are stated about an **abstract** harmonic-floor
mode `A·exp((β-1/2)·u/m)·cos(γ·u/m+φ)` with `A,β,γ,φ` free real parameters. This module
solders that abstraction onto the repository's actual object: the exact Perron row term
`nontrivialZeroResidueTerm x ρ = reflectedRowCoeff ρ * x ^ ρ` from Round 26-AV. After this
file, CW's two-contact law is a statement about the genuine zeta row (via `reflectedRowCoeff`
and a real nontrivial zero `ρ`), not merely about an abstract carrier.

## Contents

* `towerMode_floor_eq_base_dilation` — the harmonic floor `m` acts on `towerMode` exactly as
  the logarithmic dilation `u ↦ u/m`. This is the *same* substitution `x ↦ x^(1/m)` that
  generates the Möbius tower on the prime side (Round 26-CV): the zero-side floor and the
  prime-side tower are literally the same dilation action, seen through `u = log x`.
* `towerMode_eq_normalized_zeroRow` — for `x = exp u > 0`, the base mode
  `towerMode ‖C‖ ρ.re ρ.im (arg C) 1 u` with `C = reflectedRowCoeff ρ` is *exactly*
  `Re(nontrivialZeroResidueTerm x ρ) / x^(1/2)`, i.e. the genuine Perron row term normalised
  by the critical line and expressed in the `u = log x` coordinate.
* `zeroRow_contactRatio_eq_one_iff_critical_line` — CW's `contactRatio_eq_one_iff`, transported
  along `towerMode_eq_normalized_zeroRow`, restated directly for a genuine nontrivial zeta zero
  (using `nontrivial_zeta_zero_im_ne_zero` for `ρ.im ≠ 0`, so no hypothesis needed to be added).
* `zeroRow_contactRatio_reflect_mul` — the reflection identity, transported to `ρ`.

## Honesty / scope note (repository discipline)

Everything here remains **detector-class**, exactly as in Round 26-CW:

* `contactRatio β γ` is an exact reparametrisation of `β`; `contactRatio_eq_one_iff` (and hence
  `zeroRow_contactRatio_eq_one_iff_critical_line`) is a bijective restatement of `ρ.re = 1/2`,
  not an independent constraint that could force it.
* `towerMode_eq_normalized_zeroRow` is a pure algebraic identity relating two exact expressions
  of the same complex number `nontrivialZeroResidueTerm x ρ`; it introduces no new analytic
  content and proves nothing about the location of `ρ`.
* `towerMode_floor_eq_base_dilation` is a change-of-variables identity; it does not bound, reset,
  or constrain any floor index or any defect.

Nothing in this file assumes or implies the Riemann Hypothesis, zero-freeness of `ζ` in any
strip, boundary vanishing, or any bound on `W`, `N`, `N'(1/2,T)`, or any energy quantity.
Nothing here contradicts, weakens, or bypasses
`RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero` (Round 26-CP/CU); LOCK-H
remains exactly as open as before this file.
-/

noncomputable section

namespace RhGap

open Complex

/-! ## CX-A — the floor is exactly a logarithmic dilation -/

/-- The `m`-th harmonic floor of `towerMode` is exactly the base (`m = 1`) mode evaluated at the
dilated coordinate `u / m`. This is the same substitution `x ↦ x^(1/m)` (i.e. `u ↦ u/m` in
`u = log x` coordinates) that generates the Möbius tower on the prime side. -/
theorem towerMode_floor_eq_base_dilation
    (A beta gamma phi : ℝ) {m : ℕ} (_hm : 0 < m) (u : ℝ) :
    towerMode A beta gamma phi m u = towerMode A beta gamma phi 1 (u / m) := by
  unfold towerMode
  have h1 : (beta - 1 / 2) * u / (m : ℝ) = (beta - 1 / 2) * (u / m) / (1 : ℝ) := by
    rw [div_one]; ring
  have h2 : gamma * u / (m : ℝ) + phi = gamma * (u / m) / (1 : ℝ) + phi := by
    rw [div_one]; ring
  rw [Nat.cast_one, h1, h2]

/-! ## CX-B — the genuine zeta row, normalised by the critical line, is the base mode -/

/-- For `x = exp u > 0` and `C = reflectedRowCoeff ρ`, the base (`m = 1`) tower mode with
amplitude `‖C‖`, floor `ρ.re`, height `ρ.im`, and phase `arg C` is exactly the real part of the
genuine Perron row term `nontrivialZeroResidueTerm x ρ`, normalised by the critical line
`x^(1/2) = exp(u/2)`. -/
theorem towerMode_eq_normalized_zeroRow
    (rho : {rho : ℂ // IsNontrivialZetaZero rho}) (u : ℝ) :
    towerMode ‖reflectedRowCoeff rho‖ (rho : ℂ).re (rho : ℂ).im
        (Complex.arg (reflectedRowCoeff rho)) 1 u
      = (nontrivialZeroResidueTerm (Real.exp u) rho).re / Real.exp (u / 2) := by
  set C := reflectedRowCoeff rho with hCdef
  rw [nontrivialZeroResidueTerm_eq_coeff_mul_cpow, ← hCdef]
  set x : ℝ := Real.exp u with hxdef
  have hxpos : 0 < x := Real.exp_pos u
  have hxC0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
  have hlog : Complex.log (x : ℂ) = (u : ℂ) := by
    rw [← Complex.ofReal_log hxpos.le, hxdef, Real.log_exp]
  have hcpow : (x : ℂ) ^ (rho : ℂ) = Complex.exp ((u : ℂ) * (rho : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hxC0, hlog]
  rw [hcpow]
  set w : ℂ := (u : ℂ) * (rho : ℂ) with hwdef
  have hCeq : C = (‖C‖ : ℂ) * Complex.exp ((Complex.arg C : ℝ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I C).symm
  have hcombine : C * Complex.exp w
      = (‖C‖ : ℂ) * Complex.exp (((Complex.arg C : ℝ) : ℂ) * Complex.I + w) := by
    rw [Complex.exp_add, ← mul_assoc, ← hCeq]
  rw [hcombine]
  have hwre : w.re = u * (rho : ℂ).re := by
    rw [hwdef, Complex.re_ofReal_mul]
  have hwim : w.im = u * (rho : ℂ).im := by
    rw [hwdef, Complex.im_ofReal_mul]
  have hpart_re : (((Complex.arg C : ℝ) : ℂ) * Complex.I + w).re
      = u * (rho : ℂ).re := by
    rw [Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, hwre, zero_add]
  have hpart_im : (((Complex.arg C : ℝ) : ℂ) * Complex.I + w).im
      = Complex.arg C + u * (rho : ℂ).im := by
    rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, hwim]
  rw [Complex.re_ofReal_mul, Complex.exp_re, hpart_re, hpart_im]
  unfold towerMode
  rw [Nat.cast_one, div_one, div_one]
  have hexp_split : Real.exp (u * (rho : ℂ).re)
      = Real.exp (((rho : ℂ).re - 1 / 2) * u) * Real.exp (u / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcos_eq : Real.cos (Complex.arg C + u * (rho : ℂ).im)
      = Real.cos ((rho : ℂ).im * u + Complex.arg C) := by
    congr 1; ring
  rw [hexp_split, hcos_eq]
  have hexp_pos : Real.exp (u / 2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-! ## CX-C — CW's contact law transported onto the real row -/

/-- The critical-line criterion, restated directly for a genuine nontrivial zeta zero: no
hypothesis needed beyond `ρ` being a nontrivial zero, since `ρ.im ≠ 0` is already an
unconditional theorem of this repository. -/
theorem zeroRow_contactRatio_eq_one_iff_critical_line
    (rho : {rho : ℂ // IsNontrivialZetaZero rho}) :
    contactRatio (rho : ℂ).re (rho : ℂ).im = 1 ↔ (rho : ℂ).re = 1 / 2 :=
  contactRatio_eq_one_iff (rho : ℂ).re (rho : ℂ).im
    (nontrivial_zeta_zero_im_ne_zero rho.property)

/-- The reflection identity for the two-contact ratio, transported to a genuine nontrivial zeta
zero. -/
theorem zeroRow_contactRatio_reflect_mul
    (rho : {rho : ℂ // IsNontrivialZetaZero rho}) :
    contactRatio (rho : ℂ).re (rho : ℂ).im
      * contactRatio (1 - (rho : ℂ).re) (rho : ℂ).im = 1 :=
  contactRatio_reflect_mul (rho : ℂ).re (rho : ℂ).im

end RhGap

#check RhGap.towerMode_floor_eq_base_dilation
#check RhGap.towerMode_eq_normalized_zeroRow
#check RhGap.zeroRow_contactRatio_eq_one_iff_critical_line
#check RhGap.zeroRow_contactRatio_reflect_mul

#print axioms RhGap.towerMode_floor_eq_base_dilation
#print axioms RhGap.towerMode_eq_normalized_zeroRow
#print axioms RhGap.zeroRow_contactRatio_eq_one_iff_critical_line
#print axioms RhGap.zeroRow_contactRatio_reflect_mul
