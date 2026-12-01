/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ScaleRigidity

/-!
# Tour 10CW / Round 26-CW — two-contact Möbius-tower rigidity and cocycle obstruction

This module formalizes four independent algebraic families around the harmonic-floor
"tower" picture of a hypothetical zero `ρ = β + iγ` and around the `Transform6` cross
channel.

## Family 1 — two-contact tower rigidity

The `m`-th harmonic floor mode after normalisation by that floor's line `1/(2m)` is
`F_m(u) = A·exp((β-1/2)·u/m)·cos(γ·u/m+φ)`. At a "contact" `cos(γ·u/m+φ)=0` the slope has
modulus `|A|·(|γ|/m)·exp((β-1/2)·u/m)`, consecutive contacts are separated by
`Δu = π·m/γ`, and the ratio of slopes at two consecutive contacts is
`exp((β-1/2)·π/γ)`, independent of the floor index `m`. This `m`-cancellation is the whole
content of `contact_slope_ratio_eq_contactRatio`.

## Family 2 — reflection / symmetric defect

`contactRatio β γ · contactRatio (1-β) γ = 1` always; off the critical line the symmetric
two-contact defect `contactRatio β γ + contactRatio (1-β) γ` is strictly above `2`.

## Family 3 — Cayley cross-check and tower invariance

`contactRatio β γ = 1` is shown to be the *same* statement, word for word, as the Cayley
gain being unit modulus (`cayley_unit_iff_on_half` from `Harmonic.lean`), and the Cayley
multiplier is literally unchanged (not merely invariant up to a constant) when transported
to any floor `m·ρ ↦ ρ`.

## Family 4 — cocycle obstruction

The cross indicator `grammarCrossV2` (from `ScaleRigidity.lean`,
`grammarCrossV2 s t = if s = t then 0 else 1`) equals `1` on both directed transitions
`1 → 5` and `5 → 1`, so its sum around the length-two cycle `1 → 5 → 1` is `2`. Every
coboundary `ψ t - ψ s`, by contrast, sums to `0` around any cycle. Hence no potential
function `ψ : ℕ → ℝ` represents the cross channel as a coboundary
(`cross_not_coboundary`), for *every* `ψ` at once.

## Honesty / scope note (repository discipline)

All four families here are **rigidity / detector** results, not obstructions that reduce
the strength of any open lock:

* `contactRatio` is an exact reparametrisation of `β`: `contactRatio_eq_one_iff` is a
  bijective restatement of `β = 1/2`, not an independent constraint on `β`. Likewise
  `contactRatio_eq_one_iff_cayley_unit` shows this restatement coincides with the already
  known Cayley-unit criterion; it supplies a cross-check, not new information.
* `cayley_multiplier_tower_invariant` is a purely algebraic identity (`m·(ρ/m) = ρ`) with
  no analytic content about zeros, order, or location.
* `cross_not_coboundary` closes the *oriented-coboundary* route to eliminating the cross
  channel (quantified over every potential `ψ`), and only that route. It says nothing about
  the *magnitude* of the cross channel, about `W`, about `N'(1/2,T)`, and nothing about
  zero-freeness.

Nothing in this file assumes or implies the Riemann Hypothesis, zero-freeness of `ζ` in any
strip, boundary vanishing, or any bound on `W`, `N`, `N'(1/2,T)`, or any energy quantity.
Nothing here contradicts, weakens, or bypasses
`RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero` (Round 26-CP/CU); LOCK-H
remains exactly as open as before this file.

## Addendum — end-to-end two-contact composite

Three further theorems compose the derivative formula, the contact-slope magnitude, and the
`m`-cancellation into a single end-to-end statement about the actual `deriv` of `towerMode`
at two *consecutive contacts* (`contact_slope_ratio_towerMode`), record that this composite
ratio is the same across floors `m` and `m'` (`contact_slope_ratio_floor_independent`), and
restate the critical-line criterion directly on this real `deriv`-carrier
(`contact_slope_ratio_eq_one_iff_critical_line`). These are still **detector-class**: exactly
the same reparametrisation of `β` as `contactRatio_eq_one_iff`, now expressed on the literal
`deriv (towerMode ...)` object instead of on the abstract `contactRatio` envelope. They add no
new constraint on `β`, contradict nothing in CP/CU, and leave LOCK-H exactly as open as before.
-/

noncomputable section

namespace RhGap

/-! ## Family 1 — two-contact tower rigidity -/

/-- The exact `m`-independent ratio of slopes at two consecutive tower contacts. -/
noncomputable def contactRatio (beta gamma : ℝ) : ℝ :=
  Real.exp ((beta - 1 / 2) * Real.pi / gamma)

/-- The `m`-th harmonic floor mode, normalised by the floor's own line `1/(2m)`. -/
noncomputable def towerMode (A beta gamma phi : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  A * Real.exp ((beta - 1 / 2) * u / m) * Real.cos (gamma * u / m + phi)

theorem hasDerivAt_towerMode (A beta gamma phi : ℝ) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    HasDerivAt (towerMode A beta gamma phi m)
      (A * Real.exp ((beta - 1 / 2) * u / m) *
        (((beta - 1 / 2) / m) * Real.cos (gamma * u / m + phi)
          - (gamma / m) * Real.sin (gamma * u / m + phi))) u := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hf1 : HasDerivAt (fun u : ℝ => (beta - 1 / 2) * u / m) ((beta - 1 / 2) / m) u :=
    hasDerivAt_const_mul (beta - 1 / 2) |>.div_const (m : ℝ)
  have hf2 : HasDerivAt (fun u : ℝ => gamma * u / m + phi) (gamma / m) u := by
    have h0 : HasDerivAt (fun u : ℝ => gamma * u / m) (gamma / m) u :=
      hasDerivAt_const_mul gamma |>.div_const (m : ℝ)
    simpa using h0.add_const phi
  have hexp := hf1.exp
  have hcos := hf2.cos
  have hmul := hexp.mul hcos
  have hfinal := hmul.const_mul A
  have heq : towerMode A beta gamma phi m
      = fun u : ℝ => A * (Real.exp ((beta - 1 / 2) * u / m) * Real.cos (gamma * u / m + phi)) := by
    funext u; unfold towerMode; ring
  rw [heq]
  refine hfinal.congr_deriv ?_
  ring

theorem abs_deriv_towerMode_at_contact
    (A beta gamma phi : ℝ) {m : ℕ} (hm : 0 < m) {u : ℝ}
    (hc : Real.cos (gamma * u / m + phi) = 0) :
    |A * Real.exp ((beta - 1 / 2) * u / m) *
        (((beta - 1 / 2) / m) * Real.cos (gamma * u / m + phi)
          - (gamma / m) * Real.sin (gamma * u / m + phi))|
      = |A| * (|gamma| / m) * Real.exp ((beta - 1 / 2) * u / m) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hexp_pos : 0 < Real.exp ((beta - 1 / 2) * u / m) := Real.exp_pos _
  have hpyth := Real.sin_sq_add_cos_sq (gamma * u / m + phi)
  rw [hc] at hpyth
  have hsinsq : Real.sin (gamma * u / m + phi) ^ 2 = 1 := by nlinarith [hpyth]
  have hsin_abs : |Real.sin (gamma * u / m + phi)| = 1 := by
    have habs_sq : |Real.sin (gamma * u / m + phi)| ^ 2 = 1 := by
      rw [sq_abs]; exact hsinsq
    nlinarith [abs_nonneg (Real.sin (gamma * u / m + phi)), habs_sq]
  have hstep :
      A * Real.exp ((beta - 1 / 2) * u / m) *
          (((beta - 1 / 2) / m) * Real.cos (gamma * u / m + phi)
            - (gamma / m) * Real.sin (gamma * u / m + phi))
        = -(A * Real.exp ((beta - 1 / 2) * u / m) * (gamma / m)
            * Real.sin (gamma * u / m + phi)) := by
    rw [hc]; ring
  rw [hstep, abs_neg, abs_mul, abs_mul, abs_mul, hsin_abs, mul_one,
    abs_of_pos hexp_pos, abs_div, abs_of_nonneg hm0]
  ring

theorem contact_succ (gamma phi : ℝ) {m : ℕ} (hm : 0 < m) (hgamma : gamma ≠ 0) {u : ℝ}
    (hc : Real.cos (gamma * u / m + phi) = 0) :
    Real.cos (gamma * (u + Real.pi * m / gamma) / m + phi) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : gamma * (u + Real.pi * m / gamma) / m + phi
      = (gamma * u / m + phi) + Real.pi := by
    field_simp
    ring
  rw [harg, Real.cos_add_pi, hc, neg_zero]

theorem contact_slope_ratio_eq_contactRatio
    (beta gamma : ℝ) {m : ℕ} (hm : 0 < m) (hgamma : gamma ≠ 0) (u : ℝ) :
    Real.exp ((beta - 1 / 2) * (u + Real.pi * m / gamma) / m)
        / Real.exp ((beta - 1 / 2) * u / m)
      = contactRatio beta gamma := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold contactRatio
  rw [← Real.exp_sub]
  congr 1
  field_simp
  ring

theorem contactRatio_eq_one_iff (beta gamma : ℝ) (hgamma : gamma ≠ 0) :
    contactRatio beta gamma = 1 ↔ beta = 1 / 2 := by
  have hexp1 : ∀ x : ℝ, Real.exp x = 1 ↔ x = 0 := by
    intro x
    constructor
    · intro h
      have := congrArg Real.log h
      rwa [Real.log_exp, Real.log_one] at this
    · intro h; rw [h, Real.exp_zero]
  unfold contactRatio
  rw [hexp1]
  constructor
  · intro h
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    by_contra hne
    have hnum : (beta - 1 / 2) ≠ 0 := fun h0 => hne (by linarith)
    exact (div_ne_zero (mul_ne_zero hnum hpi) hgamma) h
  · intro h; rw [h]; ring

/-! ## Family 2 — reflection / symmetric defect -/

theorem contactRatio_reflect_mul (beta gamma : ℝ) :
    contactRatio beta gamma * contactRatio (1 - beta) gamma = 1 := by
  unfold contactRatio
  rw [← Real.exp_add]
  have hz : (beta - 1 / 2) * Real.pi / gamma + (1 - beta - 1 / 2) * Real.pi / gamma = 0 := by
    ring
  rw [hz, Real.exp_zero]

theorem contactRatio_pos (beta gamma : ℝ) : 0 < contactRatio beta gamma :=
  Real.exp_pos _

theorem contactRatio_symmetric_defect_pos
    (beta gamma : ℝ) (hgamma : gamma ≠ 0) (hbeta : beta ≠ 1 / 2) :
    2 < contactRatio beta gamma + contactRatio (1 - beta) gamma := by
  have hR := contactRatio_pos beta gamma
  have hmul := contactRatio_reflect_mul beta gamma
  have hRne1 : contactRatio beta gamma ≠ 1 := fun h =>
    hbeta ((contactRatio_eq_one_iff beta gamma hgamma).mp h)
  have hRp' : contactRatio (1 - beta) gamma = 1 / contactRatio beta gamma := by
    rw [eq_div_iff hR.ne']
    rw [mul_comm]
    exact hmul
  have hdefect :=
    reciprocal_gain_defect (contactRatio beta gamma) 1 hR.ne' one_ne_zero
  simp only [div_one, mul_one] at hdefect
  have hsq_pos : 0 < (contactRatio beta gamma - 1) ^ 2 := by
    have hne : contactRatio beta gamma - 1 ≠ 0 := sub_ne_zero.mpr hRne1
    positivity
  have hratio_pos : 0 < (contactRatio beta gamma - 1) ^ 2 / contactRatio beta gamma :=
    div_pos hsq_pos hR
  rw [hRp']
  nlinarith [hdefect, hratio_pos]

/-! ## Family 3 — Cayley cross-check and tower invariance -/

theorem contactRatio_eq_one_iff_cayley_unit (beta gamma : ℝ) (hgamma : gamma ≠ 0) :
    contactRatio beta gamma = 1 ↔ beta ^ 2 + gamma ^ 2 = (beta - 1) ^ 2 + gamma ^ 2 := by
  rw [contactRatio_eq_one_iff beta gamma hgamma, cayley_unit_iff_on_half beta gamma]

theorem cayley_multiplier_tower_invariant (rho : ℂ) {m : ℕ} (hm : 0 < m) :
    -((m : ℂ) * (rho / m)) / ((m : ℂ) * (rho / m) - 1) = -rho / (rho - 1) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have heq : (m : ℂ) * (rho / m) = rho := by field_simp
  rw [heq]

/-! ## Family 4 — cocycle obstruction -/

theorem cross_cycle_sum_eq_two :
    (grammarCrossV2 1 5 : ℝ) + (grammarCrossV2 5 1 : ℝ) = 2 := by
  norm_num [grammarCrossV2]

theorem coboundary_cycle_sum_eq_zero (psi : ℕ → ℝ) :
    (psi 5 - psi 1) + (psi 1 - psi 5) = 0 := by
  ring

/-- **Cocycle obstruction.** No potential function represents the cross channel as a
coboundary. This closes the oriented-coboundary route as a means of eliminating the cross
(and hence the common/global) direction: quantified over ALL potentials. -/
theorem cross_not_coboundary (psi : ℕ → ℝ) :
    ¬ ((grammarCrossV2 1 5 : ℝ) = psi 5 - psi 1 ∧ (grammarCrossV2 5 1 : ℝ) = psi 1 - psi 5) := by
  rintro ⟨h1, h5⟩
  have hsum := cross_cycle_sum_eq_two
  rw [h1, h5] at hsum
  have hzero := coboundary_cycle_sum_eq_zero psi
  linarith

/-! ## Addendum — end-to-end two-contact composite -/

/-- The ratio of the actual `|deriv (towerMode ...)|` at two consecutive contacts equals
`contactRatio beta gamma`, independent of `m`. -/
theorem contact_slope_ratio_towerMode
    (A beta gamma phi : ℝ) {m : ℕ} (hm : 0 < m) (hgamma : gamma ≠ 0) (hA : A ≠ 0)
    {u : ℝ} (hc : Real.cos (gamma * u / m + phi) = 0) :
    |deriv (towerMode A beta gamma phi m) (u + Real.pi * m / gamma)|
        / |deriv (towerMode A beta gamma phi m) u|
      = contactRatio beta gamma := by
  have hd1 := (hasDerivAt_towerMode A beta gamma phi hm u).deriv
  have hd2 := (hasDerivAt_towerMode A beta gamma phi hm (u + Real.pi * m / gamma)).deriv
  have hc2 := contact_succ gamma phi hm hgamma hc
  rw [hd1, hd2, abs_deriv_towerMode_at_contact A beta gamma phi hm hc,
      abs_deriv_towerMode_at_contact A beta gamma phi hm hc2]
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfac : |A| * (|gamma| / (m : ℝ)) ≠ 0 :=
    mul_ne_zero (abs_ne_zero.mpr hA) (div_ne_zero (abs_ne_zero.mpr hgamma) hmR)
  rw [mul_div_mul_left _ _ hfac]
  exact contact_slope_ratio_eq_contactRatio beta gamma hm hgamma u

/-- The two-contact slope ratio is the SAME for every floor: the tower transports it
unchanged. -/
theorem contact_slope_ratio_floor_independent
    (A beta gamma phi : ℝ) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (hgamma : gamma ≠ 0) (hA : A ≠ 0)
    {u v : ℝ} (hc : Real.cos (gamma * u / m + phi) = 0)
    (hc' : Real.cos (gamma * v / m' + phi) = 0) :
    |deriv (towerMode A beta gamma phi m) (u + Real.pi * m / gamma)|
        / |deriv (towerMode A beta gamma phi m) u|
      =
    |deriv (towerMode A beta gamma phi m') (v + Real.pi * m' / gamma)|
        / |deriv (towerMode A beta gamma phi m') v| := by
  rw [contact_slope_ratio_towerMode A beta gamma phi hm hgamma hA hc,
      contact_slope_ratio_towerMode A beta gamma phi hm' hgamma hA hc']

/-- The critical-line characterisation, restated directly on the real `deriv`-carrier. -/
theorem contact_slope_ratio_eq_one_iff_critical_line
    (A beta gamma phi : ℝ) {m : ℕ} (hm : 0 < m) (hgamma : gamma ≠ 0) (hA : A ≠ 0)
    {u : ℝ} (hc : Real.cos (gamma * u / m + phi) = 0) :
    |deriv (towerMode A beta gamma phi m) (u + Real.pi * m / gamma)|
        / |deriv (towerMode A beta gamma phi m) u| = 1
      ↔ beta = 1/2 := by
  rw [contact_slope_ratio_towerMode A beta gamma phi hm hgamma hA hc,
      contactRatio_eq_one_iff beta gamma hgamma]

end RhGap

#check RhGap.contactRatio
#check RhGap.towerMode
#check RhGap.hasDerivAt_towerMode
#check RhGap.abs_deriv_towerMode_at_contact
#check RhGap.contact_succ
#check RhGap.contact_slope_ratio_eq_contactRatio
#check RhGap.contactRatio_eq_one_iff
#check RhGap.contactRatio_reflect_mul
#check RhGap.contactRatio_pos
#check RhGap.contactRatio_symmetric_defect_pos
#check RhGap.contactRatio_eq_one_iff_cayley_unit
#check RhGap.cayley_multiplier_tower_invariant
#check RhGap.cross_cycle_sum_eq_two
#check RhGap.coboundary_cycle_sum_eq_zero
#check RhGap.cross_not_coboundary
#check RhGap.contact_slope_ratio_towerMode
#check RhGap.contact_slope_ratio_floor_independent
#check RhGap.contact_slope_ratio_eq_one_iff_critical_line

#print axioms RhGap.hasDerivAt_towerMode
#print axioms RhGap.abs_deriv_towerMode_at_contact
#print axioms RhGap.contact_succ
#print axioms RhGap.contact_slope_ratio_eq_contactRatio
#print axioms RhGap.contactRatio_eq_one_iff
#print axioms RhGap.contactRatio_reflect_mul
#print axioms RhGap.contactRatio_pos
#print axioms RhGap.contactRatio_symmetric_defect_pos
#print axioms RhGap.contactRatio_eq_one_iff_cayley_unit
#print axioms RhGap.cayley_multiplier_tower_invariant
#print axioms RhGap.cross_cycle_sum_eq_two
#print axioms RhGap.coboundary_cycle_sum_eq_zero
#print axioms RhGap.cross_not_coboundary
#print axioms RhGap.contact_slope_ratio_towerMode
#print axioms RhGap.contact_slope_ratio_floor_independent
#print axioms RhGap.contact_slope_ratio_eq_one_iff_critical_line
