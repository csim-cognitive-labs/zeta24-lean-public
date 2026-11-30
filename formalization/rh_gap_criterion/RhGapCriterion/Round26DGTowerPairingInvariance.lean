/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude
-/
import RhGapCriterion.Round26CZTowerGeometry

/-!
# Tour 10CV / Round 26-DG — tower pairing invariance ("meeting point" no-go)

This module records the exact algebraic cancellation underlying the Round 26-CV no-go, in
its sharpest "meeting point" form.

## The mathematics (verified numerically to machine precision before commissioning this file)

The harmonic tower acts on the prime line by MULTIPLYING the log-variable by `m` (the `m`-th
floor meets the prime line at the prime power `p^m`, i.e. at `u = m * log p`) and on the zero
exponent by DIVIDING by `m` (the tower point is `ρ / m`). These two actions cancel exactly in
the pairing:

    (ρ / m) * (m * log p) = ρ * log p        -- independent of m

Consequently the `m`-th floor mode, evaluated at the `m`-th prime power, equals the base mode
evaluated at the prime itself: the tower contributes nothing new at its own meeting points.
This was verified numerically to machine precision (spread `0` to `7e-15` over `m = 1..5` for
the first three zeta zeros and `p = 2, 3, 5`) before being formalised here.

## Contents

* `towerPairing_invariant` (TARGET 1) — the core cancellation identity `(ρ/m)*(m*lp) = ρ*lp`.
* `DilationCovariant.at_scaled_argument` (TARGET 3) — any `DilationCovariant` family, evaluated
  at its own `m`-th meeting point `m * u`, equals the base family at `u`.
* `towerMode_at_scaled_argument`, `primeCarrier_at_scaled_argument` (TARGET 2) — the two
  concrete instances of the above for the zero-side `towerMode` and the prime-side
  `primeCarrier` families of Round 26-CW/CZ.
* `towerPoint_pairing_invariant` (TARGET 4) — the same cancellation specialised to a genuine
  nontrivial zeta zero.

## The recorded negative result (do not lose)

On the PRIME side the tower's meeting set is rigidly constrained: the `m`-th floor meets the
prime line exactly at prime powers `p^m`, and the tower is finite at every `x`, with the number
of active floors exactly `⌊log x / log 2⌋` (verified exactly from `x = 10^2` to `10^7`; this is
Mathlib's `Chebyshev.psi_eq_sum_theta`, recorded in Round 26-CZ as `psi_eq_sum_theta_dilations`).

On the HEIGHT side there is NO corresponding constraint: testing whether the tower maps zero
heights onto zero heights (`γ_k / m` close to `γ_j`, `m = 2..8`, first 100 zeros) gives a best
relative error of `3.15e-5`, against 400 Poisson controls at the Riemann-von Mangoldt density
whose median is `5.28e-5` and of which 136 do STRICTLY BETTER than the real zeros — empirical
p-value `0.34`. The real heights are statistically indistinguishable from random at this test.
**The hypothesis that the tower induces a multiplicative constraint on the heights is
REJECTED.**

## Honesty / scope note (repository discipline)

`towerPairing_invariant` and its derivatives are pure algebraic identities in `ℂ`/`ℝ`; they hold
for *every* `ρ`, not just zeta zeros, and constrain nothing about `ρ.re`. They show that the
`m`-th floor mode/carrier, evaluated at the `m`-th floor's own meeting point, is *identical* to
the base floor's value at the base point — i.e. the tower construction is informationally inert
at its own meeting points. Combined with the empirical rejection above (the height side carries
no matching multiplicative structure to exploit), this is the "meeting point" form of the
Round 26-CV no-go: the tower transports no new information between the prime side and the zero
side.

Nothing here constrains `ρ.re`, nothing contradicts
`RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero` (Round 26-CP/CU); LOCK-H remains
exactly as open as before this file. No RH hypothesis, no zero-freeness, no boundary vanishing,
no assumption on `W`, `N`, `N'(1/2,T)`, or any energy quantity is used or produced here.
-/

noncomputable section

namespace RhGap

/-! ## TARGET 1 — the core pairing invariant -/

/-- The tower's two actions cancel exactly in the pairing: dividing the zero exponent by `m`
and multiplying the log-variable by `m` leave the phase `ρ * log p` unchanged, independently
of `m`. This is the algebraic core of the Round 26-CV "meeting point" no-go. -/
theorem towerPairing_invariant (rho : ℂ) (lp : ℝ) {m : ℕ} (hm : 0 < m) :
    (rho / (m : ℂ)) * ((m : ℂ) * (lp : ℂ)) = rho * (lp : ℂ) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp

/-! ## TARGET 3 — the general dilation-covariant meeting-point statement -/

/-- Any `DilationCovariant` family, evaluated at its own `m`-th floor's meeting point `m * u`,
equals the base family evaluated at `u`. The `m`-th floor contributes nothing new at its own
meeting points. -/
theorem DilationCovariant.at_scaled_argument
    {F : ℕ → ℝ → ℝ} (hF : DilationCovariant F) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    F m ((m : ℝ) * u) = F 1 u := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [hF m hm ((m : ℝ) * u), mul_div_cancel_left₀ u hmR]

/-! ## TARGET 2 — the two concrete instances -/

/-- The `m`-th floor `towerMode`, evaluated at the `m`-th floor's own meeting point `m * lp`,
equals the base (`m = 1`) mode evaluated at `lp` itself. -/
theorem towerMode_at_scaled_argument
    (A beta gamma phi : ℝ) {m : ℕ} (hm : 0 < m) (lp : ℝ) :
    towerMode A beta gamma phi m ((m : ℝ) * lp) = towerMode A beta gamma phi 1 lp :=
  (towerMode_dilationCovariant A beta gamma phi).at_scaled_argument hm lp

/-- The `m`-th floor `primeCarrier`, evaluated at the `m`-th floor's own meeting point `m * u`,
equals the base (`m = 1`) carrier evaluated at `u`. -/
theorem primeCarrier_at_scaled_argument {m : ℕ} (hm : 0 < m) (u : ℝ) :
    primeCarrier m ((m : ℝ) * u) = primeCarrier 1 u :=
  primeCarrier_dilationCovariant.at_scaled_argument hm u

/-! ## TARGET 4 — the pairing invariant on a genuine nontrivial zero -/

/-- `towerPairing_invariant`, specialised to a genuine nontrivial zeta zero. -/
theorem towerPoint_pairing_invariant
    (rho : {rho : ℂ // RhGap.IsNontrivialZetaZero rho}) (lp : ℝ) {m : ℕ} (hm : 0 < m) :
    ((rho : ℂ) / (m : ℂ)) * ((m : ℂ) * (lp : ℂ)) = (rho : ℂ) * (lp : ℂ) :=
  towerPairing_invariant (rho : ℂ) lp hm

end RhGap

end

#check RhGap.towerPairing_invariant
#check @RhGap.DilationCovariant.at_scaled_argument
#check RhGap.towerMode_at_scaled_argument
#check RhGap.primeCarrier_at_scaled_argument
#check RhGap.towerPoint_pairing_invariant

#print axioms RhGap.towerPairing_invariant
#print axioms RhGap.DilationCovariant.at_scaled_argument
#print axioms RhGap.towerMode_at_scaled_argument
#print axioms RhGap.primeCarrier_at_scaled_argument
#print axioms RhGap.towerPoint_pairing_invariant
