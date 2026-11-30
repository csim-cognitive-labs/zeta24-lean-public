/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.OfflineZeroOrbitDecomposition

/-!
# Round 25-G2C (M.45) — energy-space audit and the stabilized canonical `T` local energy

Mission Tour 25-G2C. `docs/Strategie_Fondatrice_Recherche_RH.md` (M.45) and
`docs/RH_TERMINAL_CLOSURE_GRAPH.md` (§4.3) are the mathematical authority for the scope
of this file.

## What this file proves (unconditional, no `sorry`/`admit`/new axiom)

1. **Stabilization of `VTkernel`** (`VTkernel_succ_eq_of_dominates`,
   `VTkernel_eq_of_ge_horizon`): once the truncation horizon `N` is large enough that
   `p (N+1)` exceeds the window `X`, every later term of the double sum vanishes
   identically (the kernel `energyKernelG` is exactly zero past its window), so
   `VTkernel a X N'` is constant for all `N' ≥ N`. This is an exact algebraic fact about
   the already-proved `VTkernel`/`energyTerm` (`TransformDecomposition.lean`), not a new
   energy and not an estimate.

2. **A canonical, horizon-independent windowed `T` energy**
   (`canonicalTLocalEnergy`, `canonicalTEnergy := canonicalTLocalEnergy aT`): defined by
   evaluating `VTkernel a` at the *smallest* self-consistent horizon
   (`canonicalTHorizon U := ⌈exp U⌉₊`), and proved equal to `VTkernel a (exp U) N` for
   **every** `N` at least that large (`canonicalTLocalEnergy_eq_VTkernel_of_ge_horizon`).
   This is the exact identity `canonical_T_local_energy_eq_VTkernel` requested by the
   mission (Step 2): a DEFINITIONAL/STRUCTURAL theorem, not a coercivity bound. The
   window variable `U` is the same real scale used by `perronResidueProjection`
   (`X = Real.exp U`, see `ZetaUnsmoothedPerronTransformP5.lean:40`), so `U` here is
   literally the same coordinate as the `U` of `offlineOrbitEnergy`/
   `explicitFormulaProjectedChannel` — no reparametrization is introduced.

3. **A named, zero-content restatement of the already-proved P5 orbit energy**
   (`weightedP5OrbitProjectionEnergy`, `offlineOrbitEnergy_eq_weightedP5OrbitProjectionEnergy`,
   `weightedP5OrbitProjectionEnergy_eq_exp_growth`): gives the RHS of
   `offlineOrbitEnergy_eq_weighted_P5_projection_energy` (M.44) the name expected by the
   mission's target signatures, and records its exact exponential growth law. No new
   projector, no new amplitude, no new positivity argument.

## What this file explicitly does NOT prove

The coercive bound

```text
weightedP5OrbitProjectionEnergy ρ hzero U ≤ Cρ * canonicalTEnergy U
```

is **not** established here and is not claimed. `canonicalTEnergy` is indexed by a real
window `X = exp U` and a prime-enumeration weight sequence `aT : ℕ → ℝ`;
`weightedP5OrbitProjectionEnergy` is indexed by a zeta zero `ρ : ℂ`. No identity or
inequality relating a residue of `unsmoothedZetaPerronIntegrand` at an individual zero
`ρ` to the finite quadratic form `VTkernel aT` is currently available anywhere in this
repository (`gram_kernel_psd` only supplies PSD for kernels already presented in
explicit Gram form `Σ_j w_j ψ_{m,j} ψ_{n,j}`; no such Gram presentation of
`energyKernelG` has been formalized in Lean — it is noted as paper-level only in
`Basic.lean`, `gram_kernel_psd` docstring). Constructing that bridge is an explicit
Weil/Guinand-type explicit-formula content and remains the open, high-difficulty
obligation of Round 25-G2C (`docs/RH_TERMINAL_CLOSURE_GRAPH.md` §4.3). No coercivity
theorem, no `Subexponential`/`ExponentialGrowthAlong` instance, and no
`offline_zero_forces_canonical_T_energy_exponential_growth` are introduced by this file.
-/

noncomputable section

namespace RhGap

open scoped ComplexConjugate

/-! ## 1. Stabilization of `VTkernel` past its window -/

/-- The prime-indexing sequence grows at least as fast as `n + 2` (from `p 0 = 2` and
strict monotonicity), giving an explicit, non-arbitrary horizon function below. -/
theorem p_ge_add_two (n : ℕ) : n + 2 ≤ p n := by
  induction n with
  | zero => simp [p_zero]
  | succ k ih =>
    have hstep : p k < p (k + 1) := p_strictMono (Nat.lt_succ_self k)
    omega

/-- If the second prime-height coordinate already exceeds the window `X`, the
corresponding `energyTerm` vanishes exactly (the kernel `energyKernelG` is zero past its
window, `energy_kernel_eq_zero_of_le_G`). -/
theorem energyTerm_eq_zero_of_snd_dominates (a : ℕ → ℝ) (X : ℝ) (m N : ℕ)
    (h : X ≤ (p (N + 1) : ℝ)) :
    energyTerm a X m N = 0 := by
  unfold energyTerm
  have hmax : (p (N + 1) : ℝ) ≤ max ((p (m + 1) : ℝ)) ((p (N + 1) : ℝ)) := le_max_right _ _
  have hz : X - max ((p (m + 1) : ℝ)) ((p (N + 1) : ℝ)) ≤ 0 := by linarith
  rw [max_eq_right hz, mul_zero]

/-- Symmetric version: if the first prime-height coordinate already exceeds the window
`X`, the corresponding `energyTerm` vanishes exactly. -/
theorem energyTerm_eq_zero_of_fst_dominates (a : ℕ → ℝ) (X : ℝ) (N n : ℕ)
    (h : X ≤ (p (N + 1) : ℝ)) :
    energyTerm a X N n = 0 := by
  unfold energyTerm
  have hmax : (p (N + 1) : ℝ) ≤ max ((p (N + 1) : ℝ)) ((p (n + 1) : ℝ)) := le_max_left _ _
  have hz : X - max ((p (N + 1) : ℝ)) ((p (n + 1) : ℝ)) ≤ 0 := by linarith
  rw [max_eq_right hz, mul_zero]

/-- **Exact stabilization step.** Once `p (N+1)` already exceeds the window `X`,
extending the truncation horizon from `N` to `N + 1` adds only vanishing terms: the new
row and column of the double sum are each identically zero. -/
theorem VTkernel_succ_eq_of_dominates (a : ℕ → ℝ) (X : ℝ) (N : ℕ)
    (h : X ≤ (p (N + 1) : ℝ)) :
    VTkernel a X (N + 1) = VTkernel a X N := by
  unfold VTkernel
  have hcol : ∀ m ∈ Finset.range N, energyTerm a X m N = 0 :=
    fun m _ => energyTerm_eq_zero_of_snd_dominates a X m N h
  have hrow : ∀ n ∈ Finset.range N, energyTerm a X N n = 0 :=
    fun n _ => energyTerm_eq_zero_of_fst_dominates a X N n h
  have hdiag : energyTerm a X N N = 0 :=
    energyTerm_eq_zero_of_snd_dominates a X N N h
  rw [Finset.sum_range_succ]
  have hinner : ∀ m ∈ Finset.range N,
      (∑ n ∈ Finset.range (N + 1), energyTerm a X m n)
        = ∑ n ∈ Finset.range N, energyTerm a X m n := by
    intro m hm
    rw [Finset.sum_range_succ, hcol m hm, add_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_range_succ, Finset.sum_congr rfl hrow,
    Finset.sum_const_zero, zero_add, hdiag, add_zero]

/-- **Exact stabilization (all horizons past the first dominating one).** Once one
horizon `N` already dominates the window `X` (`X ≤ p (N+1)`), every larger horizon `N'`
gives the identical value of `VTkernel a X`. Proved by `Nat.le_induction` from
`VTkernel_succ_eq_of_dominates`. -/
theorem VTkernel_eq_of_ge_horizon (a : ℕ → ℝ) (X : ℝ) (N : ℕ)
    (h : X ≤ (p (N + 1) : ℝ)) (N' : ℕ) (hN' : N ≤ N') :
    VTkernel a X N' = VTkernel a X N := by
  induction N', hN' using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hk' : X ≤ (p (k + 1) : ℝ) := by
      have hmono : p (N + 1) ≤ p (k + 1) := p_strictMono.monotone (by omega)
      have hmono' : (p (N + 1) : ℝ) ≤ (p (k + 1) : ℝ) := by exact_mod_cast hmono
      linarith
    rw [VTkernel_succ_eq_of_dominates a X k hk', ih]

/-! ## 2. The stabilized canonical windowed `T` local energy -/

/-- The smallest self-consistent truncation horizon for window `X = exp U`: an explicit,
non-arbitrary natural number (no free choice), guaranteed by `canonicalTHorizon_dominates`
below to already dominate the window. -/
noncomputable def canonicalTHorizon (U : ℝ) : ℕ := Nat.ceil (Real.exp U)

/-- The explicit horizon `canonicalTHorizon U` already dominates the window
`X = exp U`, using `p_ge_add_two` and `Nat.le_ceil`. -/
theorem canonicalTHorizon_dominates (U : ℝ) :
    Real.exp U ≤ (p (canonicalTHorizon U + 1) : ℝ) := by
  have h1 : Real.exp U ≤ (canonicalTHorizon U : ℝ) := Nat.le_ceil _
  have h2 : canonicalTHorizon U + 3 ≤ p (canonicalTHorizon U + 1) := p_ge_add_two _
  have h2' : (canonicalTHorizon U + 3 : ℝ) ≤ (p (canonicalTHorizon U + 1) : ℝ) := by
    exact_mod_cast h2
  linarith

/-- **Canonical windowed `T` local energy (Step 2 target,
`canonical_T_local_energy_eq_VTkernel`).** `VTkernel a` evaluated at window `exp U` and
the smallest self-consistent horizon. Real-valued function of the single real scale `U`,
matching the `U` of `perronResidueProjection`/`offlineOrbitEnergy`. -/
noncomputable def canonicalTLocalEnergy (a : ℕ → ℝ) (U : ℝ) : ℝ :=
  VTkernel a (Real.exp U) (canonicalTHorizon U)

/-- **`canonicalTLocalEnergy` is horizon-independent past its self-consistent
threshold (DEFINITIONAL/STRUCTURAL, not a coercivity bound).** For every truncation
horizon `N` at least as large as `canonicalTHorizon U`, `VTkernel a (exp U) N` already
equals `canonicalTLocalEnergy a U`. In particular `canonicalTLocalEnergy` does not
depend on an arbitrary choice of horizon: any sufficiently large one gives the same
value. -/
theorem canonicalTLocalEnergy_eq_VTkernel_of_ge_horizon
    (a : ℕ → ℝ) (U : ℝ) (N : ℕ) (hN : canonicalTHorizon U ≤ N) :
    canonicalTLocalEnergy a U = VTkernel a (Real.exp U) N := by
  unfold canonicalTLocalEnergy
  exact (VTkernel_eq_of_ge_horizon a (Real.exp U) (canonicalTHorizon U)
    (canonicalTHorizon_dominates U) N hN).symm

/-- **The canonical `T` energy** (`canonicalTLocalEnergy` instantiated at the canonical
weight sequence `aT`, `Basic.lean:1026`, the sequence already used by `Tmode`'s
partition theorems `zero_reconstructed_energy_partition_eq`/
`energy_kernel_class_partition`). This is the priority object identified by the M.45
audit (`docs/Strategie_Fondatrice_Recherche_RH.md`, M.45 §1). -/
noncomputable def canonicalTEnergy (U : ℝ) : ℝ := canonicalTLocalEnergy aT U

theorem canonicalTEnergy_eq_VTkernel_aT_of_ge_horizon (U : ℝ) (N : ℕ)
    (hN : canonicalTHorizon U ≤ N) :
    canonicalTEnergy U = VTkernel aT (Real.exp U) N :=
  canonicalTLocalEnergy_eq_VTkernel_of_ge_horizon aT U N hN

/-! ## 3. Named restatement of the M.44 orbit/P5 energy bridge -/

/-- **Named restatement (zero new content) of the RHS of
`offlineOrbitEnergy_eq_weighted_P5_projection_energy` (M.44).** The mission's target
name `weightedP5OrbitProjectionEnergy` for the already-proved combination of the two
orbit-conjugate P5 projections, each divided by the squared norm of its own `ρ' + 1`
normalization factor. -/
noncomputable def weightedP5OrbitProjectionEnergy
    (ρ : ℂ) (hzero : IsNontrivialZetaZero ρ) (U : ℝ) : ℝ :=
  ‖explicitFormulaProjectedChannel ⟨ρ, hzero⟩ U‖ ^ 2 / ‖ρ + 1‖ ^ 2
    + ‖explicitFormulaProjectedChannel
        ⟨conj ρ, (isNontrivialZetaZero_conj_iff ρ).mpr hzero⟩ U‖ ^ 2
        / ‖conj ρ + 1‖ ^ 2

theorem offlineOrbitEnergy_eq_weightedP5OrbitProjectionEnergy
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    offlineOrbitEnergy ρ U = weightedP5OrbitProjectionEnergy ρ hzero U :=
  offlineOrbitEnergy_eq_weighted_P5_projection_energy hzero U

/-- **Exact exponential growth law of `weightedP5OrbitProjectionEnergy`**, transported
directly from `offline_zero_orbit_energy_eq` (Round 25, unconditional) through the
named restatement above. No new growth argument. -/
theorem weightedP5OrbitProjectionEnergy_eq_exp_growth
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    weightedP5OrbitProjectionEnergy ρ hzero U
      = 2 * ‖offlineZeroAmplitude ρ‖ ^ 2 * Real.exp (2 * (ρ.re - 1 / 2) * U) := by
  rw [← offlineOrbitEnergy_eq_weightedP5OrbitProjectionEnergy hzero U]
  exact offline_zero_orbit_energy_eq hzero U

end RhGap
