/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25G2CCorrectedTEmbedding

/-!
# Round 25-G2C (M.48) — signal identification and exact Gram representation

Mission M.48. `docs/Strategie_Fondatrice_Recherche_RH.md` (M.48) and
`docs/RH_TERMINAL_CLOSURE_GRAPH.md` are the mathematical authority for the scope of this
file. This file does not reopen or modify any theorem of M.45–M.47: it adds new,
separately-checked content on top of them (append-only supersession of interpretation
only).

## What this file proves (unconditional, no `sorry`/`admit`/new axiom)

1. **§2 target — `VTKERNEL_AT_SIGNAL_EQ_R`.** `fullATCumulative`, the real step-function
   cumulating every `aT n` starting at `n = 0` (unlike `TReal`, which starts at `n = 1`),
   equals `R` exactly at prime heights (`fullATCumulative_at_prime_eq_R`). `VTkernel aT`'s
   Gram decomposition (item 4 below) shows the object actually appearing inside
   `VTkernel aT` at Gram index `j` is the partial cumulative sum `∑_{m ≤ j} aT m`, which is
   exactly `R (j + 1)` (`VTkernel_aT_eq_sum_weighted_R_sq`). `VTkernel aT` is **not** claimed
   to equal `canonicalTEnergy`'s or `Tmode`'s energy in any exact sense beyond this Gram
   identity: `VTKERNEL_AT_IS_EXACT_TMODE_ENERGY` remains false.

2. **§3 target — the corrected-`T`/`R` bridge.** `RChebyshevCorrection`, and
   `correctedTAtPrime_eq_R_add_RChebyshevCorrection`, composing
   `correctedTAtPrime_eq_Tmode_add_boundaryCorrection` (M.47) with
   `round9A_signal_eq_Tmode_plus_boundary` (Round 10) — no new decomposition, an exact
   algebraic recombination. `RChebyshevCorrection_abs_le_log` gives the requested
   logarithmic bound with the explicit constant `|2|`.

3. **§4 target — exact finite Gram representation of `energyKernelG`/`VTkernel aT`.**
   `gramWeight`/`gramIndicator` give an EXACT (not approximate) finite telescoping Gram
   representation of `energyKernelG` at consecutive prime heights, valid at any horizon `N`
   whose window `X` it already dominates (`X ≤ p (N+1)`, the same domination hypothesis
   used throughout M.45): `energyKernelG_eq_gram_sum`. Composing with the already-proved
   `gram_kernel_psd`-style double-sum identity (re-derived here as
   `gram_double_sum_eq_weighted_sum_sq`, since `gram_kernel_psd`'s calculation is a local
   `have`, not an exported identity) gives the target form
   `VTkernel a X N = Σ_j gramWeight X j * (Σ_{m ≤ j} a m)^2`
   (`VTkernel_eq_sum_weighted_cumulative_sq`), specialized to `a = aT` in
   `VTkernel_aT_eq_sum_weighted_R_sq`. `gramWeight_nonneg` proves `gramWeight X j ≥ 0`
   exactly as required.

## What this file explicitly does NOT prove

No terminal normalized `T` energy (`∫ Q(t)²/t² dt`-weighted), no grammar-partition
transport of a normalized energy, no P5-projector functional/coercivity statement, and no
`Subexponential`/`ExponentialGrowthAlong` instance are introduced here. `M.48 §§5–7`
(`TERMINAL_NORMALIZED_T_ENERGY_IDENTIFIED`,
`NORMALIZED_T_ENERGY_GRAMMAR_PARTITION_PROVED`,
`P5_PROJECTOR_REPRESENTED_IN_TERMINAL_ENERGY_SPACE`, `COERCIVITY_PROVED`) remain the open
obligation of Round 25-G2C after this file. The Gram representation proved here is
EXPLICITLY noted (per mission §7) to be a norm decomposition, not a coercivity bound: no
inequality relating `weightedP5OrbitProjectionEnergy` to `canonicalTEnergy`/`VTkernel aT`
is claimed anywhere in this file.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## 1. `fullATCumulative`: the real cumulative `aT`-signal starting at `n = 0` -/

/-- **The full cumulative `aT` signal, as a real step function starting at `n = 0`**
(unlike `TReal`, whose sum starts at `n = 1`). -/
noncomputable def fullATCumulative (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => ((p (n + 1) : ℝ) ≤ x)), aT n

/-- **`fullATCumulative` at prime heights is exactly `R` (§2 target,
`VTKERNEL_AT_SIGNAL_EQ_R`).** Holds for every `m : ℕ`, no lower bound needed (unlike
`TReal_at_prime`, which needs `1 ≤ m`): `R` already includes the `n = 0` term by
definition. -/
theorem fullATCumulative_at_prime_eq_R (m : ℕ) :
    fullATCumulative (p m : ℝ) = R m := by
  have hset : (Finset.range (Nat.floor (p m : ℝ) + 1)).filter
      (fun n => ((p (n + 1) : ℝ) ≤ (p m : ℝ))) = Finset.range m := by
    rw [Nat.floor_natCast]
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hp_le⟩
      by_contra hnot
      push_neg at hnot
      have hlt : p m < p (n + 1) := p_strictMono (by omega)
      have hple : p (n + 1) ≤ p m := by exact_mod_cast hp_le
      omega
    · intro hn
      refine ⟨?_, ?_⟩
      · have hm_le_pm : m ≤ p m := le_p m
        omega
      · have hidx : n + 1 ≤ m := hn
        exact_mod_cast p_strictMono.monotone hidx
  change ∑ n ∈ (Finset.range (Nat.floor (p m : ℝ) + 1)).filter
      (fun n => ((p (n + 1) : ℝ) ≤ (p m : ℝ))), aT n = R m
  rw [hset]
  rfl

/-! ## 2. The corrected-`T`/`R` bridge -/

/-- **The Chebyshev correction between `correctedTAtPrime` and `R` (§3 target).** -/
def RChebyshevCorrection (m : ℕ) : ℝ := (p 0 : ℝ) - Real.log (p m)

/-- **`correctedTAtPrime` decomposes exactly as `R` plus `RChebyshevCorrection` (§3
target).** Composes `correctedTAtPrime_eq_Tmode_add_boundaryCorrection` (M.47) with
`round9A_signal_eq_Tmode_plus_boundary` (Round 10). No new decomposition. -/
theorem correctedTAtPrime_eq_R_add_RChebyshevCorrection (m : ℕ) (hm : 1 ≤ m) :
    correctedTAtPrime m = R m + RChebyshevCorrection m := by
  rw [correctedTAtPrime_eq_Tmode_add_boundaryCorrection,
      round9A_signal_eq_Tmode_plus_boundary hm]
  unfold TChebyshevBoundaryCorrection RChebyshevCorrection
  ring

/-- **Logarithmic bound on `RChebyshevCorrection` (§3 target), explicit constant `|2|`.** -/
theorem RChebyshevCorrection_abs_le_log (m : ℕ) :
    |RChebyshevCorrection m| ≤ |(2 : ℝ)| + Real.log (p m) := by
  have hp0 : (p 0 : ℝ) = 2 := by exact_mod_cast p_zero
  have hlog_nonneg : 0 ≤ Real.log (p m) := by
    apply Real.log_nonneg
    have h2 : (2 : ℝ) ≤ (p m : ℝ) := two_le_p_real m
    linarith
  unfold RChebyshevCorrection
  rw [hp0]
  rw [abs_le]
  have h1 := le_abs_self (2 : ℝ)
  have h2 := neg_abs_le (2 : ℝ)
  constructor <;> linarith [h1, h2, hlog_nonneg]

/-! ## 3. Exact finite Gram representation of `energyKernelG` -/

/-- **Gram weight at prime-index `j`**: the width, clipped to the window `X`, of the
telescoping interval between the real heights `p (j+1)` and `p (j+2)`. Uses `min (·, X)`
rather than an outer `max 0 (·)`: since `min (·, X)` is monotone and `p` is increasing,
nonnegativity is automatic (`gramWeight_nonneg`), with no case split needed. -/
noncomputable def gramWeight (X : ℝ) (j : ℕ) : ℝ :=
  min (p (j + 2) : ℝ) X - min (p (j + 1) : ℝ) X

/-- **Gram indicator**: `1` if prime-index `m` has already entered by Gram-index `j`
(`m ≤ j`), `0` otherwise. -/
noncomputable def gramIndicator (m j : ℕ) : ℝ := if m ≤ j then 1 else 0

/-- **Nonnegativity of `gramWeight` (§4 target, `gramWeight X j ≥ 0`).** Direct consequence
of `p (j+1) ≤ p (j+2)` and the monotonicity of `min (·, X)`. -/
theorem gramWeight_nonneg (X : ℝ) (j : ℕ) : 0 ≤ gramWeight X j := by
  unfold gramWeight
  have hp : (p (j + 1) : ℝ) ≤ (p (j + 2) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : j + 1 ≤ j + 2)
  have := min_le_min hp (le_refl X)
  linarith

/-- **Telescoping sum of `gramWeight` (auxiliary).** For `k ≤ N`,
`∑_{j ∈ [k,N)} gramWeight X j = min (p (N+1)) X - min (p (k+1)) X`. Standard telescoping
identity for the finite-difference sequence `f i := min (p (i+1) : ℝ) X`. -/
theorem gramWeight_sum_Ico (X : ℝ) (k N : ℕ) (h : k ≤ N) :
    ∑ j ∈ Finset.Ico k N, gramWeight X j
      = min (p (N + 1) : ℝ) X - min (p (k + 1) : ℝ) X := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    unfold gramWeight
    ring

/-- Pointwise product of two Gram indicators is the Gram indicator of the max index. -/
theorem gramIndicator_mul (m n j : ℕ) :
    gramIndicator m j * gramIndicator n j = gramIndicator (max m n) j := by
  unfold gramIndicator
  by_cases hmj : m ≤ j <;> by_cases hnj : n ≤ j <;> simp [hmj, hnj]

/-- Generic real fact: `X - min t X = max 0 (X - t)`. -/
theorem sub_min_eq_max_zero_sub (X t : ℝ) : X - min t X = max 0 (X - t) := by
  rcases le_total t X with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- **Exact finite Gram representation of `energyKernelG` (§4 target,
`ENERGY_KERNEL_EXACT_GRAM_REPRESENTATION_PROVED`).** For any horizon `N` whose window `X`
it already dominates (`X ≤ p (N+1)`, the same hypothesis as `canonicalTHorizon_dominates`)
and any `m, n < N`, `energyKernelG X (p (m+1)) (p (n+1))` equals the exact finite Gram sum
`Σ_{j < N} gramWeight X j · gramIndicator m j · gramIndicator n j`. This is a telescoping
identity between real prime heights, with no Riemann/asymptotic approximation. -/
theorem energyKernelG_eq_gram_sum (X : ℝ) (N m n : ℕ) (hm : m < N) (hn : n < N)
    (hX : X ≤ (p (N + 1) : ℝ)) :
    energyKernelG X (p (m + 1) : ℝ) (p (n + 1) : ℝ)
      = ∑ j ∈ Finset.range N, gramWeight X j * gramIndicator m j * gramIndicator n j := by
  have hsum_eq : ∑ j ∈ Finset.range N, gramWeight X j * gramIndicator m j * gramIndicator n j
      = ∑ j ∈ Finset.range N, gramIndicator (max m n) j * gramWeight X j := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← gramIndicator_mul m n j]; ring
  rw [hsum_eq]
  have hpt : ∀ j, gramIndicator (max m n) j * gramWeight X j
      = if max m n ≤ j then gramWeight X j else 0 := by
    intro j; unfold gramIndicator; split_ifs with h <;> ring
  have hfilter : ∑ j ∈ Finset.range N, gramIndicator (max m n) j * gramWeight X j
      = ∑ j ∈ Finset.Ico (max m n) N, gramWeight X j := by
    simp_rw [hpt]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilter, gramWeight_sum_Ico X (max m n) N (by omega)]
  have hkey : (p (max m n + 1) : ℝ) = max ((p (m + 1) : ℝ)) ((p (n + 1) : ℝ)) := by
    rcases le_total m n with h | h
    · rw [max_eq_right h]
      have hple : (p (m + 1) : ℝ) ≤ (p (n + 1) : ℝ) := by
        exact_mod_cast p_strictMono.monotone (by omega)
      rw [max_eq_right hple]
    · rw [max_eq_left h]
      have hple : (p (n + 1) : ℝ) ≤ (p (m + 1) : ℝ) := by
        exact_mod_cast p_strictMono.monotone (by omega)
      rw [max_eq_left hple]
  rw [min_eq_right hX, hkey]
  unfold energyKernelG
  rw [sub_min_eq_max_zero_sub]

/-! ## 4. The Gram-squared form of `VTkernel` -/

/-- **Generic Gram double-sum identity** (re-derivation of the local `have` inside
`gram_kernel_psd`, exported here as a standalone equality rather than only feeding an
inequality). -/
theorem gram_double_sum_eq_weighted_sum_sq {κ ι : Type*} (s : Finset κ) (J : Finset ι)
    (w : ι → ℝ) (ψ : κ → ι → ℝ) (z : κ → ℝ) :
    ∑ m ∈ s, ∑ n ∈ s, z m * z n * (∑ j ∈ J, w j * ψ m j * ψ n j)
      = ∑ j ∈ J, w j * (∑ m ∈ s, z m * ψ m j) ^ 2 := by
  calc ∑ m ∈ s, ∑ n ∈ s, z m * z n * (∑ j ∈ J, w j * ψ m j * ψ n j)
      = ∑ m ∈ s, ∑ n ∈ s, ∑ j ∈ J, z m * z n * (w j * ψ m j * ψ n j) := by
        refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
        rw [Finset.mul_sum]
    _ = ∑ m ∈ s, ∑ j ∈ J, ∑ n ∈ s, z m * z n * (w j * ψ m j * ψ n j) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ j ∈ J, ∑ m ∈ s, ∑ n ∈ s, z m * z n * (w j * ψ m j * ψ n j) := by
        rw [Finset.sum_comm]
    _ = ∑ j ∈ J, w j * (∑ m ∈ s, z m * ψ m j) ^ 2 := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        ring

/-- `energyTerm` unfolds to `a m * a n * energyKernelG X (p (m+1)) (p (n+1))` (the `max`
inside `energyKernelG` is symmetric to the one inside `energyTerm`). -/
theorem energyTerm_eq_mul_energyKernelG (a : ℕ → ℝ) (X : ℝ) (m n : ℕ) :
    energyTerm a X m n = a m * a n * energyKernelG X (p (m + 1) : ℝ) (p (n + 1) : ℝ) := by
  unfold energyTerm energyKernelG
  rw [max_comm (X - max ((p (m + 1) : ℝ)) ((p (n + 1) : ℝ))) 0]

/-- For `j < N`, the partial sum of `a m * gramIndicator m j` over `m ∈ range N` collapses
to the partial cumulative sum over `m ∈ range (j+1)`. -/
theorem partial_cumulative_sum_eq (a : ℕ → ℝ) (N j : ℕ) (hj : j < N) :
    ∑ m ∈ Finset.range N, a m * gramIndicator m j = ∑ m ∈ Finset.range (j + 1), a m := by
  have hpt : ∀ m, a m * gramIndicator m j = if m ≤ j then a m else 0 := by
    intro m; unfold gramIndicator; split_ifs with h <;> ring
  simp_rw [hpt]
  rw [← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- **`VTkernel` as an exact weighted sum of squared partial cumulative sums (§4 target,
`VTkernel_eq_sum_weighted_cumulative_sq`).** Valid at any horizon `N` whose window `X` it
already dominates (`X ≤ p (N+1)`). Composes `energyKernelG_eq_gram_sum` with
`gram_double_sum_eq_weighted_sum_sq`. This is a norm/Gram-representation identity: it is
NOT a coercivity bound and does not relate `VTkernel a X N` to any zero-indexed energy
(mission §7). -/
theorem VTkernel_eq_sum_weighted_cumulative_sq (a : ℕ → ℝ) (X : ℝ) (N : ℕ)
    (hX : X ≤ (p (N + 1) : ℝ)) :
    VTkernel a X N
      = ∑ j ∈ Finset.range N, gramWeight X j * (∑ m ∈ Finset.range (j + 1), a m) ^ 2 := by
  have hstep : VTkernel a X N
      = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          a m * a n * (∑ j ∈ Finset.range N,
            gramWeight X j * gramIndicator m j * gramIndicator n j) := by
    unfold VTkernel
    refine Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (fun n hn => ?_))
    rw [Finset.mem_range] at hm hn
    rw [energyTerm_eq_mul_energyKernelG, energyKernelG_eq_gram_sum X N m n hm hn hX]
  rw [hstep, gram_double_sum_eq_weighted_sum_sq (Finset.range N) (Finset.range N)
    (gramWeight X) (fun m j => gramIndicator m j) a]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [partial_cumulative_sum_eq a N j hj]

/-- **Specialization at `a = aT` (§2/§4 target combined,
`VTKERNEL_AT_SIGNAL_EQ_R`).** The object appearing squared inside `VTkernel aT X N` at
Gram-index `j` is exactly `R (j + 1)`, the cumulative gap residual including `a₀`. -/
theorem VTkernel_aT_eq_sum_weighted_R_sq (X : ℝ) (N : ℕ) (hX : X ≤ (p (N + 1) : ℝ)) :
    VTkernel aT X N = ∑ j ∈ Finset.range N, gramWeight X j * (R (j + 1)) ^ 2 := by
  rw [VTkernel_eq_sum_weighted_cumulative_sq aT X N hX]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hRj : (∑ m ∈ Finset.range (j + 1), aT m) = R (j + 1) := rfl
  rw [hRj]

end RhGap
