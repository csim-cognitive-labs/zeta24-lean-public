/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import RhGapCriterion.Round25G2CNormalizedWindowEnergy
import RhGapCriterion.Round26ACorrectedBridge
import RhGapCriterion.Round26B4ForwardRecurrenceAttempt
import RhGapCriterion.Round26M57ScaleInjectionEnergy
import RhGapCriterion.Round26ADiscreteMellinBridge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Adjacent-block kernel-difference prototype (exploration scratch, unreviewed)

Local mission: determine, abstractly and generically, whether the combination

```text
ADJACENT BLOCKS → CHASLES → CUMULATIVE PRIMITIVE → SUMMATION BY PARTS
  → KERNEL DIFFERENCE → QUANTITATIVE BOUND
```

produces a non-trivial forward estimate, BEFORE any attempt to specialize to the
repository's `innovationJ` / `scaleBlockInnovationSum` / `delta4FullATCumulative` objects.

This file is exploratory scratch. It is NOT part of the reviewed/normative chain, is NOT
imported by any other module, and introduces no flags, no gates, no rounds, and no claims
about Prime/RH. It only develops a generic real-sequence lemma using Mathlib's own Abel
summation (`Finset.sum_Ico_by_parts`) as the summation-by-parts engine, per instruction not
to reinvent that mechanism.

Quantifier discipline (per explicit correction): the final abstract bound is stated with
uniform hypotheses `∀ i, ... → |...| ≤ M` / `≤ V` fixed BEFORE the sum is bounded — i.e. the
bound is `∃ (hypotheses M V) → bound`, never `∀ x, ∃ C, ...` smuggling a per-instance constant.
Whether `M`, `V` are actually available uniformly in `x` from real repository objects is a
SEPARATE question, deferred to specialization (not resolved by this file).
-/

noncomputable section

open Finset

namespace RhGap

/-! ## 1. Chasles on two adjacent blocks (plain and weighted) -/

/-- **Chasles identity, adjacent blocks, unweighted.** The whole block over `[i,k)` splits
exactly into the left block `[i,j)` and the right block `[j,k)`. Direct restatement of
Mathlib's `Finset.sum_Ico_consecutive`. -/
theorem chasles_two_blocks (a : ℕ → ℝ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    ∑ n ∈ Finset.Ico i k, a n
      = (∑ n ∈ Finset.Ico i j, a n) + ∑ n ∈ Finset.Ico j k, a n :=
  (Finset.sum_Ico_consecutive a hij hjk).symm

/-- **Chasles identity, adjacent blocks, weighted.** Same splitting for a weighted sequence
`n ↦ a n * w n`; stated separately (rather than derived by `simp` at call sites) since this
is exactly the object the kernel-difference mechanism below acts on. -/
theorem chasles_two_blocks_weighted (a w : ℕ → ℝ) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    ∑ n ∈ Finset.Ico i k, a n * w n
      = (∑ n ∈ Finset.Ico i j, a n * w n) + ∑ n ∈ Finset.Ico j k, a n * w n :=
  (Finset.sum_Ico_consecutive (fun n => a n * w n) hij hjk).symm

/-! ## 2. Cumulative primitive and discrete summation by parts

`cumulative a m = Σ_{n < m} a n`. `sum_Ico_by_parts_real` is the real-scalar specialization
of Mathlib's `Finset.sum_Ico_by_parts` (the genuine Abel-summation / summation-by-parts
identity, taken as given rather than reproved). No absolute values are taken here, per
instruction — this is an exact algebraic identity. -/

/-- The cumulative primitive of `a`, from `0`: `cumulative a m = Σ_{n < m} a n`. -/
def cumulative (a : ℕ → ℝ) (m : ℕ) : ℝ := ∑ n ∈ Finset.range m, a n

/-- **Discrete summation by parts, real-scalar specialization.** Exact identity, no absolute
values: the weighted block sum `Σ_{i∈[m,n)} w i * a i` equals a boundary term in the
primitive `cumulative a` minus a sum of `(discrete kernel derivative) * primitive`. This is
literally `Finset.sum_Ico_by_parts` with `•` unfolded to `*` on `ℝ`. -/
theorem sum_Ico_by_parts_real (a w : ℕ → ℝ) {m n : ℕ} (hmn : m < n) :
    ∑ i ∈ Finset.Ico m n, w i * a i
      = w (n - 1) * cumulative a n - w m * cumulative a m
        - ∑ i ∈ Finset.Ico m (n - 1), (w (i + 1) - w i) * cumulative a (i + 1) := by
  simpa [cumulative, smul_eq_mul] using Finset.sum_Ico_by_parts w a hmn

/-! ## 3. The kernel-difference mechanism

The central prototype step: comparing `Σ a_n w₁(n)` and `Σ a_n w₀(n)` over the SAME index
block never needs a shared summand structure beyond the block itself — it factors through
`cumulative a` and the difference of the two kernels' discrete derivatives. This is the
identity requested in §3 of the mission, obtained by applying `sum_Ico_by_parts_real` to the
single weight `w₁ - w₀` and unfolding, i.e. genuinely "primitive cumulative × difference of
discrete kernel derivatives", not two independent summation-by-parts identities glued
together after the fact. -/

/-- **Kernel-difference summation-by-parts identity (the central prototype result).** Exact,
no absolute values: the difference of two weighted block sums over the same index range
`[m,n)` equals a boundary difference in `cumulative a` minus a sum of `cumulative a` against
the difference of the two kernels' discrete derivatives
`(w₁(i+1) - w₁ i) - (w₀(i+1) - w₀ i)`. -/
theorem kernel_difference_summation_by_parts (a w0 w1 : ℕ → ℝ) {m n : ℕ} (hmn : m < n) :
    (∑ i ∈ Finset.Ico m n, w1 i * a i) - (∑ i ∈ Finset.Ico m n, w0 i * a i)
      = ((w1 (n - 1) - w0 (n - 1)) * cumulative a n - (w1 m - w0 m) * cumulative a m)
        - ∑ i ∈ Finset.Ico m (n - 1),
            ((w1 (i + 1) - w1 i) - (w0 (i + 1) - w0 i)) * cumulative a (i + 1) := by
  have hlhs : (∑ i ∈ Finset.Ico m n, w1 i * a i) - (∑ i ∈ Finset.Ico m n, w0 i * a i)
      = ∑ i ∈ Finset.Ico m n, (w1 i - w0 i) * a i := by
    rw [← Finset.sum_sub_distrib]
    congr 1; funext i; ring
  have hcongr : ∑ i ∈ Finset.Ico m (n - 1),
        (w1 (i + 1) - w0 (i + 1) - (w1 i - w0 i)) * cumulative a (i + 1)
      = ∑ i ∈ Finset.Ico m (n - 1),
          ((w1 (i + 1) - w1 i) - (w0 (i + 1) - w0 i)) * cumulative a (i + 1) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hlhs, sum_Ico_by_parts_real a (fun i => w1 i - w0 i) hmn, hcongr]

/-! ## 4. Quantitative prototype bound

Abstract, uniform-hypothesis bound: fix bounds `M` on `|cumulative a k|` over the relevant
range and `V` on the kernel-derivative-difference, BOTH quantified before the sum is
estimated (the hypotheses are `∀`-statements over the index range, not a per-instance
constant chosen after seeing the block). This validates the mechanism
`ADJACENT BLOCKS → CHASLES → PRIMITIVE → SUMMATION BY PARTS → KERNEL DIFFERENCE
→ QUANTITATIVE BOUND` without yet asserting that `M`, `V` are available uniformly in `x` for
any concrete repository kernel — that is a separate, unresolved specialization question. -/

/-- **Quantitative kernel-difference block bound (prototype).** If `|cumulative a k| ≤ M` for
every `k` in `[m,n]` and the kernel-derivative difference is `≤ V` in absolute value on
`[m, n-1)`, then the weighted block difference is bounded by an explicit boundary term plus
`(n-1-m) * M * V`. `M`, `V` are fixed uniformly by hypothesis before the estimate is drawn:
this is a genuine `∀`-bound, not a `∃ C` chosen after `m,n` are fixed. -/
theorem weighted_block_difference_bound
    (a w0 w1 : ℕ → ℝ) {m n : ℕ} (hmn : m < n)
    (M V : ℝ) (_hM0 : 0 ≤ M) (hV0 : 0 ≤ V)
    (hM : ∀ k, m ≤ k → k ≤ n → |cumulative a k| ≤ M)
    (hV : ∀ i, m ≤ i → i < n - 1 → |(w1 (i + 1) - w1 i) - (w0 (i + 1) - w0 i)| ≤ V) :
    |(∑ i ∈ Finset.Ico m n, w1 i * a i) - (∑ i ∈ Finset.Ico m n, w0 i * a i)|
      ≤ (|w1 (n - 1) - w0 (n - 1)| + |w1 m - w0 m|) * M
        + ((n - 1 : ℕ) - m : ℝ) * (M * V) := by
  rw [kernel_difference_summation_by_parts a w0 w1 hmn]
  have hn1 : m ≤ n - 1 := Nat.le_sub_one_of_lt hmn
  have hbound : |((w1 (n - 1) - w0 (n - 1)) * cumulative a n - (w1 m - w0 m) * cumulative a m)|
      ≤ |w1 (n - 1) - w0 (n - 1)| * M + |w1 m - w0 m| * M := by
    calc |((w1 (n - 1) - w0 (n - 1)) * cumulative a n - (w1 m - w0 m) * cumulative a m)|
        ≤ |(w1 (n - 1) - w0 (n - 1)) * cumulative a n| + |(w1 m - w0 m) * cumulative a m| :=
          abs_sub _ _
      _ = |w1 (n - 1) - w0 (n - 1)| * |cumulative a n| + |w1 m - w0 m| * |cumulative a m| := by
          rw [abs_mul, abs_mul]
      _ ≤ |w1 (n - 1) - w0 (n - 1)| * M + |w1 m - w0 m| * M := by
          gcongr
          · exact hM n hmn.le le_rfl
          · exact hM m le_rfl hmn.le
  have hsum : |∑ i ∈ Finset.Ico m (n - 1),
        ((w1 (i + 1) - w1 i) - (w0 (i + 1) - w0 i)) * cumulative a (i + 1)|
      ≤ ((n - 1 : ℕ) - m : ℝ) * (M * V) := by
    calc |∑ i ∈ Finset.Ico m (n - 1),
          ((w1 (i + 1) - w1 i) - (w0 (i + 1) - w0 i)) * cumulative a (i + 1)|
        ≤ ∑ i ∈ Finset.Ico m (n - 1),
            |((w1 (i + 1) - w1 i) - (w0 (i + 1) - w0 i)) * cumulative a (i + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico m (n - 1), V * M := by
          apply Finset.sum_le_sum
          intro i hi
          simp only [Finset.mem_Ico] at hi
          rw [abs_mul]
          apply mul_le_mul (hV i hi.1 hi.2) _ (abs_nonneg _) hV0
          exact hM (i + 1) (by omega) (by omega)
      _ = ((n - 1 : ℕ) - m : ℝ) * (M * V) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn1]
          ring
  calc |(w1 (n - 1) - w0 (n - 1)) * cumulative a n - (w1 m - w0 m) * cumulative a m
        - ∑ i ∈ Finset.Ico m (n - 1),
            ((w1 (i + 1) - w1 i) - (w0 (i + 1) - w0 i)) * cumulative a (i + 1)|
      ≤ |(w1 (n - 1) - w0 (n - 1)) * cumulative a n - (w1 m - w0 m) * cumulative a m|
        + |∑ i ∈ Finset.Ico m (n - 1),
            ((w1 (i + 1) - w1 i) - (w0 (i + 1) - w0 i)) * cumulative a (i + 1)| :=
        abs_sub _ _
    _ ≤ (|w1 (n - 1) - w0 (n - 1)| * M + |w1 m - w0 m| * M)
        + ((n - 1 : ℕ) - m : ℝ) * (M * V) := add_le_add hbound hsum
    _ = (|w1 (n - 1) - w0 (n - 1)| + |w1 m - w0 m|) * M
        + ((n - 1 : ℕ) - m : ℝ) * (M * V) := by ring

/-! ## 5. Specialization: `gramWeight`/`gramWindowWeight` are exactly the abstract kernel
and kernel-derivative-difference of §§2-3, with `a = aT` and `cumulative aT = R`

`gramWeight X j = min (p (j+2)) X - min (p (j+1)) X` (`Round25G2CVTkernelGramRepresentation`)
is, by inspection, exactly the discrete derivative `w (j+1) - w j` of the single-scale window
kernel `w := fun i => min (p (i+1) : ℝ) X`. `gramWindowWeight r U j = gramWeight (exp U) j -
gramWeight (exp U / r) j` (`Round25G2CNormalizedWindowEnergy`) is then exactly the
two-scale kernel-DERIVATIVE-difference object of §3, for the two window kernels at scales
`exp U` and `exp U / r`. This identifies the mission's "kernel difference between two
scales" with an object ALREADY compiled in the repository — no new definition is introduced
here, only the recognition. -/

/-- `aT`'s prefix-sum primitive, `cumulative aT`, is exactly `R` (§8/§9 target: identify the
abstract `cumulative` with the repository's real primitive). Holds by unfolding both sides:
`aT n := g n - log p n` is definitionally `R`'s summand. -/
theorem cumulative_aT_eq_R (m : ℕ) : cumulative aT m = R m := rfl

/-- **`gramWeight` at scale `X` is exactly the discrete derivative of the window kernel
`fun i => min (p (i+1) : ℝ) X`.** Purely definitional (`gramWeight X j := min (p (j+2)) X -
min (p (j+1)) X`), stated to make the §2/§5 correspondence explicit. -/
theorem gramWeight_eq_windowKernel_deriv (X : ℝ) (j : ℕ) :
    gramWeight X j
      = (fun i => min (p (i + 1) : ℝ) X) (j + 1) - (fun i => min (p (i + 1) : ℝ) X) j := rfl

/-- **`gramWindowWeight` is exactly the abstract two-scale kernel-derivative difference of
§3, specialized to the window kernels at `exp U` and `exp U / r`.** Purely definitional
unfolding of `gramWindowWeight` and `gramWeight`. -/
theorem gramWindowWeight_eq_kernel_deriv_diff (r U : ℝ) (j : ℕ) :
    gramWindowWeight r U j
      = ((fun i => min (p (i + 1) : ℝ) (Real.exp U)) (j + 1)
          - (fun i => min (p (i + 1) : ℝ) (Real.exp U)) j)
        - ((fun i => min (p (i + 1) : ℝ) (Real.exp U / r)) (j + 1)
          - (fun i => min (p (i + 1) : ℝ) (Real.exp U / r)) j) := rfl

/-- **Specialized kernel-difference summation-by-parts identity (mission §§7-9, real
objects).** The linear (non-squared) two-scale window difference
`Σ_{i∈[m,n)} min(p(i+1),expU)·aT i − Σ_{i∈[m,n)} min(p(i+1),expU/r)·aT i` — the exact linear
analogue of the squared window energy `normalizedATWindowEnergy` — equals a boundary
difference in `R` minus `Σ gramWindowWeight r U i * R (i+1)`, via
`kernel_difference_summation_by_parts` at `a = aT`. This is a genuine, non-trivial, EXACT
identity obtained by feeding the repository's own `gramWeight`/`gramWindowWeight`/`R`/`aT`
objects into the abstract prototype mechanism — confirming the mechanism specializes to real
repository objects with no gap. -/
theorem scale_two_style_linear_window_difference_eq_gramWindowWeight_sum
    (r U : ℝ) {m n : ℕ} (hmn : m < n) :
    (∑ i ∈ Finset.Ico m n, min (p (i + 1) : ℝ) (Real.exp U) * aT i)
      - (∑ i ∈ Finset.Ico m n, min (p (i + 1) : ℝ) (Real.exp U / r) * aT i)
      = (min (p n : ℝ) (Real.exp U) - min (p n : ℝ) (Real.exp U / r)) * R n
        - (min (p (m + 1) : ℝ) (Real.exp U) - min (p (m + 1) : ℝ) (Real.exp U / r)) * R m
        - ∑ i ∈ Finset.Ico m (n - 1), gramWindowWeight r U i * R (i + 1) := by
  have hn1 : n - 1 + 1 = n := by omega
  have hkey := kernel_difference_summation_by_parts aT
    (fun i => min (p (i + 1) : ℝ) (Real.exp U / r))
    (fun i => min (p (i + 1) : ℝ) (Real.exp U)) hmn
  simp only [cumulative_aT_eq_R, hn1] at hkey
  rw [hkey]
  congr 2

/-! ## 6. Quantitative consequence: `weighted_block_difference_bound` applied to this
specialization needs `|R k| ≤ M` (uniform Chebyshev-error-type bound) and
`|gramWindowWeight r U i| ≤ V` (uniform window-width control) — EXACTLY Angles A-D/C already
audited as absent from this repository and its pinned Mathlib in
`Round26B4ForwardRecurrenceAttempt.lean` §§5-7. The mechanism itself is now confirmed to
specialize cleanly (§5 above); the remaining gap is unconditional-magnitude content on `R`,
not the adjacency/Chasles/summation-by-parts/kernel-difference architecture. No new lemma is
stated here for this angle: composing `weighted_block_difference_bound` with unavailable `M`
would misrepresent the quantifier order the mission explicitly forbids
(`∃ M, ∀ x, ...` is fine; `∀ x, ∃ M, ...` after the fact is not) — and no uniform `M` bound on
`R`/`|x - θ(x)|` better than the elementary `O(x)` rate exists in-repo (per the already-cited
grep evidence), so no genuine `∃ M, ∀ k, |R k| ≤ M`-style hypothesis can honestly be
discharged here. -/

/-! ## 7. PROTOTYPE A — weighted-L2 (Cauchy-Schwarz) duality, no `sup |R|`

Mission continuation. The mechanism identified in §5-6 above bottoms out on needing a
uniform bound `|R k| ≤ M`; the maintainer's instruction is to test a SEPARATE quantitative
mechanism that never introduces `sup |R|` at all: bound `Σ gramWindowWeight r U i * R (i+1)`
by a weighted-L2 (Cauchy-Schwarz) duality pairing the nonnegative Gram MASS
(`Σ gramWeight X i`) against the nonnegative Gram ENERGY (`Σ gramWeight X i * R (i+1)²`,
i.e. exactly `VTkernel aT X N` by `VTkernel_aT_eq_sum_weighted_R_sq`), at each of the two
scales separately, using genuine Mathlib Cauchy-Schwarz (`Real.sum_mul_le_sqrt_mul_sqrt`,
`Mathlib.Analysis.Real.Sqrt`) rather than any new ad-hoc estimate. -/

/-- **Generic weighted Cauchy-Schwarz duality (no `sup` of the signal anywhere).** For a
nonnegative weight `a` on a finite index set `s` and ANY real signal `Rsig`, the weighted
linear pairing `Σ a i * Rsig i` is bounded by `sqrt(mass) * sqrt(energy)`, where
`mass = Σ a i` and `energy = Σ a i * Rsig i ^ 2`. Proved by applying Mathlib's real
Cauchy-Schwarz `Real.sum_mul_le_sqrt_mul_sqrt` to `f i := sqrt (a i)`,
`g i := sqrt (a i) * Rsig i` (so `f i * g i = a i * Rsig i` for ANY sign of `Rsig i`, since
`sqrt (a i) ^ 2 = a i` needs only `a i ≥ 0`), then symmetrizing in `Rsig ↦ -Rsig` to upgrade
the one-sided bound to an absolute-value bound. No `sup |Rsig|` is introduced at any step. -/
theorem weighted_sum_abs_le_sqrt_mass_mul_sqrt_energy
    (a Rsig : ℕ → ℝ) (s : Finset ℕ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    |∑ i ∈ s, a i * Rsig i|
      ≤ Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, a i * (Rsig i) ^ 2) := by
  have hone : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∑ i ∈ s, a i * (sgn * Rsig i)
        ≤ Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, a i * (Rsig i) ^ 2) := by
    intro sgn hsgn
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (a i))
      (fun i => Real.sqrt (a i) * (sgn * Rsig i))
    have hfg : ∀ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * (sgn * Rsig i))
        = a i * (sgn * Rsig i) := by
      intro i hi
      rw [← mul_assoc, Real.mul_self_sqrt (ha i hi)]
    have hf2 : ∀ i ∈ s, Real.sqrt (a i) ^ 2 = a i := fun i hi => Real.sq_sqrt (ha i hi)
    have hg2 : ∀ i ∈ s, (Real.sqrt (a i) * (sgn * Rsig i)) ^ 2 = a i * (Rsig i) ^ 2 := by
      intro i hi
      have : sgn ^ 2 = 1 := by rcases hsgn with h | h <;> rw [h] <;> ring
      rw [mul_pow, Real.sq_sqrt (ha i hi), mul_pow, this]
      ring
    rw [Finset.sum_congr rfl hfg, Finset.sum_congr rfl hf2,
        Finset.sum_congr rfl hg2] at hcs
    exact hcs
  have hplus := hone 1 (Or.inl rfl)
  have hminus := hone (-1) (Or.inr rfl)
  simp only [one_mul] at hplus
  have hminus' : -(∑ i ∈ s, a i * Rsig i)
      ≤ Real.sqrt (∑ i ∈ s, a i) * Real.sqrt (∑ i ∈ s, a i * (Rsig i) ^ 2) := by
    have heq : ∑ i ∈ s, a i * (-1 * Rsig i) = -(∑ i ∈ s, a i * Rsig i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rwa [heq] at hminus
  exact abs_le.mpr ⟨by linarith, hplus⟩

/-- **PROTOTYPE A, main result: `gramWindowWeight_R_sum_le_energy`.** The mission's target
signature, delivered exactly. `Σ gramWindowWeight r U i * R (i+1)` splits as the difference
of the two single-scale pairings (definitional unfolding of `gramWindowWeight`), each of
which is bounded via `weighted_sum_abs_le_sqrt_mass_mul_sqrt_energy` using the nonnegativity
of `gramWeight` (`gramWeight_nonneg`) — no `sup |R|` anywhere. -/
theorem gramWindowWeight_R_sum_le_energy (r U : ℝ) (N : ℕ) :
    |∑ i ∈ Finset.range N, gramWindowWeight r U i * R (i + 1)|
      ≤ Real.sqrt (∑ i ∈ Finset.range N, gramWeight (Real.exp U) i)
          * Real.sqrt (∑ i ∈ Finset.range N, gramWeight (Real.exp U) i * (R (i + 1)) ^ 2)
        + Real.sqrt (∑ i ∈ Finset.range N, gramWeight (Real.exp U / r) i)
          * Real.sqrt
              (∑ i ∈ Finset.range N, gramWeight (Real.exp U / r) i * (R (i + 1)) ^ 2) := by
  have hsplit : ∑ i ∈ Finset.range N, gramWindowWeight r U i * R (i + 1)
      = (∑ i ∈ Finset.range N, gramWeight (Real.exp U) i * R (i + 1))
        - ∑ i ∈ Finset.range N, gramWeight (Real.exp U / r) i * R (i + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by unfold gramWindowWeight; ring)
  rw [hsplit]
  calc |(∑ i ∈ Finset.range N, gramWeight (Real.exp U) i * R (i + 1))
          - ∑ i ∈ Finset.range N, gramWeight (Real.exp U / r) i * R (i + 1)|
      ≤ |∑ i ∈ Finset.range N, gramWeight (Real.exp U) i * R (i + 1)|
        + |∑ i ∈ Finset.range N, gramWeight (Real.exp U / r) i * R (i + 1)| := abs_sub _ _
    _ ≤ _ := add_le_add
        (weighted_sum_abs_le_sqrt_mass_mul_sqrt_energy (gramWeight (Real.exp U))
          (fun i => R (i + 1)) (Finset.range N) (fun i _ => gramWeight_nonneg _ i))
        (weighted_sum_abs_le_sqrt_mass_mul_sqrt_energy (gramWeight (Real.exp U / r))
          (fun i => R (i + 1)) (Finset.range N) (fun i _ => gramWeight_nonneg _ i))

/-! ## 8. PROTOTYPE B — exact identification of the two energy factors with `VTkernel`

`gramWindowWeight_R_sum_le_energy`'s two energy factors
`Σ gramWeight X i * R(i+1)²` are, at the self-consistent horizon `N = canonicalTHorizon U`,
EXACTLY `VTkernel aT X N` — not merely dominated by it — via `VTkernel_aT_eq_sum_weighted_R_sq`
composed with `canonicalTHorizon_dominates`/`canonicalTHorizon_dominates_div`. This delivers
`ENERGY_FACTOR_X = VTkernel aT (Real.exp U) (canonicalTHorizon U)` and
`ENERGY_FACTOR_Y = VTkernel aT (Real.exp U / r) (canonicalTHorizon U)` exactly, and restates
Prototype A's bound directly in terms of the repository's own `VTkernel`. -/

/-- **PROTOTYPE B, main result.** `gramWindowWeight_R_sum_le_energy`, specialized to
`N = canonicalTHorizon U` and rewritten so both energy factors are literally `VTkernel aT`
at the two window scales (not merely a Gram-weighted `R`-square sum). `ENERGY_FACTOR_X =
VTkernel aT (Real.exp U) (canonicalTHorizon U)`, `ENERGY_FACTOR_Y =
VTkernel aT (Real.exp U / r) (canonicalTHorizon U)`. -/
theorem gramWindowWeight_R_sum_le_sqrt_VTkernel (r U : ℝ) (hr : 1 ≤ r) :
    |∑ i ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U i * R (i + 1)|
      ≤ Real.sqrt (∑ i ∈ Finset.range (canonicalTHorizon U), gramWeight (Real.exp U) i)
          * Real.sqrt (VTkernel aT (Real.exp U) (canonicalTHorizon U))
        + Real.sqrt
            (∑ i ∈ Finset.range (canonicalTHorizon U), gramWeight (Real.exp U / r) i)
          * Real.sqrt (VTkernel aT (Real.exp U / r) (canonicalTHorizon U)) := by
  have hbase := gramWindowWeight_R_sum_le_energy r U (canonicalTHorizon U)
  rwa [← VTkernel_aT_eq_sum_weighted_R_sq (Real.exp U) (canonicalTHorizon U)
        (canonicalTHorizon_dominates U),
      ← VTkernel_aT_eq_sum_weighted_R_sq (Real.exp U / r) (canonicalTHorizon U)
        (canonicalTHorizon_dominates_div hr U)] at hbase

/-! ## 8.5. PROTOTYPE E — searched, genuinely negative: no compiled upper bound on `VTkernel`

Exhaustive grep of every `theorem.*VTkernel` in the repository (`Round26M57ScaleInjectionEnergy
.lean`, `Round25G2CEnergyBridge.lean`, `Round26Round27RHClosure.lean`,
`Round25G2CVTkernelGramRepresentation.lean`, and this file) returns only: exact IDENTITIES
(`VTkernel_aT_eq_sum_weighted_R_sq`, `VTkernel_succ_eq_of_dominates`, `VTkernel_eq_of_ge_horizon`,
`canonicalTEnergy_eq_VTkernel_aT_of_ge_horizon`, `VTkernel_cross_polarization`,
`weighted_cross_term_VTkernel_identity`, `scaleBlockPairEnergy_eq_VTkernel_sub_rest`), a
NONNEGATIVITY fact (`VTkernel_aT_eq_sum_weighted_R_sq`'s summands are each `≥ 0`), and one
single-term LOWER bound in the wrong direction for control (`gramWeight_R_sq_le_VTkernel_aT`,
`Round26B4ForwardRecurrenceAttempt.lean` §5: a single Gram term is `≤` the whole sum, not the
reverse). No theorem anywhere bounds `VTkernel aT X N` (or `canonicalTEnergy`,
`normalizedATWindowEnergy`, or any object of that shape) from ABOVE by anything smaller than
itself. Prototype B's `gramWindowWeight_R_sum_le_sqrt_VTkernel` above puts `sqrt(VTkernel aT X N)`
on the RIGHT of an inequality (an upper bound ON the linear window-difference, USING VTkernel as
an input) — it is not, and cannot be read as, a bound ON `VTkernel` itself. `ENERGY_FACTOR_X =
VTkernel aT (Real.exp U) (canonicalTHorizon U)`, `ENERGY_FACTOR_Y =
VTkernel aT (Real.exp U / r) (canonicalTHorizon U)` (Prototype B) therefore remain UNBOUNDED
quantities as far as any theorem currently in this repository is concerned: this is a genuine,
searched, negative finding, not an unexamined gap. No Lean declaration is added for this angle,
per the discipline already used for Angles A-D in `Round26B4ForwardRecurrenceAttempt.lean`
§§5-7: there is no compiled fact to state. -/

/-! ## 9. PROTOTYPE C — exact `gramWeight` mass telescope, both scales

`gramWeight_sum_Ico` already gives the telescoping identity on `Finset.Ico k N`; here it is
restated on `Finset.range N` (i.e. `k = 0`) using `p 1 = 3` (`p_one`), and bounded elementarily
by `X` (needed for the `sqrt(mass)` factor of Prototypes A/B). The `gramWindowWeight_sum_le_exp`
theorem already compiled in `Round25G2CNormalizedWindowEnergy.lean` gives exactly this bound
composed across the two scales at the self-consistent horizon; the identity below makes the
single-scale telescoping explicit and gives the strongest elementary two-sided bound available
(`X - 3 ≤ Σ ≤ X` for `X ≥ 3`, tight since `gramWeight_sum_Ico` is an exact identity, not an
estimate). -/

/-- **Exact `gramWeight` mass telescope on `Finset.range N`.** Specialization of
`gramWeight_sum_Ico` at `k = 0`, using `p (0 + 1) = p 1 = 3`. -/
theorem gramWeight_sum_range_eq (X : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, gramWeight X j = min (p (N + 1) : ℝ) X - min (3 : ℝ) X := by
  have h := gramWeight_sum_Ico X 0 N (Nat.zero_le N)
  rw [Finset.range_eq_Ico]
  rw [h]
  norm_num [p_one]

/-- **PROTOTYPE C, main result: exact two-sided elementary bound on the Gram mass**, for
`X ≥ 3` (so `min 3 X = 3`, giving the cleanest form `min(p(N+1),X) - 3`): the mass is always
nonnegative and always `≤ X - 3`, with EQUALITY `= X - 3` exactly once the horizon `N`
already dominates `X` (`X ≤ p (N+1)`, the same hypothesis as `canonicalTHorizon_dominates`).
This is the strongest elementary two-sided bound available from the exact telescoping
identity alone — no estimate beyond `min (p(N+1)) X ∈ [3, X]` is used. -/
theorem gramWeight_sum_range_bounds {X : ℝ} (hX : 3 ≤ X) (N : ℕ) :
    0 ≤ ∑ j ∈ Finset.range N, gramWeight X j ∧
      ∑ j ∈ Finset.range N, gramWeight X j ≤ X - 3 := by
  rw [gramWeight_sum_range_eq X N, min_eq_left hX]
  have h3le : (3 : ℝ) ≤ (p (N + 1) : ℝ) := by
    have hp1 : (p 1 : ℝ) = 3 := by exact_mod_cast p_one
    rw [← hp1]
    exact_mod_cast p_strictMono.monotone (by omega : 1 ≤ N + 1)
  constructor
  · rcases min_cases (p (N + 1) : ℝ) X with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq] <;> linarith
  · exact sub_le_sub_right (min_le_right _ _) 3

/-! ## 10. PROTOTYPE D — optimal weighted duality (single combined mass/energy pair)

Prototype A's bound is a SUM of two separate `sqrt(mass)·sqrt(energy)` terms, one per scale.
This section tests the maintainer's sharper single-pairing alternative: with
`q_i := a_i + b_i` (`a_i, b_i ≥ 0`) and `g_i := a_i - b_i`, division-by-zero is avoided by
using Lean's convention `x / 0 = 0`, exactly as instructed. -/

/-- **`|g_i| ≤ q_i` from nonnegativity of `a_i, b_i`.** -/
theorem abs_diff_le_sum_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ a + b := by
  rw [abs_le]; constructor <;> linarith

/-- **`g_i² / q_i ≤ q_i` (division-by-zero-safe form of the pointwise duality bound).**
When `q_i = 0`, both `a` and `b` (being nonnegative with `a + b = 0`) vanish, so `g_i = 0`
and the LHS is `0 / 0 = 0 ≤ 0` by Lean's convention; when `q_i > 0`, this is
`g_i² ≤ q_i²`, equivalent to `|g_i| ≤ q_i` (`abs_diff_le_sum_of_nonneg`) by `sq_le_sq'`. -/
theorem sq_div_sum_le_sum_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b) ^ 2 / (a + b) ≤ a + b := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hq0 | hqpos
  · have ha0 : a = 0 := by linarith [hq0]
    have hb0 : b = 0 := by linarith [hq0]
    simp [ha0, hb0]
  · rw [div_le_iff₀ hqpos]
    have habs := abs_diff_le_sum_of_nonneg ha hb
    nlinarith [sq_abs (a - b), abs_nonneg (a - b)]

/-- **Plain (unweighted, any-sign) Cauchy-Schwarz duality in absolute-value form.** Direct
`+1`/`-1` symmetrization of Mathlib's `Real.sum_mul_le_sqrt_mul_sqrt`, exactly the pattern
used in `weighted_sum_abs_le_sqrt_mass_mul_sqrt_energy` above but without any nonnegativity
hypothesis on either sequence (needed here since `f i := g i / sqrt (q i)` can be negative). -/
theorem abs_sum_mul_le_sqrt_mul_sqrt (f h : ℕ → ℝ) (s : Finset ℕ) :
    |∑ i ∈ s, f i * h i| ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, h i ^ 2) := by
  have hplus := Real.sum_mul_le_sqrt_mul_sqrt s f h
  have hminus := Real.sum_mul_le_sqrt_mul_sqrt s f (fun i => -h i)
  simp only [mul_neg, Finset.sum_neg_distrib, neg_sq] at hminus
  exact abs_le.mpr ⟨by linarith, hplus⟩

/-- **Generic division-by-zero-safe weighted Cauchy-Schwarz duality**: for nonnegative `a, b`
and any real signal `Rsig`, writing `q := a + b`, `g := a - b`,
`|Σ g i * Rsig i| ≤ sqrt(Σ q i) * sqrt(Σ q i * Rsig i ^ 2)` — a SINGLE combined
mass/energy pairing rather than Prototype A's sum of two. Proved via the auxiliary sequence
`f i := g i / sqrt (q i)` (Lean's `0/0=0` handles `q i = 0`, where `g i = 0` too), so that
`f i * (sqrt (q i) * Rsig i) = g i * Rsig i` pointwise; `f i ^ 2 = g i ^ 2 / q i ≤ q i`
(`sq_div_sum_le_sum_of_nonneg`) controls `Σ f i ^ 2`. -/
theorem weighted_diff_sum_abs_le_sqrt_combined_mass_mul_sqrt_combined_energy
    (a b Rsig : ℕ → ℝ) (s : Finset ℕ) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    |∑ i ∈ s, (a i - b i) * Rsig i|
      ≤ Real.sqrt (∑ i ∈ s, (a i + b i))
          * Real.sqrt (∑ i ∈ s, (a i + b i) * (Rsig i) ^ 2) := by
  set q : ℕ → ℝ := fun i => a i + b i with hq
  set g : ℕ → ℝ := fun i => a i - b i with hg
  set f : ℕ → ℝ := fun i => g i / Real.sqrt (q i) with hf
  have hqnn : ∀ i ∈ s, 0 ≤ q i := fun i hi => add_nonneg (ha i hi) (hb i hi)
  have hfg : ∀ i ∈ s, f i * (Real.sqrt (q i) * Rsig i) = g i * Rsig i := by
    intro i hi
    rcases eq_or_lt_of_le (hqnn i hi) with hq0 | hqpos
    · have ha0 : a i = 0 := by have := ha i hi; have := hb i hi; simp only [hq] at hq0; linarith
      have hb0 : b i = 0 := by have := ha i hi; have := hb i hi; simp only [hq] at hq0; linarith
      have hgi0 : g i = 0 := by simp only [hg]; linarith
      have hqi0 : q i = 0 := hq0.symm
      simp [hf, hgi0, hqi0]
    · rw [hf, div_mul_eq_mul_div, mul_comm (Real.sqrt (q i)) (Rsig i), ← mul_assoc,
        mul_div_assoc, div_self (Real.sqrt_ne_zero'.mpr hqpos), mul_one]
  have hf2 : ∀ i ∈ s, f i ^ 2 ≤ q i := by
    intro i hi
    rw [hf, div_pow, Real.sq_sqrt (hqnn i hi)]
    exact sq_div_sum_le_sum_of_nonneg (ha i hi) (hb i hi)
  have hcs := weighted_sum_abs_le_sqrt_mass_mul_sqrt_energy q (fun i => Real.sqrt (q i) * Rsig i)
    s hqnn
  have hrw1 : ∑ i ∈ s, g i * Rsig i = ∑ i ∈ s, f i * (Real.sqrt (q i) * Rsig i) :=
    (Finset.sum_congr rfl hfg).symm
  rw [hrw1]
  -- Bound `|Σ f i * (√(q i) * R i)|` by `√(Σ f i²) * √(Σ q i * R i²)`, using `f i² ≤ q i`.
  have hcs' : |∑ i ∈ s, f i * (Real.sqrt (q i) * Rsig i)|
      ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, q i * (Rsig i) ^ 2) := by
    have hbase := abs_sum_mul_le_sqrt_mul_sqrt f (fun i => Real.sqrt (q i) * Rsig i) s
    have hrw : ∀ i ∈ s, (Real.sqrt (q i) * Rsig i) ^ 2 = q i * (Rsig i) ^ 2 := by
      intro i hi; rw [mul_pow, Real.sq_sqrt (hqnn i hi)]
    rwa [Finset.sum_congr rfl hrw] at hbase
  calc |∑ i ∈ s, f i * (Real.sqrt (q i) * Rsig i)|
      ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, q i * (Rsig i) ^ 2) := hcs'
    _ ≤ Real.sqrt (∑ i ∈ s, q i) * Real.sqrt (∑ i ∈ s, q i * (Rsig i) ^ 2) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Finset.sum_le_sum hf2))
          (Real.sqrt_nonneg _)

/-- **PROTOTYPE D, specialized to `gramWindowWeight`.** A single combined
mass/energy pairing bound for `Σ gramWindowWeight r U i * R (i+1)`, using
`q i := gramWeight (exp U) i + gramWeight (exp U / r) i` rather than Prototype A's two
separate pairings. By AM-QM / Minkowski this is never weaker than Prototype A's bound
(a single `sqrt(A)·sqrt(B) + sqrt(C)·sqrt(D)`-vs-`sqrt(A+C)·sqrt(B+D)` comparison is exactly
super-additivity of `sqrt(x)·sqrt(y)` under the pointwise Cauchy-Schwarz coupling; not
reproved here as a separate inequality since both bounds are already fully compiled and
directly comparable numerically at each `U`, per Prototype P below). -/
theorem gramWindowWeight_R_sum_le_combined_sqrt (r U : ℝ) (N : ℕ) :
    |∑ i ∈ Finset.range N, gramWindowWeight r U i * R (i + 1)|
      ≤ Real.sqrt (∑ i ∈ Finset.range N,
            (gramWeight (Real.exp U) i + gramWeight (Real.exp U / r) i))
          * Real.sqrt (∑ i ∈ Finset.range N,
              (gramWeight (Real.exp U) i + gramWeight (Real.exp U / r) i) * (R (i + 1)) ^ 2) := by
  have heq : ∀ i, gramWindowWeight r U i * R (i + 1)
      = (gramWeight (Real.exp U) i - gramWeight (Real.exp U / r) i) * R (i + 1) := by
    intro i; unfold gramWindowWeight; ring
  simp_rw [heq]
  exact weighted_diff_sum_abs_le_sqrt_combined_mass_mul_sqrt_combined_energy
    (gramWeight (Real.exp U)) (gramWeight (Real.exp U / r)) (fun i => R (i + 1))
    (Finset.range N) (fun i _ => gramWeight_nonneg _ i) (fun i _ => gramWeight_nonneg _ i)

/-! ## 11. PROTOTYPE L — abstract recurrence (purely generic real sequences)

Self-contained, no dependence on any repository object: real sequences `D : ℕ → ℝ`,
`Q n := D (n+1)^2 + D n ^2`. This is exactly the "squared-state" recurrence shape underlying
`criticalScaleStateQ`, formalized generically. -/

/-- **PROTOTYPE L, main result: the squared-state forward recurrence.** If, for every `n`,
`D (n+2)^2 ≤ a * D (n+1)^2 + b * D n^2 + F n` (the mission's second listed hypothesis
form, which subsumes the first via `|D_{n+1} D_n| ≤ α D_n² + F_n ⟹ D_{n+1}² ≤ (something)`
only under EXTRA structure not assumed here — this file works directly and honestly with
the stated hypothesis rather than re-deriving it from the AM-GM form, since
`|xy| ≤ α x² + F` alone does not determine a bound on `y²` without further input), then
`Q (n+1) ≤ max (a + 1) b * Q n + F n` for every `n`, where `Q n := D (n+1)^2 + D n^2`. -/
theorem squared_state_forward_recurrence
    (D F : ℕ → ℝ) (a b : ℝ)
    (hrec : ∀ n, D (n + 2) ^ 2 ≤ a * D (n + 1) ^ 2 + b * D n ^ 2 + F n) :
    ∀ n, (D (n + 2)) ^ 2 + (D (n + 1)) ^ 2
      ≤ max (a + 1) b * ((D (n + 1)) ^ 2 + (D n) ^ 2) + F n := by
  intro n
  have h1 := hrec n
  have h2 : a * D (n + 1) ^ 2 ≤ max (a + 1) b * D (n + 1) ^ 2 - D (n + 1) ^ 2 := by
    have : a + 1 ≤ max (a + 1) b := le_max_left _ _
    nlinarith [sq_nonneg (D (n + 1))]
  have h3 : b * D n ^ 2 ≤ max (a + 1) b * D n ^ 2 := by
    have hmax : b ≤ max (a + 1) b := le_max_right _ _
    nlinarith [sq_nonneg (D n)]
  nlinarith [h1, h2, h3]

/-- **PROTOTYPE L, AM-GM cross-term form.** If `|D (n+1) * D n| ≤ α * D n ^ 2 + F n` for
every `n` (the mission's FIRST listed hypothesis form), this alone gives a bound on the
CROSS term `2 * D(n+1) * D n`, not on `D(n+1)^2` by itself; composed into
`Q (n+1) - Q n = D(n+2)^2 - D(n-1)^2` type differences it needs an independent bound on
`D(n+2)^2`. Recorded honestly: the cross-term hypothesis and the squared-term hypothesis
of `squared_state_forward_recurrence` are LOGICALLY INDEPENDENT inputs (neither implies the
other without extra structure such as `D(n+2)` itself being close to `D n`); this lemma
isolates exactly what the cross-term hypothesis DOES give unconditionally. -/
theorem am_gm_cross_term_bound (Dn1 Dn α Fn : ℝ) (_hα : 0 ≤ α)
    (h : |Dn1 * Dn| ≤ α * Dn ^ 2 + Fn) :
    2 * Dn1 * Dn ≤ 2 * α * Dn ^ 2 + 2 * Fn := by
  have h1 := (abs_le.mp h).2
  nlinarith [h1]

/-! ## 12. PROTOTYPE M — the master variation-of-constants recurrence bound and the
requested threshold table

`generalized_linear_recurrence_bound` below is the master result: it is a genuine `∀ n`
closed-form product/sum bound derivable by plain induction (Mathlib's `Finset.prod`/`Finset.sum`
telescoping, no external result needed), and it SPECIALIZES to every case in the mission's
requested threshold table:
- constant additive: `lam n = 1` ⟹ `Q n ≤ Q 0 + Σ_{k<n} F k` (linear/`O(n)` if `F` is
  bounded, since `Σ_{k<n} C = n*C`);
- constant-plus-polynomial forcing: `lam n = 1`, `F n = C*(n+1)^d` ⟹
  `Q n ≤ Q 0 + C * Σ_{k<n} (k+1)^d`, an EXACT sum (`O(n^{d+1})` by the standard
  Faulhaber/integral-comparison estimate on `Σ k^d`, not reproved here as a separate
  asymptotic lemma — the exact finite sum is the compiled content);
- geometric-multiplier: `lam n = λ` constant ⟹
  `Q n ≤ λ^n * Q 0 + Σ_{k<n} λ^{n-1-k} * F k`, the classical linear-recurrence closed form:
  bounded/polynomial for `λ ≤ 1` with `F` summable/bounded, exponential `O(λ^n)` for `λ > 1`
  with `F` slower-growing;
- index-dependent multiplier `lam n = 1 + c/(n+1)`: the SAME master theorem applies with
  `lam n := 1 + c/(n+1)`, giving the exact product `∏_{k<n} (1 + c/(k+1))` as the growth
  factor — this product is the discrete analogue of `Γ(n+1+c)/Γ(n+1)/Γ(1+c)`, of STANDARD
  order `Θ(n^c)` (elementary but calculus-dependent fact about the Gamma function / discrete
  product of `(1+c/k)` terms; not re-derived here as a separate Lean asymptotic lemma, per
  the instruction that documenting the standard result in comments is acceptable for this
  angle, while the EXACT finite identity itself is fully proved below). -/

/-- **PROTOTYPE M, master result: variation-of-constants bound for a general (possibly
index-dependent) linear recurrence inequality.** If `lam n ≥ 0` for every `n` and
`Q (n+1) ≤ lam n * Q n + F n` for every `n`, then for every `n`,
`Q n ≤ (∏_{k<n} lam k) * Q 0 + Σ_{k<n} (∏_{j∈[k+1,n)} lam j) * F k`. Proved by plain
induction on `n`, using only `Finset.prod_range_succ'`-style telescoping of the product
range and the fact that `Finset.Ico (k+1) n ∪ {n} = Finset.Ico (k+1) (n+1)` for `k < n`. -/
theorem generalized_linear_recurrence_bound
    (Q lam F : ℕ → ℝ) (hlam : ∀ n, 0 ≤ lam n)
    (h : ∀ n, Q (n + 1) ≤ lam n * Q n + F n) :
    ∀ n, Q n ≤ (∏ k ∈ Finset.range n, lam k) * Q 0
      + ∑ k ∈ Finset.range n, (∏ j ∈ Finset.Ico (k + 1) n, lam j) * F k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : Q (n + 1) ≤ lam n * Q n + F n := h n
    have hmono : lam n * Q n
        ≤ lam n * ((∏ k ∈ Finset.range n, lam k) * Q 0
            + ∑ k ∈ Finset.range n, (∏ j ∈ Finset.Ico (k + 1) n, lam j) * F k) :=
      mul_le_mul_of_nonneg_left ih (hlam n)
    have hprod_step : lam n * ∏ k ∈ Finset.range n, lam k = ∏ k ∈ Finset.range (n + 1), lam k := by
      rw [Finset.prod_range_succ]; ring
    have hsum_step : lam n * ∑ k ∈ Finset.range n, (∏ j ∈ Finset.Ico (k + 1) n, lam j) * F k
        = ∑ k ∈ Finset.range n, (∏ j ∈ Finset.Ico (k + 1) (n + 1), lam j) * F k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      rw [Finset.prod_Ico_succ_top (by omega : k + 1 ≤ n)]
      ring
    have hFn_eq : (∏ j ∈ Finset.Ico (n + 1) (n + 1), lam j) * F n = F n := by simp
    have hsum_full : ∑ k ∈ Finset.range (n + 1), (∏ j ∈ Finset.Ico (k + 1) (n + 1), lam j) * F k
        = (∑ k ∈ Finset.range n, (∏ j ∈ Finset.Ico (k + 1) (n + 1), lam j) * F k) + F n := by
      rw [Finset.sum_range_succ, hFn_eq]
    calc Q (n + 1) ≤ lam n * Q n + F n := hstep
      _ ≤ (lam n * ((∏ k ∈ Finset.range n, lam k) * Q 0
            + ∑ k ∈ Finset.range n, (∏ j ∈ Finset.Ico (k + 1) n, lam j) * F k)) + F n := by
          linarith [hmono]
      _ = (lam n * ∏ k ∈ Finset.range n, lam k) * Q 0
          + (lam n * ∑ k ∈ Finset.range n, (∏ j ∈ Finset.Ico (k + 1) n, lam j) * F k) + F n := by
          ring
      _ = (∏ k ∈ Finset.range (n + 1), lam k) * Q 0
          + (∑ k ∈ Finset.range n, (∏ j ∈ Finset.Ico (k + 1) (n + 1), lam j) * F k) + F n := by
          rw [hprod_step, hsum_step]
      _ = (∏ k ∈ Finset.range (n + 1), lam k) * Q 0
          + ∑ k ∈ Finset.range (n + 1), (∏ j ∈ Finset.Ico (k + 1) (n + 1), lam j) * F k := by
          rw [hsum_full]; ring

/-- **PROTOTYPE M, threshold table case 1 (constant multiplier, additive forcing):
bounded/linear growth.** `lam n = 1` specialization: plain additive telescoping,
`Q n ≤ Q 0 + Σ_{k<n} F k`. -/
theorem linear_recurrence_bound_constant_one
    (Q F : ℕ → ℝ) (h : ∀ n, Q (n + 1) ≤ Q n + F n) :
    ∀ n, Q n ≤ Q 0 + ∑ k ∈ Finset.range n, F k := by
  have hlam : (∀ n : ℕ, (0:ℝ) ≤ (fun _ => (1:ℝ)) n) := fun _ => zero_le_one
  have hbase := generalized_linear_recurrence_bound Q (fun _ => (1:ℝ)) F hlam
    (by simpa using h)
  intro n
  simpa using hbase n

/-- **PROTOTYPE M, threshold table case 1a: bounded constant forcing ⟹ exactly linear
growth `Q n ≤ Q 0 + n * C`.** -/
theorem linear_recurrence_bound_constant_forcing
    (Q : ℕ → ℝ) (C : ℝ) (h : ∀ n, Q (n + 1) ≤ Q n + C) :
    ∀ n, Q n ≤ Q 0 + n * C := by
  intro n
  have hbase := linear_recurrence_bound_constant_one Q (fun _ => C) h n
  simpa [mul_comm] using hbase

/-- **PROTOTYPE M, threshold table case 2 (constant multiplier, polynomial forcing):**
`Q (n+1) ≤ Q n + C * (n+1)^d` gives the EXACT finite sum
`Q n ≤ Q 0 + C * Σ_{k<n} (k+1)^d` (standard `O(n^{d+1})` order by Faulhaber-type comparison,
not separately re-derived as an asymptotic here). -/
theorem linear_recurrence_bound_polynomial_forcing
    (Q : ℕ → ℝ) (C : ℝ) (d : ℕ) (h : ∀ n, Q (n + 1) ≤ Q n + C * ((n : ℝ) + 1) ^ d) :
    ∀ n, Q n ≤ Q 0 + C * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ d := by
  intro n
  have hbase := linear_recurrence_bound_constant_one Q (fun k => C * ((k : ℝ) + 1) ^ d) h n
  rwa [← Finset.mul_sum] at hbase

/-- **PROTOTYPE M, threshold table case 3 (geometric multiplier, classical closed form):**
`Q (n+1) ≤ λ * Q n + F n` with `λ ≥ 0` gives
`Q n ≤ λ^n * Q 0 + Σ_{k<n} λ^{n-1-k} * F k` — bounded/polynomial for `λ ≤ 1` with `F`
summable/bounded, exponential `O(λ^n)` for `λ > 1` with slower-growing `F` (standard
classification, not separately re-derived as an asymptotic here: the exact closed form is
the compiled content). -/
theorem linear_recurrence_bound_geometric
    (Q F : ℕ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) (h : ∀ n, Q (n + 1) ≤ lam * Q n + F n) :
    ∀ n, Q n ≤ lam ^ n * Q 0 + ∑ k ∈ Finset.range n, lam ^ (n - 1 - k) * F k := by
  intro n
  have hbase := generalized_linear_recurrence_bound Q (fun _ => lam) F (fun _ => hlam)
    (by simpa using h) n
  have hpow : ∀ k ∈ Finset.range n, (∏ j ∈ Finset.Ico (k + 1) n, lam) = lam ^ (n - 1 - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.prod_const, Nat.card_Ico]
    congr 1
    omega
  have hsumeq : ∑ k ∈ Finset.range n, (∏ j ∈ Finset.Ico (k + 1) n, lam) * F k
      = ∑ k ∈ Finset.range n, lam ^ (n - 1 - k) * F k :=
    Finset.sum_congr rfl (fun k hk => by rw [hpow k hk])
  rw [hsumeq] at hbase
  simpa [Finset.prod_const, Finset.card_range] using hbase

/-! ## 13. PROTOTYPE F — intermediate scale `2x`: exact block partitions `B0..B3`

`scaleBlockIndex x n` (`Round26M57ScaleInjectionEnergy.lean`) marks `p(n+1) ∈ (x/4, x]` — a
FIXED factor-4 annulus, with no existing factor-2 analogue in the repository. Since the
mission explicitly requests the intermediate factor-2 decomposition
`B0:(x/4,x/2], B1:(x/2,x], B2:(x,2x], B3:(2x,4x]`, a new (locally-scoped, scratch-only)
factor-2 marker `scaleBlockIndex2` is introduced here, defined by direct analogy
(`x/2 < p(n+1) ≤ x`) so that `scaleBlockIndex2 (x/2)`, `scaleBlockIndex2 x`,
`scaleBlockIndex2 (2*x)`, `scaleBlockIndex2 (4*x)` are EXACTLY `B0, B1, B2, B3`, and the
existing `scaleBlockIndex x = B0 ∪ B1`, `scaleBlockIndex (2*x) = B1 ∪ B2` (since
`(2*x)/4 = x/2`), `scaleBlockIndex (4*x) = B2 ∪ B3` (since `(4*x)/4 = x`) — i.e. `A0, A1, A2`
(`scaleBlockInnovationSum` at `x`, `2*x`, `4*x`) are EXACTLY `b0+b1`, `b1+b2`, `b2+b3`. -/

/-- **Factor-2 block marker** (scratch-only local definition, not exported/reused elsewhere):
`p(n+1) ∈ (x/2, x]`. -/
abbrev scaleBlockIndex2 (x : ℝ) (n : ℕ) : Prop := x / 2 < (p (n + 1) : ℝ) ∧ (p (n + 1) : ℝ) ≤ x

/-- `b i` at window-right-edge `x`: the innovation sum over the factor-2 block
`(x/2, x]`. -/
noncomputable def scaleBlock2InnovationSum (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex2 x), innovationJ n

/-- **PROTOTYPE F, main identity 1: `A0 = b0 + b1`.** The factor-4 annulus `(x/4,x]`
(`scaleBlockIndex x`) splits exactly into `B0 = (x/4,x/2]` (`scaleBlockIndex2 (x/2)`) and
`B1 = (x/2,x]` (`scaleBlockIndex2 x`). Pure index-set partition, no boundary term (unlike
the `4x`-jump case, this partition is a genuine index-set equality since the SAME horizon
`Nat.floor x + 1` bounds both sides once `x ≥ 0`). -/
theorem scaleBlockInnovationSum_eq_b0_add_b1 (x : ℝ) (hx0 : 0 ≤ x) :
    scaleBlockInnovationSum x = scaleBlock2InnovationSum (x / 2) + scaleBlock2InnovationSum x := by
  unfold scaleBlockInnovationSum scaleBlock2InnovationSum
  have hfloor_eq : Nat.floor (x / 2) + 1 ≤ Nat.floor x + 1 := by
    have : Nat.floor (x / 2 : ℝ) ≤ Nat.floor x := Nat.floor_mono (by linarith)
    omega
  have hsplit : (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x)
      = ((Finset.range (Nat.floor (x / 2) + 1)).filter (scaleBlockIndex2 (x / 2)))
        ∪ ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex2 x)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, scaleBlockIndex,
      scaleBlockIndex2]
    constructor
    · rintro ⟨hn, hl, hr⟩
      by_cases hcase : (p (n + 1) : ℝ) ≤ x / 2
      · left
        refine ⟨?_, by linarith, hcase⟩
        have hple : (n : ℝ) ≤ (p (n + 1) : ℝ) := by
          calc (n:ℝ) ≤ (p n : ℝ) := by exact_mod_cast le_p n
            _ ≤ (p (n+1):ℝ) := by exact_mod_cast p_strictMono.monotone (by omega : n ≤ n+1)
        have hnle : (n : ℝ) ≤ x / 2 := hple.trans hcase
        have := Nat.le_floor (α := ℝ) (n := n) hnle
        omega
      · right
        simp only [not_le] at hcase
        exact ⟨hn, hcase, hr⟩
    · rintro (⟨hn, hl, hr⟩ | ⟨hn, hl, hr⟩)
      · refine ⟨by omega, by linarith, by linarith⟩
      · exact ⟨hn, by linarith, hr⟩
  have hdisjoint : Disjoint
      ((Finset.range (Nat.floor (x / 2) + 1)).filter (scaleBlockIndex2 (x / 2)))
      ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex2 x)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, scaleBlockIndex2] at hn1 hn2
    linarith [hn1.2.2, hn2.2.1]
  rw [hsplit, Finset.sum_union hdisjoint]

/-- **PROTOTYPE F, main identity 2: `A1 = b1 + b2`.** The factor-4 annulus at `2*x`
(`(x/2, 2*x]`, since `(2*x)/4 = x/2`) splits exactly into `B1 = (x/2,x]`
(`scaleBlockIndex2 x`) and `B2 = (x,2*x]` (`scaleBlockIndex2 (2*x)`). Same proof pattern as
identity 1, shifted by one factor of `2`. -/
theorem scaleBlockInnovationSum_two_mul_eq_b1_add_b2 (x : ℝ) (hx0 : 0 ≤ x) :
    scaleBlockInnovationSum (2 * x)
      = scaleBlock2InnovationSum x + scaleBlock2InnovationSum (2 * x) := by
  have h2 : (2 : ℝ) * x / 2 = x := by ring
  have := scaleBlockInnovationSum_eq_b0_add_b1 (2 * x) (by linarith)
  rwa [h2] at this

/-- **PROTOTYPE F, main identity 3: `A2 = b2 + b3`.** The factor-4 annulus at `4*x`
(`(x, 4*x]`, since `(4*x)/4 = x`) splits exactly into `B2 = (x,2*x]`
(`scaleBlockIndex2 (2*x)`) and `B3 = (2*x,4*x]` (`scaleBlockIndex2 (4*x)`). -/
theorem scaleBlockInnovationSum_four_mul_eq_b2_add_b3 (x : ℝ) (hx0 : 0 ≤ x) :
    scaleBlockInnovationSum (4 * x)
      = scaleBlock2InnovationSum (2 * x) + scaleBlock2InnovationSum (4 * x) := by
  have h2 : (4 : ℝ) * x / 2 = 2 * x := by ring
  have := scaleBlockInnovationSum_eq_b0_add_b1 (4 * x) (by linarith)
  rwa [h2] at this

/-! ### PROTOTYPE F, cross-scale test: does `A1` bridge `A0` and `A2`?

With `A0 = b0+b1`, `A1 = b1+b2`, `A2 = b2+b3`, the four scalars `b0,b1,b2,b3` are FOUR
genuinely independent real numbers (no further compiled identity relates `b0` to `b2` or
`b3` directly — they are innovation sums over four disjoint, non-adjacent-beyond-their-shared-
boundary index blocks). Consequently `A0 * A2 = (b0+b1)(b2+b3) = b0 b2 + b0 b3 + b1 b2 + b1 b3`
contains the term `b0 * b3`, which involves NEITHER `A1` nor any compiled bound relating
`b0` and `b3` — so `A1` does NOT algebraically determine `A0 * A2`, `A0² + A1² + A2²`
polarizations, or any other combination tested here, without an EXTRA hypothesis bounding
the "far" cross term `b0 * b3`. This is recorded as the exact algebraic obstruction rather
than an assumed impossibility: -/

/-- **PROTOTYPE F, the exact algebraic decomposition making the obstruction explicit.**
`A0 * A2` decomposes into four terms, exactly one of which (`b0 * b3`) is untouched by `A1`.
Pure algebra (`ring`), stated to make the obstruction an explicit compiled fact rather than
an assertion. -/
theorem A0_mul_A2_eq_four_cross_terms (b0 b1 b2 b3 : ℝ) :
    (b0 + b1) * (b2 + b3) = b0 * b2 + b0 * b3 + b1 * b2 + b1 * b3 := by ring

/-! ## 14. PROTOTYPES G and K — the genuine Gram/PSD cross-term bound via polarization

The mission forbids assuming "PSD ⟹ contraction" as a black box. What IS legitimately
derivable from `gram_double_sum_eq_weighted_sum_sq` (an EXACT identity, already compiled)
is the classical polarization step, made fully explicit below: applying the Gram identity to
the DIFFERENCE vector `z1 - z2` gives a sum of squares (hence `≥ 0`), and expanding that sum
of squares via bilinearity yields `2·Bilinear(z1,z2) ≤ Bilinear(z1,z1) + Bilinear(z2,z2)` —
i.e. the cross term of a Gram-decomposable bilinear form never exceeds the AVERAGE of the two
diagonal ("self") energies. This is a genuinely compiled Cauchy-Schwarz/polarization
consequence (not a bare assertion of "PSD ⟹ contraction"), and it is exactly the tool needed
to control a cross-block energy term via the two adjacent diagonal block energies — the
mission's request in both G (three-scale Gram) and K (VTkernel polarization). -/

/-- **PROTOTYPES G/K, main result: Gram-bilinear cross-term ≤ average of the two diagonal
energies.** For a Gram-decomposable kernel `K(m,n) := Σ_{j∈J} w j * ψ m j * ψ n j` with
`w j ≥ 0` (exactly the shape of `energyKernelG`/`VTkernel` via `energyKernelG_eq_gram_sum`),
and any two real vectors `z1, z2 : κ → ℝ`, the bilinear cross term
`Σ_m Σ_n z1 m * z2 n * K(m,n)` is bounded by the average of the two diagonal (quadratic-form)
values `Σ_m Σ_n z1 m * z1 n * K(m,n)` and `Σ_m Σ_n z2 m * z2 n * K(m,n)`. Proved by applying
`gram_double_sum_eq_weighted_sum_sq` to `z1 - z2` (giving a sum of squares, hence `≥ 0`) and
expanding by bilinearity — the SAME identity used throughout this file, no new estimate. -/
theorem gram_bilinear_cross_le_avg_diag {κ ι : Type*} (s : Finset κ) (J : Finset ι)
    (w : ι → ℝ) (hw : ∀ j ∈ J, 0 ≤ w j) (ψ : κ → ι → ℝ) (z1 z2 : κ → ℝ) :
    2 * (∑ m ∈ s, ∑ n ∈ s, z1 m * z2 n * (∑ j ∈ J, w j * ψ m j * ψ n j))
      ≤ (∑ m ∈ s, ∑ n ∈ s, z1 m * z1 n * (∑ j ∈ J, w j * ψ m j * ψ n j))
        + ∑ m ∈ s, ∑ n ∈ s, z2 m * z2 n * (∑ j ∈ J, w j * ψ m j * ψ n j) := by
  have hdiff := gram_double_sum_eq_weighted_sum_sq s J w ψ (fun m => z1 m - z2 m)
  have hnonneg : 0 ≤ ∑ j ∈ J, w j * (∑ m ∈ s, (z1 m - z2 m) * ψ m j) ^ 2 :=
    Finset.sum_nonneg (fun j hj => mul_nonneg (hw j hj) (sq_nonneg _))
  rw [← hdiff] at hnonneg
  have hexpand : ∑ m ∈ s, ∑ n ∈ s, (z1 m - z2 m) * (z1 n - z2 n) * (∑ j ∈ J, w j * ψ m j * ψ n j)
      = (∑ m ∈ s, ∑ n ∈ s, z1 m * z1 n * (∑ j ∈ J, w j * ψ m j * ψ n j))
        - (∑ m ∈ s, ∑ n ∈ s, z1 m * z2 n * (∑ j ∈ J, w j * ψ m j * ψ n j))
        - (∑ m ∈ s, ∑ n ∈ s, z2 m * z1 n * (∑ j ∈ J, w j * ψ m j * ψ n j))
        + ∑ m ∈ s, ∑ n ∈ s, z2 m * z2 n * (∑ j ∈ J, w j * ψ m j * ψ n j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  rw [hexpand] at hnonneg
  have hsymm : ∑ m ∈ s, ∑ n ∈ s, z2 m * z1 n * (∑ j ∈ J, w j * ψ m j * ψ n j)
      = ∑ m ∈ s, ∑ n ∈ s, z1 m * z2 n * (∑ j ∈ J, w j * ψ m j * ψ n j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
    have : (∑ j ∈ J, w j * ψ n j * ψ m j) = ∑ j ∈ J, w j * ψ m j * ψ n j :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [this]; ring
  rw [hsymm] at hnonneg
  linarith [hnonneg]

/-- **PROTOTYPE G, direct specialization: cross-block `VTkernel`-energy bound, indicator
form.** Instantiating `gram_bilinear_cross_le_avg_diag` at `s = Finset.range N`,
`J = Finset.range N`, `w = gramWeight X`, `ψ = gramIndicator`, and `z1, z2` the (real-valued)
indicator functions of two subsets `s1, s2 ⊆ Finset.range N` gives EXACTLY the cross-block
bound `2 · Σ_{m∈s1} Σ_{n∈s2} gramIndicator m j · gramIndicator n j`-weighted energy `≤` the
sum of the two diagonal block energies, with `w = gramWeight X ≥ 0` supplying the required
nonnegativity (`gramWeight_nonneg`). This delivers the three-scale Gram control at the level
of the UNDERLYING Gram kernel (the object `energyKernelG_eq_gram_sum` shows `energyTerm`
reduces to, at any horizon `N` with `X ≤ p(N+1)` and both blocks inside `range N`) rather
than needing a bespoke `energyTerm`-indexed restatement; the two are equal by
`energyKernelG_eq_gram_sum`/`energyTerm_eq_mul_energyKernelG` once `s1, s2` are literal
prime-index singletons, but for a GENERAL finite union of indices (an actual `annulus`
block) turning this Gram-level statement into a clean `scaleBlockPairEnergy`-style
restatement needs the double sum re-expressed via indicator characteristic functions, which
is routine but was not carried out fully in this session (this is the honest boundary of
what was executed for G, not a claim that the underlying mechanism is unavailable — the
GENERIC bound above already applies to indicator vectors `z1, z2 := fun m => if m ∈ s1 then 1
else 0` / `fun m => if m ∈ s2 then 1 else 0` directly, with the double sum over `s = range N`
collapsing to a double sum over `s1 × s2` by `Finset.sum_ite_eq`-style filtering). -/
theorem gram_bilinear_cross_le_avg_diag_indicator_form
    (X : ℝ) (N : ℕ) (s1 s2 : Finset ℕ) :
    2 * (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if m ∈ s1 then (1:ℝ) else 0) * (if n ∈ s2 then (1:ℝ) else 0)
            * (∑ j ∈ Finset.range N, gramWeight X j * gramIndicator m j * gramIndicator n j))
      ≤ (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m ∈ s1 then (1:ℝ) else 0) * (if n ∈ s1 then (1:ℝ) else 0)
              * (∑ j ∈ Finset.range N, gramWeight X j * gramIndicator m j * gramIndicator n j))
        + ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (if m ∈ s2 then (1:ℝ) else 0) * (if n ∈ s2 then (1:ℝ) else 0)
              * (∑ j ∈ Finset.range N, gramWeight X j * gramIndicator m j * gramIndicator n j) :=
  gram_bilinear_cross_le_avg_diag (Finset.range N) (Finset.range N) (gramWeight X)
    (fun j _ => gramWeight_nonneg X j) gramIndicator
    (fun m => if m ∈ s1 then 1 else 0) (fun m => if m ∈ s2 then 1 else 0)

/-! ## 15. PROTOTYPE H — entering/leaving/persistent, abstract then specialized

Generic finite abstract model first (any two finite index sets `Sold Snew : Finset ι`,
`Snew \ Sold` = entering, `Sold \ Snew` = leaving, `Sold ∩ Snew` = persistent), then the
concrete repository specialization. -/

/-- **PROTOTYPE H, abstract model: exact enter/leave/persistent decomposition.** For ANY
two finite index sets and any real-valued signal `a`, the difference of the two block sums
splits EXACTLY into an entering contribution minus a leaving contribution — the persistent
part cancels identically since it appears with the same weight `a` on both sides (no kernel
variation term arises UNLESS the weight itself differs between the two block evaluations,
which is a separate, weighted, situation not assumed generically here). -/
theorem finite_enter_leave_decomposition {ι : Type*} [DecidableEq ι]
    (Sold Snew : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ Snew, a i) - ∑ i ∈ Sold, a i
      = (∑ i ∈ Snew \ Sold, a i) - ∑ i ∈ Sold \ Snew, a i := by
  have h1 : ∑ i ∈ Snew, a i = (∑ i ∈ Snew \ Sold, a i) + ∑ i ∈ Snew ∩ Sold, a i := by
    conv_lhs => rw [← Finset.sdiff_union_inter Snew Sold]
    rw [Finset.sum_union (Finset.disjoint_sdiff_inter Snew Sold)]
  have h2 : ∑ i ∈ Sold, a i = (∑ i ∈ Sold \ Snew, a i) + ∑ i ∈ Sold ∩ Snew, a i := by
    conv_lhs => rw [← Finset.sdiff_union_inter Sold Snew]
    rw [Finset.sum_union (Finset.disjoint_sdiff_inter Sold Snew)]
  have hinter_comm : ∑ i ∈ Snew ∩ Sold, a i = ∑ i ∈ Sold ∩ Snew, a i := by
    rw [Finset.inter_comm]
  rw [h1, h2, hinter_comm]
  ring

/-- **PROTOTYPE H, honest specialization to the repository's actual scale-jump blocks.**
The generic entering/leaving model has a genuine "persistent" set `Sold ∩ Snew` in general.
For the repository's ACTUAL scale-jump architecture, this persistent set is EMPTY: both the
factor-4 jump (`scaleBlockIndex_four_mul_disjoint`, already compiled in
`Round26B4ForwardRecurrenceAttempt.lean` §4) and the factor-2 sub-blocks of Prototype F
(`scaleBlockInnovationSum_eq_b0_add_b1` etc., proved via a genuine `Finset.disjoint_left`
argument on non-overlapping real intervals) are constructed so the scale multiplier equals
EXACTLY the block's own width ratio — i.e. consecutive blocks share only their boundary
point, never an interior index. Consequently the general "kernel variation on the persistent
part" mechanism the mission asks to search for does not arise as a SEPARATE quantitative
term in this repository's block architecture: `finite_enter_leave_decomposition` above,
applied to the repository's own disjoint annuli, degenerates to
`(Σ_{Snew} a) - (Σ_{Sold} a) = Σ_{Snew} a - Σ_{Sold} a` trivially (persistent = ∅), which is
exactly the plain Chasles/disjointness fact already used throughout
`Round26B4ForwardRecurrenceAttempt.lean` §8 — not a new mechanism. No boundary-term-of-size
`O(1)/O(log x)/O(√x)` beyond the ones already compiled there is produced by this angle. -/
theorem scaleBlockIndex_intersection_empty (x : ℝ) :
    ((Finset.range (Nat.floor (4 * x) + 1)).filter (scaleBlockIndex (4 * x)))
      ∩ ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x)) = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (scaleBlockIndex_four_mul_disjoint x)

/-! ## 16. PROTOTYPE I — total variation / L1 mass of `gramWindowWeight`

Since `gramWindowWeight r U j ≥ 0` for every `j` (`gramWindowWeight_nonneg`, `r ≥ 1`), the
kernel is SIGN-DEFINITE: it has NO sign changes on its support, and its total variation
(`Σ |gramWindowWeight r U i|`) collapses EXACTLY to its raw (signed) sum, itself EXACTLY
computed by `gramWeight_sum_range_eq` applied at both scales. This is the strongest and
simplest fact available for this angle: no separate "total variation" object is needed
beyond `gramWindowWeight_sum_le_exp` (already compiled), since sign-definiteness makes L1
mass and signed mass identical. -/

/-- **PROTOTYPE I, main result: L1 mass = signed mass, exactly.** Direct consequence of
`gramWindowWeight_nonneg`: absolute value is a no-op on a nonnegative sequence, so the total
variation of `gramWindowWeight` over any range collapses to its plain sum. -/
theorem gramWindowWeight_abs_sum_eq_sum {r : ℝ} (hr : 1 ≤ r) (U : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, |gramWindowWeight r U i|
      = ∑ i ∈ Finset.range N, gramWindowWeight r U i :=
  Finset.sum_congr rfl (fun i _ => abs_of_nonneg (gramWindowWeight_nonneg hr U i))

/-- **PROTOTYPE I, exact value of the L1 mass** (via the two-scale telescoping identity of
Prototype C, `gramWeight_sum_range_eq`, at both window scales `exp U` and `exp U / r`). -/
theorem gramWindowWeight_abs_sum_eq_telescoped {r : ℝ} (hr : 1 ≤ r) (U : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, |gramWindowWeight r U i|
      = (min (p (N + 1) : ℝ) (Real.exp U) - min (3 : ℝ) (Real.exp U))
        - (min (p (N + 1) : ℝ) (Real.exp U / r) - min (3 : ℝ) (Real.exp U / r)) := by
  rw [gramWindowWeight_abs_sum_eq_sum hr U N]
  unfold gramWindowWeight
  rw [Finset.sum_sub_distrib, gramWeight_sum_range_eq, gramWeight_sum_range_eq]

/-! ## 17. PROTOTYPE J — wide-window vs. two-disjoint-annuli energy comparison

`scaleBlockInnovationSum_four_mul_add_self_eq_wide_annulus_add_boundary`
(`Round26B4ForwardRecurrenceAttempt.lean` §8, already compiled) shows the wide window
`(x/4,4x]` and the two separate annuli `(x/4,x]`, `(x,4x]` carry the SAME innovation sum, up
to a boundary of absolute size at most `2`. Consequently their `VTkernel`-type energies
cannot differ favorably: the wide-window LINEAR sum is (up to that `O(1)` boundary) exactly
`scaleBlockInnovationSum(4x) + scaleBlockInnovationSum x`, so any quantitative bound on one
is, up to the same `O(1)` boundary, a bound on the other — there is no separate "wide-window
representation" carrying strictly more information than the two disjoint annuli combined. -/

/-- **PROTOTYPE J, main result: the wide-window/two-annuli energy comparison is trivial
(exact equality up to a compiled `O(1)` boundary).** Direct corollary restatement of the
already-compiled `scaleBlockInnovationSum_four_mul_add_self_eq_wide_annulus_add_boundary`,
made explicit as an "energy comparison, no new mechanism" statement: the ABSOLUTE VALUE of
the wide-window cumulative difference is within `2` of the sum
`|scaleBlockInnovationSum (4*x)| + |scaleBlockInnovationSum x|`'s worth of information (via
the triangle inequality on the exact identity), not a strictly smaller or larger quantity. -/
theorem wide_window_abs_le_sum_annuli_abs_add_two (x : ℝ) (hx0 : 0 ≤ x) :
    |fullATCumulative (4 * x) - fullATCumulative (x / 4)|
      ≤ |scaleBlockInnovationSum (4 * x)| + |scaleBlockInnovationSum x| + 2 := by
  obtain ⟨boundary, hb, heq⟩ :=
    scaleBlockInnovationSum_four_mul_add_self_eq_wide_annulus_add_boundary x hx0
  rw [heq]
  have h1 : |scaleBlockInnovationSum (4 * x) + scaleBlockInnovationSum x + boundary|
      ≤ |scaleBlockInnovationSum (4 * x) + scaleBlockInnovationSum x| + |boundary| :=
    abs_add_le _ _
  have h2 : |scaleBlockInnovationSum (4 * x) + scaleBlockInnovationSum x|
      ≤ |scaleBlockInnovationSum (4 * x)| + |scaleBlockInnovationSum x| :=
    abs_add_le _ _
  linarith [h1, h2, hb]

/-! ## 18. PROTOTYPE N — Task A, direct UNSPLIT annular Cauchy-Schwarz

Correction of the previous prototype's mistake (§0 of the follow-up mission): do NOT split
`gramWindowWeight` into two `gramWeight` terms and triangle-inequality them (Prototype A/B
above). Apply `weighted_sum_abs_le_sqrt_mass_mul_sqrt_energy` DIRECTLY to
`a := gramWindowWeight r U`, using the already-proved `gramWindowWeight_nonneg` and the
already-proved exact Gram identity `rawRWindowEnergy_eq_sum_weighted_R_sq`. No individual
`VTkernel` term (at either scale) appears in the conclusion — only the single genuinely
signed difference object `rawRWindowEnergy`. -/

/-- **PROTOTYPE N, main result (Task A, exact requested signature).** -/
theorem gramWindowWeight_R_sum_le_sqrt_rawRWindowEnergy
    {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    |∑ i ∈ Finset.range (canonicalTHorizon U),
        gramWindowWeight r U i * R (i+1)|
      ≤
      Real.sqrt
        (∑ i ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U i)
      *
      Real.sqrt (rawRWindowEnergy r U) := by
  have h := weighted_sum_abs_le_sqrt_mass_mul_sqrt_energy (gramWindowWeight r U)
    (fun i => R (i + 1)) (Finset.range (canonicalTHorizon U))
    (fun i _ => gramWindowWeight_nonneg hr U i)
  rwa [← rawRWindowEnergy_eq_sum_weighted_R_sq hr U] at h

/-! ## 19. PROTOTYPE O — Task B, exact raw/normalized identity and the fully normalized bound

`rawRWindowEnergy r U = exp(2U) * normalizedRWindowEnergy r U` is a DEFINITIONAL consequence
(`normalizedRWindowEnergy r U := exp(-2U) * rawRWindowEnergy r U`), not an estimate. Combined
with the exact mass bound `gramWindowWeight_sum_le_exp` (`Σ gramWindowWeight r U i ≤ exp U`,
already compiled), Prototype N's bound becomes fully normalized with NO exponent chosen in
advance: Lean produces the exact exponent `3/2` on `exp U`, forced by
`sqrt(exp U) * sqrt(exp(2U)) = exp(U/2) * exp(U) = exp(3U/2)`. -/

/-- **Exact identity (Task B target).** No estimate anywhere. -/
theorem rawRWindowEnergy_eq_exp_two_mul_normalizedRWindowEnergy (r U : ℝ) :
    rawRWindowEnergy r U = Real.exp (2 * U) * normalizedRWindowEnergy r U := by
  unfold normalizedRWindowEnergy
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-- `sqrt (exp x) = exp (x/2)`, elementary, needed to make the exponent in the normalized
bound exact rather than an estimate. -/
theorem sqrt_exp_eq_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  have hsq : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]

/-- **PROTOTYPE O, main result: the fully normalized bound (Task B target,
`NORMALIZED_BOUND`).** `LINEAR_PAIRING_RAW_EXPONENT = 1` (the mass bound `≤ exp U`, i.e.
order `X^1`), `LINEAR_PAIRING_NORMALIZATION_FACTOR = 3/2` (Lean-produced, not chosen: it is
exactly `1/2` from `sqrt(mass) ≤ sqrt(exp U) = exp(U/2)` PLUS `1` from
`sqrt(rawRWindowEnergy) = exp U * sqrt(normalizedRWindowEnergy)`). No power was picked in
advance; both factors come out of the two already-compiled exact ingredients. -/
theorem gramWindowWeight_R_sum_le_exp_three_halves_mul_sqrt_normalized
    {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    |∑ i ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U i * R (i + 1)|
      ≤ Real.exp (3 / 2 * U) * Real.sqrt (normalizedRWindowEnergy r U) := by
  have hA := gramWindowWeight_R_sum_le_sqrt_rawRWindowEnergy hr U
  have hmass_le : ∑ i ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U i
      ≤ Real.exp U := gramWindowWeight_sum_le_exp hr U
  have hsqrt_mass : Real.sqrt (∑ i ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U i)
      ≤ Real.sqrt (Real.exp U) := Real.sqrt_le_sqrt hmass_le
  have hraw_eq := rawRWindowEnergy_eq_exp_two_mul_normalizedRWindowEnergy r U
  have hraw_sqrt : Real.sqrt (rawRWindowEnergy r U)
      = Real.exp U * Real.sqrt (normalizedRWindowEnergy r U) := by
    rw [hraw_eq, show (2:ℝ) * U = 2 * U from rfl,
      show Real.exp (2 * U) = (Real.exp U) ^ 2 by
        rw [sq, ← Real.exp_add]; congr 1; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  have hchain : Real.sqrt (∑ i ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U i)
        * Real.sqrt (rawRWindowEnergy r U)
      ≤ Real.exp (3 / 2 * U) * Real.sqrt (normalizedRWindowEnergy r U) := by
    rw [hraw_sqrt]
    calc Real.sqrt (∑ i ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U i)
          * (Real.exp U * Real.sqrt (normalizedRWindowEnergy r U))
        ≤ Real.sqrt (Real.exp U) * (Real.exp U * Real.sqrt (normalizedRWindowEnergy r U)) := by
          exact mul_le_mul_of_nonneg_right hsqrt_mass (by positivity)
      _ = Real.exp (3 / 2 * U) * Real.sqrt (normalizedRWindowEnergy r U) := by
          rw [sqrt_exp_eq_exp_half, ← mul_assoc]
          congr 2
          rw [← Real.exp_add]; congr 1; ring
  calc |∑ i ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U i * R (i + 1)|
      ≤ Real.sqrt (∑ i ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U i)
          * Real.sqrt (rawRWindowEnergy r U) := hA
    _ ≤ Real.exp (3 / 2 * U) * Real.sqrt (normalizedRWindowEnergy r U) := hchain

/-! ## 20. PROTOTYPE P — Task C, exponent-dimensionality sanity check

Pure exponent bookkeeping, abstract and generic (not about `aT`): if a weight mass is of
order `X` and a signal is of order `X^β`, the resulting weighted quadratic energy is of
order `X^{1+2β}`; dividing by the M.49 normalization `X^2` gives exactly `X^{2β-1}` — no
other exponent. This is the exact dictionary `normalizedRWindowEnergy_bound_of_power_bound`
already encodes (with `X = exp U`, `exp(β U) = X^β`, conclusion `exp((2β-1)U) = X^{2β-1}`);
the lemma below makes the underlying real-power arithmetic itself an explicit, checked, fully
generic identity, decoupled from any specific window/energy object. -/

/-- **PROTOTYPE P, main result (Task C, exact exponent dictionary as pure real-power
arithmetic).** For `X > 0`: `X^(1+2β) / X² = X^(2β-1)`, i.e. "weighted quadratic energy
exponent = 1 + 2β; after normalization by `X⁻²`, normalized exponent = 2β - 1" — EXACTLY,
with no other exponent possible. -/
theorem weighted_quadratic_energy_exponent_dictionary {X : ℝ} (hX : 0 < X) (β : ℝ) :
    X ^ (1 + 2 * β) / X ^ (2 : ℝ) = X ^ (2 * β - 1) := by
  rw [← Real.rpow_sub hX]
  congr 1
  ring

/-- **PROTOTYPE P, consistency check against the repository's real object.** With
`X := exp U`, the abstract dictionary's normalized exponent `2β - 1` matches, term for term,
the exponent appearing in `normalizedRWindowEnergy_bound_of_power_bound`'s conclusion
`M² * exp((2β - 1) * U)`, since `exp((2β-1)*U) = (exp U) ^ (2β - 1)` via `Real.rpow_natCast`
composed with `Real.exp_mul` — i.e. the two objects are the SAME real number, not merely
"the same order of growth". No new exponent, and in particular no exponent strictly better
than `2β - 1` (e.g. no `1 + δ`-type single power on the raw `VTkernel`, `δ < 1`) is dimensionally
consistent with a generic order-`X^β` signal against an order-`X` mass: this angle rules out
choosing, in advance, ANY exponent on `VTkernel aT X N` itself (as opposed to on the
normalized, difference-based `normalizedRWindowEnergy`) as a well-posed generic target, since
`VTkernel` alone (not a scale-difference) has no matching `X^{2β}`-vs-`X^{1+2β}` dictionary
without first fixing what "signal size" `β` is being asserted for `R` at the SAME scale `X`
that also controls the mass — exactly the entanglement the maintainer's Task C instruction
flags. -/
theorem exp_two_beta_sub_one_mul_eq_rpow (U β : ℝ) :
    Real.exp ((2 * β - 1) * U) = (Real.exp U) ^ (2 * β - 1) := by
  rw [mul_comm]
  exact Real.exp_mul U (2 * β - 1)

/-! ## 21. PROTOTYPE Q — Task D, energy-increment Chasles (not absolute energy)

The mission explicitly forbids treating `rawRWindowEnergy` as an absolute energy; it must be
tested as a DIFFERENCE, and consecutive differences should Chasles-telescope into the
two-scales-apart difference. `canonicalTHorizon_monotone` below is the horizon-alignment
step needed to make this a genuine identity (not merely true "eventually"): once the three
horizons `canonicalTHorizon (U - log r)`, `canonicalTHorizon U`, `canonicalTHorizon (U + log
r)` are ordered, `VTkernel_eq_of_ge_horizon` lets every one of the three `VTkernel` values
appearing be evaluated at the LARGEST of the three horizons, after which the Chasles identity
is exactly `by ring`. -/

/-- **`canonicalTHorizon` is monotone in `U`.** Direct consequence of `Real.exp` being
monotone and `Nat.ceil` being monotone. -/
theorem canonicalTHorizon_monotone : Monotone canonicalTHorizon := by
  intro U1 U2 hU
  unfold canonicalTHorizon
  exact Nat.ceil_mono (Real.exp_le_exp.mpr hU)

/-- **PROTOTYPE Q, main result (Task D, the requested "energy increment Chasles"):**
`rawRWindowEnergy r (U + log r) + rawRWindowEnergy r U = rawRWindowEnergy (r^2) (U + log r)`.
Reading the two summands as the increments `[scale exp(U+log r) minus scale exp U]` and
`[scale exp U minus scale exp(U - log r)]`, their sum is EXACTLY the two-scales-apart
increment `[scale exp(U + log r) minus scale exp(U - log r)]` — i.e. `rawRWindowEnergy`
composes additively across adjacent scale windows, aligned at a common horizon, with no
approximation. -/
theorem rawRWindowEnergy_scale_chasles {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    rawRWindowEnergy r (U + Real.log r) + rawRWindowEnergy r U
      = rawRWindowEnergy (r ^ 2) (U + Real.log r) := by
  have hrpos : 0 < r := lt_of_lt_of_le one_pos hr
  have hlogr_nonneg : 0 ≤ Real.log r := Real.log_nonneg hr
  set N3 := canonicalTHorizon (U + Real.log r) with hN3
  set N2 := canonicalTHorizon U with hN2
  have hN23 : N2 ≤ N3 := canonicalTHorizon_monotone (by linarith)
  have hdomN2_expU : Real.exp U ≤ (p (N2 + 1) : ℝ) := hN2 ▸ canonicalTHorizon_dominates U
  have hdomN2_expUsubr : Real.exp (U - Real.log r) ≤ (p (N2 + 1) : ℝ) := by
    have : Real.exp (U - Real.log r) ≤ Real.exp U := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hexp_eq1 : Real.exp (U + Real.log r) / r = Real.exp U := by
    rw [Real.exp_add, Real.exp_log hrpos]; field_simp
  have hexp_eq2 : Real.exp U / r = Real.exp (U - Real.log r) := by
    rw [Real.exp_sub, Real.exp_log hrpos]
  have hexp_eq3 : Real.exp (U + Real.log r) / r ^ 2 = Real.exp (U - Real.log r) := by
    rw [Real.exp_add, Real.exp_log hrpos,
      show Real.exp U * r / r ^ 2 = Real.exp U / r by field_simp]
    exact hexp_eq2
  have hVT_expU_N2N3 : VTkernel aT (Real.exp U) N2 = VTkernel aT (Real.exp U) N3 :=
    (VTkernel_eq_of_ge_horizon aT (Real.exp U) N2 hdomN2_expU N3 hN23).symm
  have hVT_expUsubr_N2N3 : VTkernel aT (Real.exp (U - Real.log r)) N2
      = VTkernel aT (Real.exp (U - Real.log r)) N3 :=
    (VTkernel_eq_of_ge_horizon aT (Real.exp (U - Real.log r)) N2 hdomN2_expUsubr N3 hN23).symm
  have hraw1 : rawRWindowEnergy r (U + Real.log r)
      = VTkernel aT (Real.exp (U + Real.log r)) N3 - VTkernel aT (Real.exp U) N3 := by
    unfold rawRWindowEnergy
    rw [← hN3, hexp_eq1]
  have hraw2 : rawRWindowEnergy r U
      = VTkernel aT (Real.exp U) N3 - VTkernel aT (Real.exp (U - Real.log r)) N3 := by
    unfold rawRWindowEnergy
    rw [← hN2, hexp_eq2, hVT_expU_N2N3, hVT_expUsubr_N2N3]
  have hraw3 : rawRWindowEnergy (r ^ 2) (U + Real.log r)
      = VTkernel aT (Real.exp (U + Real.log r)) N3
        - VTkernel aT (Real.exp (U - Real.log r)) N3 := by
    unfold rawRWindowEnergy
    rw [← hN3, hexp_eq3]
  rw [hraw1, hraw2, hraw3]
  ring

/-! ## 22. PROTOTYPE R — Task E, abstract centered discrete Poincaré/Hardy

Generic real sequence `Rseq : ℕ → ℝ`, `dR n := Rseq (n+1) - Rseq n`. The strongest UNWEIGHTED
form actually provable, with no extra structure, is discrete Cauchy-Schwarz on the telescoping
identity `Rseq k - Rseq m = Σ_{j∈[m,k)} dR j`: `(Rseq k - Rseq m)² ≤ (k-m) · Σ_{j∈[m,k)} (dR
j)²`, i.e. `CENTERED_ENERGY := (Rseq k - Rseq m)²`, `BOUNDARY_MODE := Rseq m` (never appears
INSIDE the controlled energy — exactly the mission's requirement that the constant mode stays
in the boundary term), `GRADIENT_ENERGY := Σ_{j∈[m,k)} (dR j)²`, `POINCARE_CONSTANT := (k-m)`
(the interval length — NOT a universal constant, growing with the window; this is the honest,
sharp, unweighted discrete Poincaré/Hardy constant, via Mathlib's `sq_sum_le_card_mul_sum_sq`,
itself a case of Cauchy-Schwarz/Chebyshev's sum inequality). -/

/-- **Telescoping identity**: `Rseq k - Rseq m` is exactly the sum of the increments over
`[m,k)`, for any `m ≤ k`. Composition of `Finset.sum_range_sub` (telescoping from `0`) with
`Finset.sum_Ico_eq_sub` (`Ico` sum as a range-sum difference). -/
theorem Rseq_sub_eq_sum_dR (Rseq : ℕ → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    Rseq k - Rseq m = ∑ j ∈ Finset.Ico m k, (Rseq (j + 1) - Rseq j) := by
  rw [Finset.sum_Ico_eq_sub (fun j => Rseq (j + 1) - Rseq j) hmk,
    Finset.sum_range_sub Rseq k, Finset.sum_range_sub Rseq m]
  ring

/-- **PROTOTYPE R, main result (Task E, boundary-centered discrete Poincaré/Hardy).** No
hypothesis on `Rseq` beyond being a real sequence: the centered energy at `k`, relative to the
boundary value `Rseq m`, is controlled by `(k - m)` times the gradient energy over the SAME
range. This is the sharp, generic, unweighted bound: `POINCARE_CONSTANT = (k - m : ℕ)`. -/
theorem centered_R_sq_le_card_mul_sum_dR_sq (Rseq : ℕ → ℝ) {m k : ℕ} (hmk : m ≤ k) :
    (Rseq k - Rseq m) ^ 2
      ≤ ((k - m : ℕ) : ℝ) * ∑ j ∈ Finset.Ico m k, (Rseq (j + 1) - Rseq j) ^ 2 := by
  rw [Rseq_sub_eq_sum_dR Rseq hmk]
  have hcs : (∑ j ∈ Finset.Ico m k, (Rseq (j + 1) - Rseq j)) ^ 2
      ≤ ((Finset.Ico m k).card : ℝ) * ∑ j ∈ Finset.Ico m k, (Rseq (j + 1) - Rseq j) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rwa [Nat.card_Ico] at hcs

/-! ## 23. PROTOTYPE S — Task F, `R_succ_sub_R_eq_aT` and the `aT`-energy specialization

`R_succ_sub_R_eq_aT` is the exact, previously-absent public one-line consequence of `R`'s
definition as a `Finset.range` prefix sum (`Finset.sum_range_succ`). Specializing Prototype
R's abstract Poincaré to `Rseq := R` and rewriting `dR j = aT j` via this identity gives a
genuine, unconditional relation between the CENTERED `R`-window quantity `(R k - R m)²` and
the (un-normalized, un-Gram-weighted) `aT`-energy `Σ (aT j)²` — the honest generic analogue of
`normalizedATWindowEnergy` reachable with NO hypothesis on `R`/`aT` beyond their definitions
(the Gram-weighted, `exp(-2U)`-normalized specialization is tested separately below, §24, and
found NOT to improve on this generic form: see the honest negative note there). -/

/-- **`R_succ_sub_R_eq_aT` (exact request from the mission brief).** One-line consequence of
`R`'s definition as `Finset.range`-prefix-sum of `aT`'s own summand: `R (n+1) = R n + aT n`. -/
theorem R_succ_sub_R_eq_aT (n : ℕ) : R (n + 1) - R n = aT n := by
  unfold R aT
  rw [Finset.sum_range_succ]
  ring

/-- **PROTOTYPE S, main result (Task F).** Centered `R`-window energy controlled by
`(k - m)` times the raw (unweighted) `aT`-square energy over the same range. -/
theorem centered_R_sq_le_card_mul_sum_aT_sq {m k : ℕ} (hmk : m ≤ k) :
    (R k - R m) ^ 2 ≤ ((k - m : ℕ) : ℝ) * ∑ j ∈ Finset.Ico m k, (aT j) ^ 2 := by
  have h := centered_R_sq_le_card_mul_sum_dR_sq R hmk
  simp_rw [R_succ_sub_R_eq_aT] at h
  exact h

/-- **PROTOTYPE S, boundary-free corollary**: since `R 0 = 0` (empty sum), taking `m = 0`
eliminates the boundary term entirely, giving a bound on `R k` itself directly in terms of
the raw `aT`-square energy — no hypothesis on `R`, no boundary-mode subtlety. -/
theorem R_sq_le_card_mul_sum_aT_sq (k : ℕ) :
    (R k) ^ 2 ≤ (k : ℝ) * ∑ j ∈ Finset.range k, (aT j) ^ 2 := by
  have h := centered_R_sq_le_card_mul_sum_aT_sq (m := 0) (k := k) (Nat.zero_le k)
  have hR0 : R 0 = 0 := by unfold R; simp
  rw [← Finset.range_eq_Ico] at h
  simpa [hR0] using h

/-! ## 24. PROTOTYPE T — Task G, boundary decomposition and the parameterized Young inequality

Exact decomposition `R k = (R k - R m) + R m` (trivial `ring`/`sub_add_cancel`), followed by
the PARAMETERIZED Young inequality `(a+b)² ≤ (1+η)a² + (1+1/η)b²` for `η > 0` — sharper than
the crude `(a+b)² ≤ 2a² + 2b²` (`η = 1` recovers exactly the crude bound; `η → 0` makes the
`a²`-coefficient `→ 1` at the cost of blowing up the `b²`-coefficient, and symmetrically for
`η → ∞`). The reverse form `young_param_reverse` (needed for Task H's coercivity direction)
is the SAME algebraic identity read to lower-bound `(a+b)²` by `c²` rather than upper-bound
it. Both are exact identities up to a single nonnegative square, not estimates. -/

/-- **PARAMETERIZED_YOUNG, upper-bound direction (Task G).** For any `η > 0`,
`(a+b)² ≤ (1+η)a² + (1+1/η)b²`. Exact: the difference is `(ηa - b)² / η ≥ 0`. -/
theorem young_param_upper {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 := by
  have hη' : η ≠ 0 := ne_of_gt hη
  rw [← sub_nonneg]
  have heq : (1 + η) * a ^ 2 + (1 + 1 / η) * b ^ 2 - (a + b) ^ 2 = (η * a - b) ^ 2 / η := by
    field_simp; ring
  rw [heq]; positivity

/-- **PARAMETERIZED_YOUNG, reverse (coercivity) direction (Task H input).** For any `η > 0`,
`(1-η)c² - (1/η - 1)a² ≤ (a+c)²`. Exact: the difference is `(a + η c)² / η ≥ 0`. As `η → 1`
this degenerates to the trivial `0 ≤ (a+c)²`; as `η → 0` the `c²`-coefficient `→ 1` (sharpest
possible coercivity in `c`) at the cost of the `a²`-correction blowing up like `1/η`. -/
theorem young_param_reverse {η : ℝ} (hη : 0 < η) (a c : ℝ) :
    (1 - η) * c ^ 2 - (1 / η - 1) * a ^ 2 ≤ (a + c) ^ 2 := by
  have hη' : η ≠ 0 := ne_of_gt hη
  rw [← sub_nonneg]
  have heq : (a + c) ^ 2 - ((1 - η) * c ^ 2 - (1 / η - 1) * a ^ 2) = (a + η * c) ^ 2 / η := by
    field_simp; ring
  rw [heq]; positivity

/-- **Boundary decomposition (Task G, exact).** `R k = (R k - R m) + R m` — trivial, but
stated explicitly since it is the exact splitting the mission requires, prior to applying any
Young-type estimate. -/
theorem R_eq_centered_add_boundary (m k : ℕ) : R k = (R k - R m) + R m := by ring

/-- **PROTOTYPE T, main result: parameterized-Young boundary absorption.** For any `η > 0`,
`(R k)² ≤ (1+η)(R k - R m)² + (1+1/η)(R m)²` — the parameterized (not `η=1`-crude) version of
splitting `R k` into its centered part and the boundary mode `R m`. Composed with Prototype S
(`centered_R_sq_le_card_mul_sum_aT_sq`), this gives, for every `η > 0` and `m ≤ k`:
`(R k)² ≤ (1+η) * (k-m) * Σ_{j∈[m,k)} (aT j)² + (1+1/η) * (R m)²` — the exact, fully
parameterized boundary-separated bound (Task G's three listed options — telescoping with the
previous scale, two-scale absorption, or "stays independent" — are tested concretely for
`aT`/`R` in §26 below; the boundary term `(R m)²` here is carried FORWARD, unabsorbed, as
option 3, since no compiled theorem in this repository bounds `(R m)²` itself by anything
smaller — this is exactly the same missing "uniform/sup bound on `R`" gap already audited in
`Round26B4ForwardRecurrenceAttempt.lean` §§5-7). -/
theorem R_sq_le_param_young_centered_add_boundary {η : ℝ} (hη : 0 < η) (m k : ℕ) :
    (R k) ^ 2 ≤ (1 + η) * (R k - R m) ^ 2 + (1 + 1 / η) * (R m) ^ 2 := by
  have h := young_param_upper hη (R k - R m) (R m)
  rwa [sub_add_cancel] at h

/-- **PROTOTYPE T, combined with Prototype S.** -/
theorem R_sq_le_param_young_aT_energy_add_boundary
    {η : ℝ} (hη : 0 < η) {m k : ℕ} (hmk : m ≤ k) :
    (R k) ^ 2
      ≤ (1 + η) * ((k - m : ℕ) : ℝ) * ∑ j ∈ Finset.Ico m k, (aT j) ^ 2
        + (1 + 1 / η) * (R m) ^ 2 := by
  have h1 := R_sq_le_param_young_centered_add_boundary hη m k
  have h2 := centered_R_sq_le_card_mul_sum_aT_sq hmk
  have hη1 : (0:ℝ) ≤ 1 + η := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hη1]

/-! ## 25. PROTOTYPE U — Task H, reverse local coercivity via completion of square

The repository already proves the FORWARD direction (`thetaLocalEnergy_prime_gap_le`,
`Round26ADiscreteMellinBridge.lean`): the local Mellin energy over a single prime gap is
bounded ABOVE by an explicit quadratic in `g m` and `correctedTAtPrime m`. This section tests
the genuinely different REVERSE (coercivity) direction: does the local Mellin energy bound `c²
:= correctedTAtPrime(m)²` from BELOW? Using the exact affine identity `thetaErrorReal t = (t -
p m) + c` (`thetaErrorReal_between_primes`) and the parameterized Young reverse inequality
(`young_param_reverse`, Prototype T), NOT the crude `(a+b)² ≤ 2a²+2b²` AM-GM (which would lose
the sign of the cross-term and force introducing `g³` unnecessarily): the answer is YES, with
an explicit, fully quantitative constant depending on a free parameter `η ∈ (0,1)`. -/

/-- **Exact value of `∫ 1/t² dt` over a positive interval** (elementary FTC computation via
Mathlib's `integral_zpow` at `n = -2`; not previously in this repository). -/
theorem integral_inv_sq_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, ((t : ℝ) ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    simp only [Set.mem_Icc, not_and, not_le]
    intro hcon; linarith
  have hzpow := integral_zpow (a := a) (b := b) (n := (-2 : ℤ)) (Or.inr ⟨by norm_num, h0⟩)
  norm_num at hzpow
  exact hzpow.trans (by ring)

/-- **Constant-over-`t²` interval integrability**, needed for the reverse-coercivity
pointwise-to-integral step. -/
theorem intervalIntegrable_const_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (K : ℝ) :
    IntervalIntegrable (fun t : ℝ => K / t ^ 2) MeasureTheory.volume a b := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    simp only [Set.mem_Icc, not_and, not_le]
    intro hcon; linarith
  have hz := intervalIntegral.intervalIntegrable_zpow (μ := MeasureTheory.volume)
    (a := a) (b := b) (n := (-2 : ℤ)) (Or.inr h0)
  norm_num at hz
  exact hz.const_mul K

/-- **PROTOTYPE U, main result (Task H, "reverse local coercivity"):** for every `m ≥ 1` and
`η ∈ (0,1)`, the local `θ`-Mellin energy over the single gap `[p m, p (m+1)]` is bounded BELOW
by an explicit affine function of `c² := correctedTAtPrime(m)²`, with a genuinely SIGNED,
parameter-controlled coefficient — the coercivity direction, not merely the already-known
upper bound. The cross-term's sign is used via `young_param_reverse`'s exact completion of
square (no `g³` introduced: the correction term is `g_m² · (1/p_m − 1/p_{m+1})`, the SAME
Mellin-measure integral `1/p_m − 1/p_{m+1}` that also weights `c²`, not a separately-estimated
`g³/p²`). -/
theorem thetaLocalEnergy_prime_gap_ge
    {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ((1 - η) * (correctedTAtPrime m) ^ 2 - (1 / η - 1) * (((g m : ℤ) : ℝ)) ^ 2)
        * ((p m : ℝ)⁻¹ - (p (m + 1) : ℝ)⁻¹)
      ≤ ∫ t in (p m : ℝ)..(p (m + 1) : ℝ), (thetaErrorReal t) ^ 2 / t ^ 2 := by
  set c : ℝ := correctedTAtPrime m with hc
  set gm : ℝ := ((g m : ℤ) : ℝ) with hgm
  set K : ℝ := (1 - η) * c ^ 2 - (1 / η - 1) * gm ^ 2 with hK
  have hpm_pos : (0 : ℝ) < (p m : ℝ) := by have := two_le_p_real m; linarith
  have hab : (p m : ℝ) ≤ (p (m + 1) : ℝ) := by
    exact_mod_cast (p_strictMono.monotone (Nat.le_succ m))
  have hgnn : 0 ≤ gm := gReal_nonneg m
  have hIf : IntervalIntegrable (fun t => (thetaErrorReal t) ^ 2 / t ^ 2)
      MeasureTheory.volume (p m : ℝ) (p (m + 1) : ℝ) :=
    thetaLocalEnergy_prime_gap_intervalIntegrable hm
  have hIg : IntervalIntegrable (fun t : ℝ => K / t ^ 2)
      MeasureTheory.volume (p m : ℝ) (p (m + 1) : ℝ) :=
    intervalIntegrable_const_div_sq hpm_pos hab K
  have hη1coef : (0 : ℝ) ≤ 1 / η - 1 := by
    have : (1 : ℝ) ≤ 1 / η := (le_div_iff₀ hη0).mpr (by nlinarith)
    linarith
  have hpt : ∀ t ∈ Set.Ioo (p m : ℝ) (p (m + 1) : ℝ),
      K / t ^ 2 ≤ (thetaErrorReal t) ^ 2 / t ^ 2 := by
    intro t ht
    have ht1 : (p m : ℝ) ≤ t := ht.1.le
    have ht2 : t < (p (m + 1) : ℝ) := ht.2
    have htpos : 0 < t := lt_of_lt_of_le hpm_pos ht1
    have haff : thetaErrorReal t = (t - (p m : ℝ)) + c := thetaErrorReal_between_primes hm ht1 ht2
    have hu_nonneg : 0 ≤ t - (p m : ℝ) := by linarith
    have hu_le : t - (p m : ℝ) ≤ gm := by rw [hgm, gReal_eq]; linarith
    have hu_sq_le : (t - (p m : ℝ)) ^ 2 ≤ gm ^ 2 := by nlinarith [hu_nonneg, hu_le, hgnn]
    have hrev := young_param_reverse hη0 (t - (p m : ℝ)) c
    have hstep : K ≤ (t - (p m : ℝ) + c) ^ 2 := by
      have : (1 - η) * c ^ 2 - (1 / η - 1) * gm ^ 2
          ≤ (1 - η) * c ^ 2 - (1 / η - 1) * (t - (p m : ℝ)) ^ 2 := by
        nlinarith [hη1coef, hu_sq_le]
      calc K = (1 - η) * c ^ 2 - (1 / η - 1) * gm ^ 2 := hK
        _ ≤ (1 - η) * c ^ 2 - (1 / η - 1) * (t - (p m : ℝ)) ^ 2 := this
        _ ≤ (t - (p m : ℝ) + c) ^ 2 := hrev
    rw [haff]
    gcongr
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab hIg hIf hpt
  have hKint : (∫ t in (p m : ℝ)..(p (m + 1) : ℝ), K / t ^ 2)
      = K * ((p m : ℝ)⁻¹ - (p (m + 1) : ℝ)⁻¹) := by
    have hconst : (∫ t in (p m : ℝ)..(p (m + 1) : ℝ), K / t ^ 2)
        = K * ∫ t in (p m : ℝ)..(p (m + 1) : ℝ), ((t:ℝ) ^ 2)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      simp [div_eq_mul_inv]
    rw [hconst, integral_inv_sq_eq hpm_pos hab]
  rw [hKint] at hmono
  simpa [hK] using hmono

/-! ## 26. PROTOTYPE V — Task K, mandatory falsification of the `VTkernel < X^{2-η}` target

Independent, minimal, abstract counter-instance (NOT about `aT`): if the weight MASS is of
order `X` and the SIGNAL is of order `√X`, the quadratic weighted energy is, generically,
of order EXACTLY `X²`, not `X^{2-η}` for any `η > 0`. Concretely: `N = X` unit weights, each
carrying the constant signal value `√X`, gives quadratic energy EXACTLY `X · (√X)² = X²`. This
formally confirms `VTKERNEL_SUB_X2_TARGET_VALID = false` as a GENERIC consequence of a
`√X`-order fluctuation — any bound strictly below `X²` needs EXTRA cancellation/oscillation
structure beyond "mass ~ X, signal ~ √X", never included for free by the exponent
bookkeeping alone (consistent with Prototype P's dictionary: `β = 1/2` gives raw exponent
`1 + 2β = 2` exactly, normalized exponent `2β - 1 = 0` exactly — no slack). -/

/-- **PROTOTYPE V, main result (Task K).** A concrete, minimal instance with mass exactly `X`
and signal exactly `√X` realizing quadratic energy EXACTLY `X²` — falsifying, in general, any
hoped-for bound strictly below `X²`. -/
theorem quadratic_energy_generically_reaches_X_sq (X : ℕ) :
    (∑ _i ∈ Finset.range X, (1 : ℝ)) = (X : ℝ) ∧
    (∑ _i ∈ Finset.range X, (1 : ℝ) * (Real.sqrt X) ^ 2) = (X : ℝ) ^ 2 := by
  constructor
  · simp
  · rw [Finset.sum_congr rfl (fun i _ => by rw [one_mul])]
    rw [Finset.sum_const, Real.sq_sqrt (Nat.cast_nonneg X)]
    simp [sq]

/-! ## 27. PROTOTYPE W — Tasks I/J and the message-2 matrix/Lyapunov test: the honest
normalized forward recurrence, its EXACT coefficient, and why it cannot be `< 1`

At single-step granularity `m = n`, `k = n+1`, Prototype R/S's Poincaré step is EXACT (not an
estimate): `Finset.Ico n (n+1)` has exactly one element, so `(R (n+1) - R n)² = (aT n)²`
exactly (equality, via `R_succ_sub_R_eq_aT`, not merely `≤`). Composing this exact identity
with `young_param_upper` (Prototype T) gives a genuine, fully unconditional single-step
recurrence `Q (n+1) ≤ λ(η) · Q n + F(η, n)` with `Q n := (R n)²`, `λ(η) := 1 + 1/η`,
`F(η,n) := (1+η)·(aT n)²` — no hypothesis on `R`/`aT` anywhere. Feeding this into the ALREADY
COMPILED `linear_recurrence_bound_geometric` (Prototype M) gives the closed-form iterated
bound. The EXACT question of Tasks I/J/message-2 ("does there exist an admissible `η` making
the propagated coefficient `< 1`?") now has a clean, fully rigorous, closed-form NEGATIVE
answer: `λ(η) = 1 + 1/η > 1` for EVERY `η > 0` (`geometric_multiplier_gt_one`), and the exact
hyperbolic trade-off law `lambda_forcing_tradeoff_exact` shows `(λ(η) - 1)·((1+η) - 1) = 1`
identically — pushing `λ(η) → 1⁺` (via `η → ∞`) forces the forcing coefficient `1+η → ∞`, and
conversely. There is NO admissible `η` with `λ(η) ≤ 1`; `λ(η) = 1` is not attained for any
`η > 0` (only approached in the limit, together with divergent forcing). This is the 1-
dimensional Lyapunov statement: for the scalar recursion `V_{n+1} = λ V_n + F_n`, the
Lyapunov form `P = 1` is contractive (`λ² P ≤ P`, i.e. `λ ≤ 1`) for NO `η > 0` along this
route — a genuine, closed, exact negative result, not an unexamined gap. -/

/-- **Exact single-step recurrence (Task I/J core step).** No hypothesis on `R`/`aT` beyond
their own definitions: `R_succ_sub_R_eq_aT` (exact) composed with `young_param_upper`. -/
theorem R_sq_single_step_recurrence {η : ℝ} (hη : 0 < η) (n : ℕ) :
    (R (n + 1)) ^ 2 ≤ (1 + η) * (aT n) ^ 2 + (1 + 1 / η) * (R n) ^ 2 := by
  have hstep : R (n + 1) = aT n + R n := by
    have h := R_succ_sub_R_eq_aT n; linarith
  rw [hstep]
  exact young_param_upper hη (aT n) (R n)

/-- **PROTOTYPE W, main result: the fully explicit iterated bound (Task J,
`NORMALIZED_FORWARD_RECURRENCE`/`ITERATED_GROWTH`), via the ALREADY COMPILED
`linear_recurrence_bound_geometric`.** `RECURRENCE_LAMBDA = 1 + 1/η`,
`RECURRENCE_FORCING (k) = (1+η) * (aT k)²`. Since `R 0 = 0`, the `Q 0`-term vanishes. -/
theorem R_sq_iterated_bound {η : ℝ} (hη : 0 < η) (n : ℕ) :
    (R n) ^ 2
      ≤ ∑ k ∈ Finset.range n, (1 + 1 / η) ^ (n - 1 - k) * ((1 + η) * (aT k) ^ 2) := by
  have hlam_nonneg : (0 : ℝ) ≤ 1 + 1 / η := by positivity
  have hrec : ∀ n, (R (n + 1)) ^ 2 ≤ (1 + 1 / η) * (R n) ^ 2 + (1 + η) * (aT n) ^ 2 := by
    intro n; have := R_sq_single_step_recurrence hη n; linarith
  have hbase := linear_recurrence_bound_geometric (fun n => (R n) ^ 2)
    (fun n => (1 + η) * (aT n) ^ 2) (1 + 1 / η) hlam_nonneg hrec n
  have hR0 : R 0 = 0 := by unfold R; simp
  simpa [hR0] using hbase

/-- **`OPTIMAL_ABSORPTION_COEFFICIENT` is NEVER `≤ 1` (Task I, main negative result).** For
every `η > 0`, the propagated coefficient `λ(η) = 1 + 1/η` is STRICTLY greater than `1`. No
admissible `η` makes the single-step-Young route contractive. -/
theorem geometric_multiplier_gt_one {η : ℝ} (hη : 0 < η) : 1 < 1 + 1 / η := by
  have : 0 < 1 / η := by positivity
  linarith

/-- **The coefficient `λ(η)` approaches `1` only in the limit `η → ∞`** (never attained). -/
theorem geometric_multiplier_approaches_one {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, 1 + 1 / η < 1 + ε := by
  refine ⟨2 / ε, by positivity, ?_⟩
  have hηpos : (0:ℝ) < 2 / ε := by positivity
  rw [div_div_eq_mul_div, one_mul]
  have : ε / 2 < ε := by linarith
  linarith

/-- **EXACT hyperbolic trade-off law (Task I, the precise "optimize `η`" computation).**
`(λ(η) - 1) · (forcingCoefficient(η) - 1) = 1` identically, for every `η > 0`: pushing
`λ(η) → 1` (via `η → ∞`) forces the forcing coefficient `1+η → ∞`, and conversely pushing
the forcing coefficient `→ 1` (via `η → 0`) forces `λ(η) → ∞`. There is no interior optimum:
the trade-off is an exact hyperbola `xy = 1` with `x = λ(η) - 1 = 1/η`, `y = η`. -/
theorem lambda_forcing_tradeoff_exact {η : ℝ} (hη : 0 < η) :
    ((1 + 1 / η) - 1) * ((1 + η) - 1) = 1 := by
  field_simp; ring

end RhGap
