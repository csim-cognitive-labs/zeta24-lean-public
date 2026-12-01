/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26M57ScaleInjectionEnergy
import RhGapCriterion.Round25G2CGrammarBridge

/-!
# Tour 10A — the M.57 pairwise block energy under the common prime/zero grammar

This file exploits the ALREADY-COMPILED prime/zero grammar bridge
(`Round25G2CGrammarBridge.lean`, Round 24 transport) on the M.57 pairwise block energy
`scaleBlockPairEnergy` (`Round26M57ScaleInjectionEnergy.lean`). Nothing is reconstructed:
`innovationJ`, `innovationJFrom`, `energyTerm`, `VTkernel`, `scaleBlockPairEnergy`,
`scaleBlockPairEnergyFrom`, `canonicalGrammarPairClass`,
`zeroReconstructedGrammarPairClass`, `zerosPrimePosition`, `zerosPrimeGap` are all consumed
as they stand.

## Part 1 — the grammar-pair partition at the block (mission §5)

`canonicalTEnergy_eq_sum_grammar_pair_classes` (M.46) partitions the FULL
`range N ×ˢ range N` energy. It does NOT cover the M.57 block `Ico my mx`. Part 1 supplies
the missing block-level instance, plus its zero-reconstructed counterpart and the
FIBER-BY-FIBER (not merely total) prime/zero equality.

## Part 2 — the exact max-index collapse (the actual content of the tour)

The mission's §6 warning is respected: the 16-class partition is NOT the result. The result
is that the canonical kernel weight of `energyTerm` is, EXACTLY,

  `energyTerm a X m n = a m * a n * blockKernelWeight X (max m n)`,

because `max (p (m+1)) (p (n+1)) = p (max m n + 1)` (`p` is strictly monotone). The pair
weight therefore depends on `(m, n)` only through `max m n`, and the FULL double sum —
every cross term `m ≠ n` retained, no triangle inequality, no Cauchy–Schwarz, no
diagonalization, no dropping of `m ≠ n` — collapses EXACTLY to a telescoping sum of SQUARED
PREFIX INNOVATION SUMS:

  `scaleBlockPairEnergy X my mx
     = ∑ k ∈ Ico my mx, blockKernelWeight X k * (P(k+1)^2 - P(k)^2)`,

where `P k = ∑_{i ∈ Ico my k} innovationJ i`.

Since `blockKernelWeight X ·` is nonnegative and ANTITONE (again by strict monotonicity of
`p`) and `P my = 0`, the nonnegative Abel coefficients telescope to `blockKernelWeight X my`
and give, unconditionally,

  `blockKernelWeight X mx * P(mx)^2 ≤ scaleBlockPairEnergy X my mx ≤ blockKernelWeight X my * B`

for any `B` dominating the squared prefix sums on `Icc my mx`. This is a genuine
cancellation-preserving reduction: the `K^2` cross terms are replaced by a supremum of
SQUARED PARTIAL INNOVATION SUMS, not by `(Σ |innovationJ|)^2`.

## Part 3 — prime/zero transport, and what is NOT claimed

The collapse transports verbatim to the zero-reconstructed realization, via
`zero_reconstructed_scale_block_pair_energy_eq_canonical` and
`zero_reconstructed_innovationJ_eq`. This is an exact transport and NOTHING MORE: the
zero-side realization supplies no second, independent constraint here, and this file does
not claim one.

Explicitly NOT proved here, and not claimed anywhere below:

* no grammar-pair class is shown to cancel (`canonicalGrammarPairClass` fibers are not
  intervals, so the max-index telescoping is transverse to them);
* no bound on `thetaScaleFourMellinEnergy`, no `Subexponential` instance, no `B4` bound;
* `class_drift_conservation_under_tilt` is not instantiated and no tilt hypothesis is used;
* `ProjectedAnnularScaleFourAccumulation` is not targeted.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## Part 1 — the grammar-pair partition at the M.57 block -/

/-- **Block-level grammar-pair partition (mission §5).** The M.57 block pairwise energy
partitions EXACTLY into the sum over the sixteen `Transform6 × Transform6` grammar-pair
classes of the already-canonical classifier `canonicalGrammarPairClass` (M.46). Same
classifier, same kernel `energyTerm`, same block `Ico my mx`; only the index set differs
from `canonicalTEnergy_eq_sum_grammar_pair_classes`, which lives on `range N ×ˢ range N`. -/
theorem scaleBlockPairEnergy_eq_sum_grammar_pair_classes (X : ℝ) (my mx : ℕ) :
    (∑ k : Transform6 × Transform6,
        ∑ mn ∈ (Finset.Ico my mx ×ˢ Finset.Ico my mx).filter
            (fun mn => canonicalGrammarPairClass mn = k),
          energyTerm innovationJ X mn.1 mn.2)
      = scaleBlockPairEnergy X my mx := by
  rw [Finset.sum_fiberwise (Finset.Ico my mx ×ˢ Finset.Ico my mx) canonicalGrammarPairClass
    (fun mn => energyTerm innovationJ X mn.1 mn.2)]
  unfold scaleBlockPairEnergy
  rw [Finset.sum_product]

/-- **Zero-reconstructed block pairwise energy** — not a new object: exactly
`scaleBlockPairEnergyFrom` (M.57 §10) at the zero-reconstructed position/gap pair. -/
noncomputable def zeroReconstructedScaleBlockPairEnergy (X : ℝ) (my mx : ℕ) : ℝ :=
  scaleBlockPairEnergyFrom zerosPrimePosition zerosPrimeGap X my mx

/-- The zero-reconstructed block pairwise energy is EXACTLY the canonical one
(`zero_reconstructed_scale_block_pair_energy_eq_canonical`, M.57 §10). -/
theorem zeroReconstructedScaleBlockPairEnergy_eq_canonical (X : ℝ) (my mx : ℕ) :
    zeroReconstructedScaleBlockPairEnergy X my mx = scaleBlockPairEnergy X my mx :=
  zero_reconstructed_scale_block_pair_energy_eq_canonical X my mx

/-- **Fiber-by-fiber prime/zero equality of the block pairwise energy (mission §5).**
Stronger than the total equality: for EACH of the sixteen grammar-pair classes `k`, the
class energy of the zero-reconstructed realization (own classifier
`zeroReconstructedGrammarPairClass`, own innovation `innovationJFrom zerosPrimePosition
zerosPrimeGap`) equals the canonical class energy. Signs, order, cross terms and the block
boundary are all preserved: the two summations are over the same index set, term by term. -/
theorem zero_reconstructed_scale_block_pair_energy_grammar_class_eq
    (X : ℝ) (my mx : ℕ) (k : Transform6 × Transform6) :
    (∑ mn ∈ (Finset.Ico my mx ×ˢ Finset.Ico my mx).filter
        (fun mn => zeroReconstructedGrammarPairClass mn = k),
      energyTerm (innovationJFrom zerosPrimePosition zerosPrimeGap) X mn.1 mn.2)
      = ∑ mn ∈ (Finset.Ico my mx ×ˢ Finset.Ico my mx).filter
          (fun mn => canonicalGrammarPairClass mn = k),
        energyTerm innovationJ X mn.1 mn.2 := by
  have hfilter : (Finset.Ico my mx ×ˢ Finset.Ico my mx).filter
        (fun mn => zeroReconstructedGrammarPairClass mn = k)
      = (Finset.Ico my mx ×ˢ Finset.Ico my mx).filter
          (fun mn => canonicalGrammarPairClass mn = k) := by
    apply Finset.filter_congr
    intro mn _
    rw [zeroReconstructedGrammarPairClass_eq_canonicalGrammarPairClass]
  rw [hfilter]
  refine Finset.sum_congr rfl (fun mn _ => ?_)
  unfold energyTerm
  rw [zero_reconstructed_innovationJ_eq, zero_reconstructed_innovationJ_eq]

/-- **Block-level grammar-pair partition, zero-reconstructed realization.** Assembles the
sixteen fiber equalities into the partition of the zero-reconstructed block energy. -/
theorem zero_reconstructed_scale_block_pair_energy_grammar_partition_eq (X : ℝ) (my mx : ℕ) :
    (∑ k : Transform6 × Transform6,
        ∑ mn ∈ (Finset.Ico my mx ×ˢ Finset.Ico my mx).filter
            (fun mn => zeroReconstructedGrammarPairClass mn = k),
          energyTerm (innovationJFrom zerosPrimePosition zerosPrimeGap) X mn.1 mn.2)
      = zeroReconstructedScaleBlockPairEnergy X my mx := by
  rw [zeroReconstructedScaleBlockPairEnergy_eq_canonical,
    ← scaleBlockPairEnergy_eq_sum_grammar_pair_classes X my mx]
  exact Finset.sum_congr rfl
    (fun k _ => zero_reconstructed_scale_block_pair_energy_grammar_class_eq X my mx k)

/-! ## Part 2 — the exact max-index collapse -/

/-- The kernel weight already present inside `energyTerm` (`TransformDecomposition.lean`),
read off at a SINGLE index. Not a new kernel: `energyTerm a X m n` is proved below to be
`a m * a n * blockKernelWeight X (max m n)`. -/
noncomputable def blockKernelWeight (X : ℝ) (k : ℕ) : ℝ := max (X - (p (k + 1) : ℝ)) 0

theorem blockKernelWeight_nonneg (X : ℝ) (k : ℕ) : 0 ≤ blockKernelWeight X k :=
  le_max_right _ _

/-- The kernel weight is ANTITONE in the index, because `p` is strictly monotone. -/
theorem blockKernelWeight_antitone (X : ℝ) {i j : ℕ} (hij : i ≤ j) :
    blockKernelWeight X j ≤ blockKernelWeight X i := by
  unfold blockKernelWeight
  have hp : (p (i + 1) : ℝ) ≤ (p (j + 1) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : i + 1 ≤ j + 1)
  exact max_le_max (by linarith) le_rfl

/-- **The canonical pair kernel depends on `(m, n)` only through `max m n`.** Exact
identity, no hypothesis: `max (p (m+1)) (p (n+1)) = p (max m n + 1)` since `p` is strictly
monotone. This is the structural fact the whole tour rests on. -/
theorem energyTerm_eq_max_index_weight (a : ℕ → ℝ) (X : ℝ) (m n : ℕ) :
    energyTerm a X m n = a m * a n * blockKernelWeight X (max m n) := by
  unfold energyTerm blockKernelWeight
  have hmax : max ((p (m + 1) : ℝ)) ((p (n + 1) : ℝ)) = (p (max m n + 1) : ℝ) := by
    rcases le_total m n with h | h
    · have hp : (p (m + 1) : ℝ) ≤ (p (n + 1) : ℝ) := by
        exact_mod_cast p_strictMono.monotone (by omega : m + 1 ≤ n + 1)
      rw [max_eq_right hp, max_eq_right h]
    · have hp : (p (n + 1) : ℝ) ≤ (p (m + 1) : ℝ) := by
        exact_mod_cast p_strictMono.monotone (by omega : n + 1 ≤ m + 1)
      rw [max_eq_left hp, max_eq_left h]
  rw [hmax]

/-- Prefix innovation sum of the block: `P k = ∑_{i ∈ Ico my k} innovationJ i`. A PREFIX of
the already-canonical block innovation sum, built from the canonical `innovationJ`; no new
innovation is defined. -/
noncomputable def blockInnovationPrefix (my k : ℕ) : ℝ := ∑ i ∈ Finset.Ico my k, innovationJ i

@[simp] theorem blockInnovationPrefix_self (my : ℕ) : blockInnovationPrefix my my = 0 := by
  unfold blockInnovationPrefix
  rw [Finset.Ico_self, Finset.sum_empty]

theorem blockInnovationPrefix_succ {my k : ℕ} (h : my ≤ k) :
    blockInnovationPrefix my (k + 1) = blockInnovationPrefix my k + innovationJ k := by
  unfold blockInnovationPrefix
  exact Finset.sum_Ico_succ_top h _

/-- **Generic max-weight collapse.** For ANY coefficient sequence `a` and ANY weight `w`,
the full double sum over `Ico my mx ×ˢ Ico my mx` of `a m * a n * w (max m n)` — every cross
term retained, with its sign — equals EXACTLY the telescoping sum of squared prefix sums
weighted by `w`. No inequality, no norm, no diagonalization is used. -/
theorem sum_pair_max_weight_eq_prefix_square_telescope (a w : ℕ → ℝ) (my : ℕ) :
    ∀ mx : ℕ, my ≤ mx →
      (∑ m ∈ Finset.Ico my mx, ∑ n ∈ Finset.Ico my mx, a m * a n * w (max m n))
        = ∑ k ∈ Finset.Ico my mx,
            w k * ((∑ i ∈ Finset.Ico my (k + 1), a i) ^ 2
              - (∑ i ∈ Finset.Ico my k, a i) ^ 2) := by
  intro mx hmx
  induction mx, hmx using Nat.le_induction with
  | base => simp
  | succ mx hmx ih =>
    have hsplit : ∀ f : ℕ → ℕ → ℝ,
        (∑ m ∈ Finset.Ico my (mx + 1), ∑ n ∈ Finset.Ico my (mx + 1), f m n)
          = (∑ m ∈ Finset.Ico my mx, ∑ n ∈ Finset.Ico my mx, f m n)
            + (∑ m ∈ Finset.Ico my mx, f m mx)
            + (∑ n ∈ Finset.Ico my mx, f mx n) + f mx mx := by
      intro f
      rw [Finset.sum_Ico_succ_top hmx (fun m => ∑ n ∈ Finset.Ico my (mx + 1), f m n),
        Finset.sum_congr rfl (fun m _ => Finset.sum_Ico_succ_top hmx (fun n => f m n)),
        Finset.sum_Ico_succ_top hmx (fun n => f mx n), Finset.sum_add_distrib]
      ring
    rw [hsplit (fun m n => a m * a n * w (max m n))]
    have hleft : (∑ m ∈ Finset.Ico my mx, a m * a mx * w (max m mx))
        = (∑ i ∈ Finset.Ico my mx, a i) * (a mx * w mx) := by
      have hterm : ∀ m ∈ Finset.Ico my mx,
          a m * a mx * w (max m mx) = a m * (a mx * w mx) := by
        intro m hm
        rw [max_eq_right (Finset.mem_Ico.mp hm).2.le]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hright : (∑ n ∈ Finset.Ico my mx, a mx * a n * w (max mx n))
        = (∑ i ∈ Finset.Ico my mx, a i) * (a mx * w mx) := by
      have hterm : ∀ n ∈ Finset.Ico my mx,
          a mx * a n * w (max mx n) = a n * (a mx * w mx) := by
        intro n hn
        rw [max_eq_left (Finset.mem_Ico.mp hn).2.le]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    rw [hleft, hright, ih, Finset.sum_Ico_succ_top hmx,
      Finset.sum_Ico_succ_top hmx (fun i => a i)]
    rw [max_self]
    ring

/-- **Tour 10A main identity: the M.57 block pairwise energy collapses EXACTLY to a
telescoping sum of squared prefix innovation sums.** Every cross term `m ≠ n` is retained;
the collapse is an identity, obtained from `energyTerm_eq_max_index_weight`, not from any
majorization. -/
theorem scaleBlockPairEnergy_eq_prefix_square_telescope (X : ℝ) {my mx : ℕ} (h : my ≤ mx) :
    scaleBlockPairEnergy X my mx
      = ∑ k ∈ Finset.Ico my mx, blockKernelWeight X k *
          ((blockInnovationPrefix my (k + 1)) ^ 2 - (blockInnovationPrefix my k) ^ 2) := by
  unfold scaleBlockPairEnergy blockInnovationPrefix
  rw [Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl
    (fun n _ => energyTerm_eq_max_index_weight innovationJ X m n))]
  exact sum_pair_max_weight_eq_prefix_square_telescope innovationJ (blockKernelWeight X) my mx h

/-! ### Abel bounds for a nonnegative antitone weight against a telescoped square -/

/-- Abel upper bound for an antitone nonnegative weight against a telescoped nonnegative
quantity vanishing at the left endpoint. The nonnegative Abel coefficients telescope to
`w my`, so the whole sum is at most `w my * B`. Proved by monotone descent of the augmented
functional `Σ + w mx * (B - Q mx)`, not by `Finset.sum_Ico_by_parts` (no `ℕ` truncated
subtraction anywhere). -/
theorem antitone_weight_telescope_upper (w Q : ℕ → ℝ) (my : ℕ) (B : ℝ)
    (hwanti : ∀ i j : ℕ, i ≤ j → w j ≤ w i) (hQmy : Q my = 0) :
    ∀ mx : ℕ, my ≤ mx → (∀ k ∈ Finset.Icc my mx, Q k ≤ B) →
      (∑ k ∈ Finset.Ico my mx, w k * (Q (k + 1) - Q k)) + w mx * (B - Q mx) ≤ w my * B := by
  intro mx hmx
  induction mx, hmx using Nat.le_induction with
  | base =>
    intro _
    rw [Finset.Ico_self, Finset.sum_empty, hQmy]
    linarith
  | succ mx hmx ih =>
    intro hQB
    have hQBmx : ∀ k ∈ Finset.Icc my mx, Q k ≤ B := by
      intro k hk
      exact hQB k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ mx)⟩)
    have hih := ih hQBmx
    have hQsucc : Q (mx + 1) ≤ B :=
      hQB (mx + 1) (Finset.mem_Icc.mpr ⟨le_trans hmx (Nat.le_succ mx), le_rfl⟩)
    have hwstep : w (mx + 1) ≤ w mx := hwanti mx (mx + 1) (Nat.le_succ mx)
    have hprod : (w (mx + 1) - w mx) * (B - Q (mx + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [Finset.sum_Ico_succ_top hmx]
    nlinarith [hprod, hih]

/-- Abel lower bound, same hypotheses minus the upper bound: the telescoped sum is at least
`w mx * Q mx`, in particular NONNEGATIVE. -/
theorem antitone_weight_telescope_lower (w Q : ℕ → ℝ) (my : ℕ)
    (hwanti : ∀ i j : ℕ, i ≤ j → w j ≤ w i) (hQmy : Q my = 0) (hQnn : ∀ k, 0 ≤ Q k) :
    ∀ mx : ℕ, my ≤ mx →
      w mx * Q mx ≤ ∑ k ∈ Finset.Ico my mx, w k * (Q (k + 1) - Q k) := by
  intro mx hmx
  induction mx, hmx using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, hQmy]
    simp
  | succ mx hmx ih =>
    have hwstep : w (mx + 1) ≤ w mx := hwanti mx (mx + 1) (Nat.le_succ mx)
    rw [Finset.sum_Ico_succ_top hmx]
    nlinarith [ih, hQnn (mx + 1)]

/-! ### The Tour 10A bounds on the M.57 block pairwise energy -/

/-- **Tour 10A upper bound (P3/P4 form).** The FULL pairwise block energy — all `K^2` terms,
diagonal and cross — is bounded by the HEAD kernel weight `blockKernelWeight X my` times any
uniform bound `B` on the SQUARED PREFIX INNOVATION SUMS of the block.

This is not a term-by-term majorization: it retains every cancellation among the
`innovationJ`, since the only surviving arithmetic quantity is `sup_k (∑_{Ico my k}
innovationJ)^2`, and NOT `(∑_k |innovationJ k|)^2`. -/
theorem scaleBlockPairEnergy_le_head_weight_mul_prefix_square_bound
    (X : ℝ) {my mx : ℕ} (h : my ≤ mx) (B : ℝ)
    (hB : ∀ k ∈ Finset.Icc my mx, (blockInnovationPrefix my k) ^ 2 ≤ B) :
    scaleBlockPairEnergy X my mx ≤ blockKernelWeight X my * B := by
  have habel := antitone_weight_telescope_upper (blockKernelWeight X)
    (fun k => (blockInnovationPrefix my k) ^ 2) my B
    (fun i j hij => blockKernelWeight_antitone X hij)
    (by simp) mx h hB
  have hmxB : (blockInnovationPrefix my mx) ^ 2 ≤ B :=
    hB mx (Finset.mem_Icc.mpr ⟨h, le_rfl⟩)
  have hrest : 0 ≤ blockKernelWeight X mx * (B - (blockInnovationPrefix my mx) ^ 2) :=
    mul_nonneg (blockKernelWeight_nonneg X mx) (by linarith)
  rw [scaleBlockPairEnergy_eq_prefix_square_telescope X h]
  linarith

/-- **Tour 10A lower bound.** The block pairwise energy is at least the tail weight times the
squared FULL block innovation sum; in particular it is nonnegative. Proved from below, in
the discipline of step 9c. -/
theorem tail_weight_mul_block_square_le_scaleBlockPairEnergy
    (X : ℝ) {my mx : ℕ} (h : my ≤ mx) :
    blockKernelWeight X mx * (blockInnovationPrefix my mx) ^ 2
      ≤ scaleBlockPairEnergy X my mx := by
  rw [scaleBlockPairEnergy_eq_prefix_square_telescope X h]
  exact antitone_weight_telescope_lower (blockKernelWeight X)
    (fun k => (blockInnovationPrefix my k) ^ 2) my
    (fun i j hij => blockKernelWeight_antitone X hij) (by simp) (fun k => sq_nonneg _) mx h

theorem scaleBlockPairEnergy_nonneg (X : ℝ) {my mx : ℕ} (h : my ≤ mx) :
    0 ≤ scaleBlockPairEnergy X my mx :=
  le_trans (mul_nonneg (blockKernelWeight_nonneg X mx) (sq_nonneg _))
    (tail_weight_mul_block_square_le_scaleBlockPairEnergy X h)

/-! ### The prefix innovation sums are the `aT` prefix sums up to a unit coboundary -/

/-- Each prefix innovation sum is the corresponding `aT` prefix sum minus a genuinely
telescoped coboundary, bounded by `1` in absolute value (`phiOf` takes values in `[0,1]`).
No new potential, no new innovation: `aT_eq_innovationJ_add_coboundary` (B4) summed over the
prefix. -/
theorem blockInnovationPrefix_eq_aT_prefix_sub_coboundary (my : ℕ) :
    ∀ k : ℕ, my ≤ k →
      blockInnovationPrefix my k = (∑ i ∈ Finset.Ico my k, aT i) - (phiOf k - phiOf my) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [blockInnovationPrefix_succ hk, ih, Finset.sum_Ico_succ_top hk (fun i => aT i),
      aT_eq_innovationJ_add_coboundary k]
    ring

/-- **Bridge form of the Tour 10A bound.** If the `aT` prefix sums of the block are bounded
by `D` in absolute value — the Chebyshev/`θ`-defect quantity the B4 obligation is about —
then the full pairwise block energy is at most `blockKernelWeight X my * (D + 1) ^ 2`. The
`+1` is exactly the unit grammatical coboundary, already known to be bounded. -/
theorem scaleBlockPairEnergy_le_head_weight_mul_aT_prefix_bound
    (X : ℝ) {my mx : ℕ} (h : my ≤ mx) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ k ∈ Finset.Icc my mx, |∑ i ∈ Finset.Ico my k, aT i| ≤ D) :
    scaleBlockPairEnergy X my mx ≤ blockKernelWeight X my * (D + 1) ^ 2 := by
  refine scaleBlockPairEnergy_le_head_weight_mul_prefix_square_bound X h _ (fun k hk => ?_)
  have hkmy : my ≤ k := (Finset.mem_Icc.mp hk).1
  have hcob : |phiOf k - phiOf my| ≤ 1 :=
    unit_potential_difference_bound_v2 (phiOf my) (phiOf k)
      (phiOf_mem_zero_one my).1 (phiOf_mem_zero_one my).2
      (phiOf_mem_zero_one k).1 (phiOf_mem_zero_one k).2
  have haT := hD k hk
  have habs : |blockInnovationPrefix my k| ≤ D + 1 := by
    rw [blockInnovationPrefix_eq_aT_prefix_sub_coboundary my k hkmy]
    calc |(∑ i ∈ Finset.Ico my k, aT i) - (phiOf k - phiOf my)|
        ≤ |∑ i ∈ Finset.Ico my k, aT i| + |phiOf k - phiOf my| := abs_sub _ _
      _ ≤ D + 1 := by linarith
  have := sq_abs (blockInnovationPrefix my k)
  nlinarith [abs_nonneg (blockInnovationPrefix my k)]

/-! ## Part 3 — the collapse in the zero-reconstructed realization -/

/-- **Prime/zero transport of the collapse (mission H6).** The zero-reconstructed block
pairwise energy obeys the SAME max-index collapse, with the prefix sums of the
zero-reconstructed innovation. This is an exact transport of the identity, and NOTHING more:
it supplies no second, independent constraint on the residual. -/
theorem zero_reconstructed_scale_block_pair_energy_prefix_square_telescope
    (X : ℝ) {my mx : ℕ} (h : my ≤ mx) :
    zeroReconstructedScaleBlockPairEnergy X my mx
      = ∑ k ∈ Finset.Ico my mx, blockKernelWeight X k *
          ((∑ i ∈ Finset.Ico my (k + 1), innovationJFrom zerosPrimePosition zerosPrimeGap i) ^ 2
            - (∑ i ∈ Finset.Ico my k,
                innovationJFrom zerosPrimePosition zerosPrimeGap i) ^ 2) := by
  rw [zeroReconstructedScaleBlockPairEnergy_eq_canonical,
    scaleBlockPairEnergy_eq_prefix_square_telescope X h]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold blockInnovationPrefix
  rw [Finset.sum_congr rfl (fun i _ => (zero_reconstructed_innovationJ_eq i).symm),
    Finset.sum_congr rfl (fun i _ => (zero_reconstructed_innovationJ_eq i).symm)]

/-- **Tour 10A upper bound, zero-reconstructed realization.** Same bound, same head weight,
same block. -/
theorem zeroReconstructedScaleBlockPairEnergy_le_head_weight_mul_prefix_square_bound
    (X : ℝ) {my mx : ℕ} (h : my ≤ mx) (B : ℝ)
    (hB : ∀ k ∈ Finset.Icc my mx, (blockInnovationPrefix my k) ^ 2 ≤ B) :
    zeroReconstructedScaleBlockPairEnergy X my mx ≤ blockKernelWeight X my * B := by
  rw [zeroReconstructedScaleBlockPairEnergy_eq_canonical]
  exact scaleBlockPairEnergy_le_head_weight_mul_prefix_square_bound X h B hB

end RhGap

/-!
## Audit d'axiomes (Tour 10A)
-/

#print axioms RhGap.scaleBlockPairEnergy_eq_sum_grammar_pair_classes
#print axioms RhGap.zeroReconstructedScaleBlockPairEnergy_eq_canonical
#print axioms RhGap.zero_reconstructed_scale_block_pair_energy_grammar_class_eq
#print axioms RhGap.zero_reconstructed_scale_block_pair_energy_grammar_partition_eq
#print axioms RhGap.blockKernelWeight_antitone
#print axioms RhGap.energyTerm_eq_max_index_weight
#print axioms RhGap.sum_pair_max_weight_eq_prefix_square_telescope
#print axioms RhGap.scaleBlockPairEnergy_eq_prefix_square_telescope
#print axioms RhGap.antitone_weight_telescope_upper
#print axioms RhGap.antitone_weight_telescope_lower
#print axioms RhGap.scaleBlockPairEnergy_le_head_weight_mul_prefix_square_bound
#print axioms RhGap.tail_weight_mul_block_square_le_scaleBlockPairEnergy
#print axioms RhGap.scaleBlockPairEnergy_nonneg
#print axioms RhGap.blockInnovationPrefix_eq_aT_prefix_sub_coboundary
#print axioms RhGap.scaleBlockPairEnergy_le_head_weight_mul_aT_prefix_bound
#print axioms RhGap.zero_reconstructed_scale_block_pair_energy_prefix_square_telescope
#print axioms RhGap.zeroReconstructedScaleBlockPairEnergy_le_head_weight_mul_prefix_square_bound
