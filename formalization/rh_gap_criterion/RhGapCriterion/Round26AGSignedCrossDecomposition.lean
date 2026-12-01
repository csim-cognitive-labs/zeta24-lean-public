/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26M57GrammarPairMaxWeightCollapse
import RhGapCriterion.Round25G2CNormalizedWindowEnergy

/-!
# Tour 10AG — exact signed decomposition of the primitive window energy

Nothing here is redefined and nothing is reproved. Every object is consumed as it stands:
`VTkernel`, `energyTerm`, `blockKernelWeight`, `gramWeight`, `gramWindowWeight`,
`rawRWindowEnergy`, `aT`, `R`, `p`, `gnat`, `zerosPrimePosition`, `zerosPrimeGap`.

## What was already compiled, and what was missing

Already compiled, and reused verbatim:

* `double_sum_symm_split` (`Basic.lean`) — the generic `Q = D + O` split of a symmetric
  double sum, with **no** sign, bound or cancellation claimed about `O`;
* `energyTerm_eq_max_index_weight` (M.57 collapse) — the pair kernel depends on `(m,n)`
  only through `max m n`;
* `VTkernel_aT_eq_sum_weighted_R_sq` / `rawRWindowEnergy_eq_sum_weighted_R_sq` — the
  primitive-side Gram representation;
* `zero_reconstructed_any_derived_object_eq` — the `M^Z = M` universal transport.

`double_sum_symm_split` had never been applied to `energyTerm`, to `VTkernel` or to
`rawRWindowEnergy` anywhere in the corpus, current or historical. This file supplies exactly
that specialization and nothing else.

## The identity

Combining the two, with every cross term retained and with its sign:

  `VTkernel aT X N = Σ_{n<N} bk X n · aT n ^ 2 + 2 · Σ_{n<N} bk X n · (aT n · R n)`

where `bk = blockKernelWeight`. Two structural facts are made exact by this form.

1. **The diagonal weight is the TAIL of the Gram weight**, not the Gram weight
   (`blockKernelWeight_eq_gramWeight_tail`):
   `blockKernelWeight X k = Σ_{j ∈ Ico k N} gramWeight X j`.
   So the diagonal part of the primitive energy is *not* the increment window energy
   `normalizedATWindowEnergy`, which weights `aT (j+1) ^ 2` by `gramWindowWeight r U j`
   itself. The primitive and the increment energies differ by this tail resummation
   **before** any cross term is considered.

2. **The whole sign/order content of the primitive sits in one functional**, the
   tail-weighted increment–primitive correlation `Σ_n bk X n · (aT n · R n)`. It is the only
   term in which the order of the increments survives; the diagonal is order-blind.

No absolute value, no square of a sum, no Cauchy–Schwarz and no triangle inequality is used
anywhere in this file: `ABS_TAKEN = false`, `SQUARE_TAKEN = false`,
`CAUCHY_SCHWARZ_USED = false`, `TRIANGLE_INEQUALITY_USED = false`.

## What is proved about the sign, and what is not

Unconditionally (`signed_correlation_ge_neg_half_diagonal`), the nonnegativity of the
primitive Gram energy gives a genuine ONE-SIDED bound on the signed correlation:

  `-(1/2) · Σ_n bk X n · aT n ^ 2 ≤ Σ_n bk X n · (aT n · R n)`.

This assumes no bound on `R`. It is a lower bound only. **No upper bound on the signed
correlation is proved here, and none is claimed**: no class of the grammar pair partition is
shown to cancel, no telescoping of the cross functional beyond the identity itself is
claimed, and `Subexponential normalizedRWindowEnergy` is not established, weakened or
classified.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## 1. The diagonal weight is a tail of the Gram weight -/

/-- **The single-index kernel weight is the TAIL sum of the Gram weights.** For any horizon
`N` dominating the window (`X ≤ p (N+1)`, the same hypothesis as
`VTkernel_aT_eq_sum_weighted_R_sq`) and any `k ≤ N`,
`blockKernelWeight X k = Σ_{j ∈ Ico k N} gramWeight X j`.

Pure composition of `gramWeight_sum_Ico` with `sub_min_eq_max_zero_sub`; this is what
separates the weighting of the primitive energy from that of the increment energy. -/
theorem blockKernelWeight_eq_gramWeight_tail (X : ℝ) (k N : ℕ) (hk : k ≤ N)
    (hX : X ≤ (p (N + 1) : ℝ)) :
    blockKernelWeight X k = ∑ j ∈ Finset.Ico k N, gramWeight X j := by
  rw [gramWeight_sum_Ico X k N hk, min_eq_right hX, sub_min_eq_max_zero_sub]
  unfold blockKernelWeight
  rw [max_comm]

/-! ## 2. The exact signed split of the pair energy -/

/-- The canonical pair kernel is symmetric (the `max` inside `energyTerm` is). -/
theorem energyTerm_symm (a : ℕ → ℝ) (X : ℝ) (m n : ℕ) :
    energyTerm a X m n = energyTerm a X n m := by
  unfold energyTerm
  rw [max_comm ((p (m + 1) : ℝ)) ((p (n + 1) : ℝ))]
  ring

/-- **Exact diagonal / signed-cross split of `VTkernel` (mission §10).** For ANY coefficient
sequence `a`, the full double sum splits into the tail-weighted diagonal mass and twice the
tail-weighted ordered cross functional. Every cross term `m ≠ n` is retained with its sign;
the identity is `double_sum_symm_split` specialized through
`energyTerm_eq_max_index_weight`, and nothing is bounded, dropped or diagonalized. -/
theorem VTkernel_eq_diagonal_add_signed_cross (a : ℕ → ℝ) (X : ℝ) (N : ℕ) :
    VTkernel a X N
      = (∑ n ∈ Finset.range N, blockKernelWeight X n * a n ^ 2)
        + 2 * ∑ n ∈ Finset.range N,
            blockKernelWeight X n * (a n * ∑ m ∈ Finset.range n, a m) := by
  have hsplit := double_sum_symm_split (energyTerm a X) (energyTerm_symm a X) N
  unfold VTkernel
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [energyTerm_eq_max_index_weight, max_self]
    ring
  · congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hterm : ∀ m ∈ Finset.range n,
        energyTerm a X m n = a m * (blockKernelWeight X n * a n) := by
      intro m hm
      rw [energyTerm_eq_max_index_weight, max_eq_right (Finset.mem_range.mp hm).le]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    ring

/-- **The signed cross functional of the primitive is the tail-weighted increment–primitive
correlation.** Specialization of `VTkernel_eq_diagonal_add_signed_cross` at `a = aT`: the
inner ordered partial sum `Σ_{m<n} aT m` is definitionally `R n` (`cumulative_aT_eq_R`), so
the whole order-dependent content of the pair energy is the single functional
`Σ_n blockKernelWeight X n · (aT n · R n)`. -/
theorem VTkernel_aT_eq_diagonal_add_signed_correlation (X : ℝ) (N : ℕ) :
    VTkernel aT X N
      = (∑ n ∈ Finset.range N, blockKernelWeight X n * aT n ^ 2)
        + 2 * ∑ n ∈ Finset.range N, blockKernelWeight X n * (aT n * R n) :=
  VTkernel_eq_diagonal_add_signed_cross aT X N

/-- **The Gram-weighted primitive energy, split exactly (mission §10 target).** The left-hand
side is the compiled primitive representation `VTkernel_aT_eq_sum_weighted_R_sq`; the
right-hand side exhibits the order-blind diagonal increment mass and the signed correlation
that carries all of the order information. Exact identity, no hypothesis beyond the horizon
domination already required by the primitive representation itself. -/
theorem gram_weighted_R_sq_eq_diagonal_add_signed_correlation (X : ℝ) (N : ℕ)
    (hX : X ≤ (p (N + 1) : ℝ)) :
    (∑ j ∈ Finset.range N, gramWeight X j * (R (j + 1)) ^ 2)
      = (∑ n ∈ Finset.range N, blockKernelWeight X n * aT n ^ 2)
        + 2 * ∑ n ∈ Finset.range N, blockKernelWeight X n * (aT n * R n) := by
  rw [← VTkernel_aT_eq_sum_weighted_R_sq X N hX,
    VTkernel_aT_eq_diagonal_add_signed_correlation]

/-! ## 3. The split at the level of the window energy -/

/-- **Exact signed decomposition of `rawRWindowEnergy`.** No hypothesis at all: the raw
window energy is by definition the difference of the two `VTkernel aT` energies, so the split
applies to each and the two tail weights subtract index by index. The window diagonal weight
is `blockKernelWeight (exp U) n - blockKernelWeight (exp U / r) n`, the TAIL of
`gramWindowWeight r U` (`blockKernelWeight_eq_gramWeight_tail` applied at both windows) —
which is precisely why this diagonal term is not `normalizedATWindowEnergy`. -/
theorem rawRWindowEnergy_eq_diagonal_add_signed_correlation (r U : ℝ) :
    rawRWindowEnergy r U
      = (∑ n ∈ Finset.range (canonicalTHorizon U),
          (blockKernelWeight (Real.exp U) n - blockKernelWeight (Real.exp U / r) n)
            * aT n ^ 2)
        + 2 * ∑ n ∈ Finset.range (canonicalTHorizon U),
            (blockKernelWeight (Real.exp U) n - blockKernelWeight (Real.exp U / r) n)
              * (aT n * R n) := by
  have hdiag : (∑ n ∈ Finset.range (canonicalTHorizon U),
        (blockKernelWeight (Real.exp U) n - blockKernelWeight (Real.exp U / r) n) * aT n ^ 2)
      = (∑ n ∈ Finset.range (canonicalTHorizon U),
            blockKernelWeight (Real.exp U) n * aT n ^ 2)
        - ∑ n ∈ Finset.range (canonicalTHorizon U),
            blockKernelWeight (Real.exp U / r) n * aT n ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  have hcross : (∑ n ∈ Finset.range (canonicalTHorizon U),
        (blockKernelWeight (Real.exp U) n - blockKernelWeight (Real.exp U / r) n)
          * (aT n * R n))
      = (∑ n ∈ Finset.range (canonicalTHorizon U),
            blockKernelWeight (Real.exp U) n * (aT n * R n))
        - ∑ n ∈ Finset.range (canonicalTHorizon U),
            blockKernelWeight (Real.exp U / r) n * (aT n * R n) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  unfold rawRWindowEnergy
  rw [VTkernel_aT_eq_diagonal_add_signed_correlation,
    VTkernel_aT_eq_diagonal_add_signed_correlation, hdiag, hcross]
  ring

/-! ## 4. The one-sided unconditional bound on the signed correlation -/

/-- **Unconditional lower bound on the signed correlation.** The primitive Gram energy is a
sum of nonnegative terms, so the signed correlation cannot fall below minus half the diagonal
increment mass. This assumes NO bound on `R`, uses no absolute value and no Cauchy–Schwarz:
it is the nonnegativity of `Σ_j gramWeight X j · R(j+1)^2` read through the exact split.

It is a LOWER bound only. The corresponding upper bound — the relation that would let the
diagonal increment mass control the primitive energy — is not proved here. -/
theorem signed_correlation_ge_neg_half_diagonal (X : ℝ) (N : ℕ)
    (hX : X ≤ (p (N + 1) : ℝ)) :
    -(1 / 2) * (∑ n ∈ Finset.range N, blockKernelWeight X n * aT n ^ 2)
      ≤ ∑ n ∈ Finset.range N, blockKernelWeight X n * (aT n * R n) := by
  have hnn : 0 ≤ VTkernel aT X N := by
    rw [VTkernel_aT_eq_sum_weighted_R_sq X N hX]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (gramWeight_nonneg X j) (sq_nonneg _))
  rw [VTkernel_aT_eq_diagonal_add_signed_correlation] at hnn
  linarith

/-! ## 5. Transport of the signed decomposition by `M^Z = M` -/

/-- **The signed cross functional transports verbatim to the zero-reconstructed
realization.** Built from the zero-reconstructed position/gap pair `(zerosPrimePosition,
zerosPrimeGap)`, with its own increments and its own ordered partial sums, the tail-weighted
increment–primitive correlation equals EXACTLY the canonical one. Signs, order and every
individual term are preserved: the two sums run over the same index set and agree term by
term. Instance of the universal transport `zero_reconstructed_any_derived_object_eq`; no
second grammar is introduced and `M^Z = M` is used, not reproved. -/
theorem zero_reconstructed_signed_correlation_eq (X : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, blockKernelWeight X n *
        (((zerosPrimeGap n : ℝ) - Real.log (zerosPrimePosition n : ℝ)) *
          ∑ m ∈ Finset.range n,
            ((zerosPrimeGap m : ℝ) - Real.log (zerosPrimePosition m : ℝ))))
      = ∑ n ∈ Finset.range N, blockKernelWeight X n * (aT n * R n) := by
  rw [zero_reconstructed_any_derived_object_eq
    (fun pos gap => ∑ n ∈ Finset.range N, blockKernelWeight X n *
      (((gap n : ℝ) - Real.log (pos n : ℝ)) *
        ∑ m ∈ Finset.range n, ((gap m : ℝ) - Real.log (pos m : ℝ))))]
  have hcast : ∀ k : ℕ, ((gnat k : ℝ) - Real.log (p k : ℝ)) = aT k := by
    intro k
    unfold aT
    have h : (gnat k : ℝ) = (g k : ℝ) := by exact_mod_cast (g_eq_gnat_cast k).symm
    rw [h]
  simp only [hcast]
  exact Finset.sum_congr rfl (fun n _ => rfl)

/-- **The diagonal increment mass transports verbatim as well.** Same universal transport,
same index set, term by term. -/
theorem zero_reconstructed_diagonal_increment_mass_eq (X : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, blockKernelWeight X n *
        ((zerosPrimeGap n : ℝ) - Real.log (zerosPrimePosition n : ℝ)) ^ 2)
      = ∑ n ∈ Finset.range N, blockKernelWeight X n * aT n ^ 2 := by
  rw [zero_reconstructed_any_derived_object_eq
    (fun pos gap => ∑ n ∈ Finset.range N, blockKernelWeight X n *
      ((gap n : ℝ) - Real.log (pos n : ℝ)) ^ 2)]
  have hcast : ∀ k : ℕ, ((gnat k : ℝ) - Real.log (p k : ℝ)) = aT k := by
    intro k
    unfold aT
    have h : (gnat k : ℝ) = (g k : ℝ) := by exact_mod_cast (g_eq_gnat_cast k).symm
    rw [h]
  simp only [hcast]

/-- **The whole signed decomposition, read on the zero-reconstructed realization.** The
canonical primitive Gram energy equals the zero-reconstructed diagonal mass plus twice the
zero-reconstructed signed correlation. `M^Z = M` is used to carry BOTH sides of the signed
split, not merely the total energy. -/
theorem gram_weighted_R_sq_eq_zero_reconstructed_diagonal_add_signed_correlation
    (X : ℝ) (N : ℕ) (hX : X ≤ (p (N + 1) : ℝ)) :
    (∑ j ∈ Finset.range N, gramWeight X j * (R (j + 1)) ^ 2)
      = (∑ n ∈ Finset.range N, blockKernelWeight X n *
            ((zerosPrimeGap n : ℝ) - Real.log (zerosPrimePosition n : ℝ)) ^ 2)
        + 2 * ∑ n ∈ Finset.range N, blockKernelWeight X n *
            (((zerosPrimeGap n : ℝ) - Real.log (zerosPrimePosition n : ℝ)) *
              ∑ m ∈ Finset.range n,
                ((zerosPrimeGap m : ℝ) - Real.log (zerosPrimePosition m : ℝ))) := by
  rw [zero_reconstructed_diagonal_increment_mass_eq, zero_reconstructed_signed_correlation_eq]
  exact gram_weighted_R_sq_eq_diagonal_add_signed_correlation X N hX

end RhGap

/-!
## Audit d'axiomes (Tour 10AG)
-/

#print axioms RhGap.blockKernelWeight_eq_gramWeight_tail
#print axioms RhGap.energyTerm_symm
#print axioms RhGap.VTkernel_eq_diagonal_add_signed_cross
#print axioms RhGap.VTkernel_aT_eq_diagonal_add_signed_correlation
#print axioms RhGap.gram_weighted_R_sq_eq_diagonal_add_signed_correlation
#print axioms RhGap.rawRWindowEnergy_eq_diagonal_add_signed_correlation
#print axioms RhGap.signed_correlation_ge_neg_half_diagonal
#print axioms RhGap.zero_reconstructed_signed_correlation_eq
#print axioms RhGap.zero_reconstructed_diagonal_increment_mass_eq
#print axioms RhGap.gram_weighted_R_sq_eq_zero_reconstructed_diagonal_add_signed_correlation
