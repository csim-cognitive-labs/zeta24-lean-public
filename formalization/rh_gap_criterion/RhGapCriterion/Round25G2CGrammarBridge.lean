/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round25G2CEnergyBridge
import RhGapCriterion.ZeroReconstructedMetaPattern

/-!
# Round 25-G2C (M.46) — the canonical `T` energy consumes the reconstructed grammar

Normative correction to M.45: `canonicalTEnergy` (`Round25G2CEnergyBridge.lean`) must be
placed inside the already-proved zero-reconstructed grammar
(`ZeroReconstructedMetaPattern.lean`, `TransformDecomposition.lean`) before any Gram
representation is attempted. This file executes Steps 1–3 of that correction.

## What this file proves (unconditional, no `sorry`/`admit`/new axiom)

1. **Step 1 — energy reconstructed from the zeros.** `zeroReconstructedCanonicalTEnergy`
   (`zeroReconstructedVTkernel` at the same window/horizon as `canonicalTEnergy`) is
   EXACTLY `canonicalTEnergy`, via `zero_reconstructed_energy_term_eq` (Round 24) and
   `canonicalTEnergy_eq_VTkernel_aT_of_ge_horizon` (M.45). No new energy, no new horizon.

2. **Step 2 — exact grammar-pair partition.** The pair classifier
   `canonicalGrammarPairClass` (the two already-canonical `Transform6` transitions at
   indices `m, n`) coincides pointwise with its zero-reconstructed counterpart
   `zeroReconstructedGrammarPairClass` (built from `zeroReconstructedRelationOf`, Round
   24), and `canonicalTEnergy`/`zeroReconstructedCanonicalTEnergy` both decompose
   EXACTLY as the sum over this classifier's fibers — a direct instance of
   `energy_kernel_class_partition` (Tour 19) and `zero_reconstructed_energy_partition_eq`
   (Round 24). No new classifier competing with the one `energy_kernel_class_partition`
   already consumes.

3. **Step 3 — reconstructed transformation-conditioned increment.** The canonical
   identity `transformation_conditioned_increment_decomposition` (Tour 19) transports
   verbatim to `zeroReconstructedTmode`, via `zero_reconstructed_modes_eq` (Round 24).
   No new decomposition is proved from scratch.

## What this file explicitly does NOT prove

Steps 4–6 of the M.46 mission (placing the P5 orbit inside the corrected `T` signal at
primes, an explicit Gram representation of `energyKernelG`, and the coercive bound
`weighted_P5_orbit_projection_energy_le_canonical_T_local_energy`) are NOT attempted
here. No `corrected_T_at_prime_orbit_rest_decomposition`, no Gram representation, no
coercivity theorem, and no `Subexponential`/`hWT`/non-cancellation/orthogonality
hypothesis is introduced.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## Step 1 — energy reconstructed from the zeros -/

/-- **Zero-reconstructed canonical `T` energy** (Step 1 target). Same window
`exp U` and the same self-consistent horizon `canonicalTHorizon U` as
`canonicalTEnergy`, but built from `zeroReconstructedVTkernel` (Round 24) instead of
`VTkernel aT` directly. -/
noncomputable def zeroReconstructedCanonicalTEnergy (U : ℝ) : ℝ :=
  zeroReconstructedVTkernel (Real.exp U) (canonicalTHorizon U)

/-- **Step 1 (`zero_reconstructed_canonical_T_energy_eq_canonicalTEnergy`).** The
energy reconstructed from the zeros is EXACTLY the canonical stabilized `T` energy of
M.45, termwise, at the self-consistent horizon. Composes
`zero_reconstructed_energy_term_eq` (Round 24) with
`canonicalTEnergy_eq_VTkernel_aT_of_ge_horizon` (M.45). -/
theorem zero_reconstructed_canonical_T_energy_eq_canonicalTEnergy (U : ℝ) :
    zeroReconstructedCanonicalTEnergy U = canonicalTEnergy U := by
  unfold zeroReconstructedCanonicalTEnergy zeroReconstructedVTkernel
  rw [canonicalTEnergy_eq_VTkernel_aT_of_ge_horizon U (canonicalTHorizon U) le_rfl]
  unfold VTkernel
  exact Finset.sum_congr rfl
    (fun m _ => Finset.sum_congr rfl (fun n _ => zero_reconstructed_energy_term_eq _ m n))

/-! ## Step 2 — exact grammar-pair partition -/

/-- **Canonical grammar-pair classifier** (Step 2 target): the pair of already-canonical
`Transform6` transitions realized at indices `m` and `n`. No new classifier — this is
exactly the pair `(transformOf, transformOf)` already consumed by
`energy_kernel_class_partition` (Tour 19) once specialized to `K = Transform6 × Transform6`. -/
def canonicalGrammarPairClass (mn : ℕ × ℕ) : Transform6 × Transform6 :=
  (transformOf (p mn.1 % 6) (p (mn.1 + 1) % 6), transformOf (p mn.2 % 6) (p (mn.2 + 1) % 6))

/-- **Zero-reconstructed grammar-pair classifier**, built from `zeroReconstructedRelationOf`
(Round 24) exactly as `canonicalGrammarPairClass` is built from `transformOf`/`p`. -/
noncomputable def zeroReconstructedGrammarPairClass (mn : ℕ × ℕ) : Transform6 × Transform6 :=
  (zeroReconstructedRelationOf mn.1, zeroReconstructedRelationOf mn.2)

/-- The zero-reconstructed relation at a single index is EXACTLY the canonical one,
unconditionally (no `2 ≤ n` hypothesis needed: `zeros_prime_positions_eq_prime_positions`
holds for every `n`). Extracted as a standalone lemma from the corresponding conjunct of
`zero_reconstructed_relations_eq`. -/
theorem zeroReconstructedRelationOf_eq (n : ℕ) :
    zeroReconstructedRelationOf n = transformOf (p n % 6) (p (n + 1) % 6) := by
  unfold zeroReconstructedRelationOf
  rw [zeros_prime_positions_eq_prime_positions, zeros_prime_positions_eq_prime_positions]

/-- **Step 2, pointwise classifier equality
(`zero_reconstructed_pair_classes_eq` specialized).** The zero-reconstructed
grammar-pair classifier coincides EXACTLY, pointwise, with the canonical one. -/
theorem zeroReconstructedGrammarPairClass_eq_canonicalGrammarPairClass (mn : ℕ × ℕ) :
    zeroReconstructedGrammarPairClass mn = canonicalGrammarPairClass mn := by
  unfold zeroReconstructedGrammarPairClass canonicalGrammarPairClass
  rw [zeroReconstructedRelationOf_eq, zeroReconstructedRelationOf_eq]

/-- **Step 2 (`canonicalTEnergy_eq_sum_grammar_pair_classes`).** The canonical
stabilized `T` energy partitions EXACTLY into the sum, over the four-by-four grammar
pair classes, of the class energy — direct instance of `energy_kernel_class_partition`
(Tour 19) at `κ = canonicalGrammarPairClass`. -/
theorem canonicalTEnergy_eq_sum_grammar_pair_classes (U : ℝ) :
    (∑ k : Transform6 × Transform6,
        ∑ mn ∈ (range (canonicalTHorizon U) ×ˢ range (canonicalTHorizon U)).filter
            (fun mn => canonicalGrammarPairClass mn = k),
          energyTerm aT (Real.exp U) mn.1 mn.2)
      = canonicalTEnergy U := by
  rw [canonicalTEnergy_eq_VTkernel_aT_of_ge_horizon U (canonicalTHorizon U) le_rfl]
  exact energy_kernel_class_partition aT (Real.exp U) (canonicalTHorizon U)
    canonicalGrammarPairClass

/-- **Step 2 (`zero_reconstructed_canonical_T_energy_grammar_partition_eq`).** The
zero-reconstructed canonical `T` energy partitions EXACTLY into the sum over the SAME
grammar pair classes (filtered by the zero-reconstructed classifier, pointwise equal to
the canonical one by `zeroReconstructedGrammarPairClass_eq_canonicalGrammarPairClass`)
of the zero-reconstructed class energy. Direct instance of
`zero_reconstructed_energy_partition_eq` (Round 24) at
`κ = canonicalGrammarPairClass`, with the filter predicate rewritten to the
zero-reconstructed classifier. -/
theorem zero_reconstructed_canonical_T_energy_grammar_partition_eq (U : ℝ) :
    (∑ k : Transform6 × Transform6,
        ∑ mn ∈ (range (canonicalTHorizon U) ×ˢ range (canonicalTHorizon U)).filter
            (fun mn => zeroReconstructedGrammarPairClass mn = k),
          zeroReconstructedEnergyTerm (Real.exp U) mn.1 mn.2)
      = zeroReconstructedCanonicalTEnergy U := by
  have hpartition :=
    (zero_reconstructed_energy_partition_eq (Real.exp U) (canonicalTHorizon U)
      canonicalGrammarPairClass).2.2.2.1
  have hfilter : ∀ k : Transform6 × Transform6,
      (range (canonicalTHorizon U) ×ˢ range (canonicalTHorizon U)).filter
          (fun mn => zeroReconstructedGrammarPairClass mn = k)
        = (range (canonicalTHorizon U) ×ˢ range (canonicalTHorizon U)).filter
            (fun mn => canonicalGrammarPairClass mn = k) := by
    intro k
    apply Finset.filter_congr
    intro mn _
    rw [zeroReconstructedGrammarPairClass_eq_canonicalGrammarPairClass]
  rw [Finset.sum_congr rfl (fun k _ => by rw [hfilter k])]
  unfold zeroReconstructedCanonicalTEnergy
  exact hpartition

/-! ## Step 3 — reconstructed transformation-conditioned increment -/

/-- **Step 3 (`zero_reconstructed_transformation_conditioned_increment_decomposition`).**
The Tour 19 transformation-conditioned increment decomposition of `Tmode` transports
verbatim to `zeroReconstructedTmode`, via the exact mode equality
`zero_reconstructed_modes_eq` (Round 24). No new decomposition: this is
`transformation_conditioned_increment_decomposition` composed with two mode-equality
rewrites. -/
theorem zero_reconstructed_transformation_conditioned_increment_decomposition
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ (τ : Transform6) (k : ℤ),
      transformOf (p n % 6) (p (n + 1) % 6) = τ ∧
      zeroReconstructedTmode (n + 1) - zeroReconstructedTmode n =
        (6 * (k : ℝ) + 3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
            - Real.log (p n))
          + ((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
              - (grammarPotentialV2 (p n % 6) : ℝ)) := by
  obtain ⟨τ, k, hτ, heq⟩ := transformation_conditioned_increment_decomposition hn
  refine ⟨τ, k, hτ, ?_⟩
  rw [(zero_reconstructed_modes_eq (n + 1)).1, (zero_reconstructed_modes_eq n).1]
  exact heq

end RhGap
