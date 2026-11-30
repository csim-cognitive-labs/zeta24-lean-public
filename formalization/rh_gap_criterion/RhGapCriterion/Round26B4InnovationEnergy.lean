/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round26B2B3ATCoboundary

/-!
# Tour 26-B4 (M.55) — isolation exacte du résidu non-cobord, verrou réel

Mission M.55 §7–§8. `docs/Strategie_Fondatrice_Recherche_RH.md` §7.2 (as corrected) is the
mathematical authority for the scope of this file.

## What this file proves (unconditional, no `sorry`/`admit`/new axiom)

Genuine, new reduction: `normalizedATWindowEnergy` is bounded, up to an explicitly
subexponential bounded-coboundary correction, by the window energy of the
non-coboundary innovation residual `innovationJ` alone
(`normalizedATWindowEnergy_le_innovation_energy`, `normalizedInnovationWindowEnergy_le_AT`).
This is the exact isolation requested by 26-B3/B4: the coboundary itself can never carry
the growth, since it is uniformly bounded
(`grammarPotentialV2_prime_mem_zero_one`), so ALL possible growth in the `aT`-window energy
must live in `normalizedInnovationWindowEnergy`.

## What this file does NOT prove, and why

`completeGrammarInnovationWindowEnergy_subexponential` (subexponentiality of
`normalizedInnovationWindowEnergy` itself) is NOT attempted as a Lean theorem here, after
genuine analysis (not a refusal on grounds of difficulty, per the mission's own anti-drift
rule 10 in `docs/Strategie_Fondatrice_Recherche_RH.md` §10). Expanding the innovation:

```
innovationJ n = 6 k_n + 3 cross_n − log p_n
```

the lift `k_n` is, up to the bounded residual term `transitionResidueV2 ∈ {0,2,4}` and a
factor of `6`, EXACTLY the real prime gap `g_n` (`k_n = (g_n − transitionResidueV2)/6` from
`gap_transition_residue_exists`). Consequently

```
(innovationJ n)^2 = (g_n − log p_n)^2 + O(g_n) + O(log p_n)
```

up to bounded cross terms (`cross_n ∈ {0,1}`, `transitionResidueV2 ∈ {0,2,4}` are uniformly
bounded and contribute only lower-order corrections). So
`normalizedInnovationWindowEnergy` and `normalizedRWindowEnergy`/`normalizedATWindowEnergy`
control, up to bounded corrections already isolated by this file and by
`Round26ACorrectedBridge.lean`, THE SAME quantity: the weighted second moment of the raw
prime-gap fluctuation `g_n − log p_n` over a dyadic window. This is exactly the object
tracked as `R`/`Λ` since Round 6/8/9/9A of this program (`LEMMA-T-SPECTRAL-RIGIDITY`,
memory `rh_resolution_progression.md`), proved there to be RH-equivalent via
`theta_mellin_subexponential_excludes_right_nontrivial_zeros` (Tour 25, M.53, already
compiled). No unconditional bound on the second moment of prime gaps sharp enough to force
subexponentiality (stronger than what zero-density estimates for `ζ` give, none of which are
formalized in this repository or in Mathlib) is available to close this residual by finite
grammar, coboundary extraction, or scale contraction alone. The coboundary/grammar
machinery of 26-B1–B3 has been applied exhaustively (cycles: `Transform6` is exhaustive and
finite, §6; flux/lift conservation: `path_coboundary_identity_v2` telescopes exactly, no
residual escapes it, §7; order/discrepancy and cross-term control: the only remaining
cross terms are the bounded `cross_n`/`transitionResidueV2`, already folded into
`innovationJ`'s explicit closed form above; scale change: `normalized_scale_energy_contraction_v2`
already transports subexponentiality of the innovation energy to `R`-energy, but supplies no
new information in the reverse, forcing direction). No mechanism escaping this equivalence
was found in this session, consistent with M.54. `GRAMMAR_INNOVATION_ENERGY_SUBEXPONENTIAL_PROVED`
and all downstream Tour 26 flags remain `false`.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## 1. The non-coboundary innovation residual, as a total function -/

/-- **Grammatical potential at index `n`, as a total function** (`φ`, mission §7). Always
in `[0,1]` (`grammarPotentialV2_prime_mem_zero_one`), for every `n` — not only `n ≥ 2`. -/
noncomputable def phiOf (n : ℕ) : ℝ := (grammarPotentialV2 (p n % 6) : ℝ)

theorem phiOf_mem_zero_one (n : ℕ) : (0 : ℝ) ≤ phiOf n ∧ phiOf n ≤ 1 :=
  grammarPotentialV2_prime_mem_zero_one n

/-- **Non-coboundary innovation residual** (mission §7 `completeInnovation`, renamed
`innovationJ` to avoid confusion with `energyTerm`'s existing `innovation` argument name).
Defined for every `n` by subtracting the coboundary from `aT n`; for `n ≥ 2` this equals
EXACTLY the explicit arithmetic form `6k + 3·cross(τ) − log p_n`
(`innovationJ_eq_explicit_form`). -/
noncomputable def innovationJ (n : ℕ) : ℝ := aT n - (phiOf (n + 1) - phiOf n)

theorem aT_eq_innovationJ_add_coboundary (n : ℕ) :
    aT n = innovationJ n + (phiOf (n + 1) - phiOf n) := by
  unfold innovationJ; ring

/-- **`innovationJ` coincides with the explicit closed form for `n ≥ 2`** (mission §7
target: `innovationJ` conserves lift `k`, cross term, `-log p_n`, and the realized
transformation `τ`). Direct corollary of `aT_sub_coboundary_eq_innovation`. -/
theorem innovationJ_eq_explicit_form {n : ℕ} (hn : 2 ≤ n) :
    ∃ (τ : Transform6) (k : ℤ),
      transformOf (p n % 6) (p (n + 1) % 6) = τ ∧
      innovationJ n = 6 * (k : ℝ) + 3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
          - Real.log (p n) := by
  obtain ⟨τ, k, hτ, heq⟩ := aT_sub_coboundary_eq_innovation hn
  exact ⟨τ, k, hτ, by unfold innovationJ phiOf; linarith [heq]⟩

/-! ## 2. Canonical window energies of the innovation residual and the bounded coboundary -/

/-- **Canonical window energy of the non-coboundary innovation residual alone** (mission
§7/§8 target object), using the SAME M.49 Gram window weights as
`normalizedATWindowEnergy`/`normalizedRWindowEnergy` — no new channel. -/
noncomputable def normalizedInnovationWindowEnergy (r U : ℝ) : ℝ :=
  Real.exp (-2 * U) *
    ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j * (innovationJ (j + 1)) ^ 2

/-- **Canonical window energy of the bounded grammatical coboundary alone.** -/
noncomputable def normalizedCoboundaryWindowEnergy (r U : ℝ) : ℝ :=
  Real.exp (-2 * U) *
    ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (phiOf (j + 2) - phiOf (j + 1)) ^ 2

theorem normalizedInnovationWindowEnergy_nonneg {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    0 ≤ normalizedInnovationWindowEnergy r U := by
  unfold normalizedInnovationWindowEnergy
  apply mul_nonneg (Real.exp_pos _).le
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (gramWindowWeight_nonneg hr U j) (sq_nonneg _)

theorem normalizedCoboundaryWindowEnergy_nonneg {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    0 ≤ normalizedCoboundaryWindowEnergy r U := by
  unfold normalizedCoboundaryWindowEnergy
  apply mul_nonneg (Real.exp_pos _).le
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (gramWindowWeight_nonneg hr U j) (sq_nonneg _)

/-- **The bounded coboundary window energy is unconditionally subexponential**, reusing
the same `polynomial_mul_nonpos_rate_subexponential` pattern as
`normalizedRChebyshevCorrectionEnergy_subexponential` — no new subexponentiality
machinery. The coboundary factor is bounded by `2` in absolute value
(`phiOf_mem_zero_one`, `abs_sub_le` on `[0,1]`), so its squared, Gram-weighted, normalized
window energy decays like `exp(-U)`. -/
theorem normalizedCoboundaryWindowEnergy_subexponential {r : ℝ} (hr : 1 ≤ r) :
    Subexponential (fun U => normalizedCoboundaryWindowEnergy r U) := by
  apply polynomial_mul_nonpos_rate_subexponential _ 4 (-1) 0 (by norm_num) (by norm_num)
  intro U hU
  unfold normalizedCoboundaryWindowEnergy
  have hbound : ∀ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (phiOf (j + 2) - phiOf (j + 1)) ^ 2
        ≤ gramWindowWeight r U j * 4 := by
    intro j _
    have h1 := phiOf_mem_zero_one (j + 1)
    have h2 := phiOf_mem_zero_one (j + 2)
    have hsq : (phiOf (j + 2) - phiOf (j + 1)) ^ 2 ≤ 4 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
    exact mul_le_mul_of_nonneg_left hsq (gramWindowWeight_nonneg hr U j)
  have hsum := Finset.sum_le_sum hbound
  have hsum2 : ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j * 4
      = (∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j) * 4 := by
    rw [Finset.sum_mul]
  have hweightsum := gramWindowWeight_sum_le_exp hr U
  have hcomb : ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (phiOf (j + 2) - phiOf (j + 1)) ^ 2 ≤ Real.exp U * 4 := by
    calc ∑ j ∈ Finset.range (canonicalTHorizon U),
        gramWindowWeight r U j * (phiOf (j + 2) - phiOf (j + 1)) ^ 2
        ≤ ∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j * 4 := hsum
      _ = (∑ j ∈ Finset.range (canonicalTHorizon U), gramWindowWeight r U j) * 4 := hsum2
      _ ≤ Real.exp U * 4 := mul_le_mul_of_nonneg_right hweightsum (by norm_num)
  have hexp_nonneg : 0 ≤ Real.exp (-2 * U) := (Real.exp_pos _).le
  have hstep := mul_le_mul_of_nonneg_left hcomb hexp_nonneg
  have heq : Real.exp (-2 * U) * (Real.exp U * 4) = 4 * (1 + U) ^ 0 * Real.exp ((-1) * U) := by
    have h1 : Real.exp (-2 * U) * Real.exp U = Real.exp (-U) := by
      rw [← Real.exp_add]; ring_nf
    rw [pow_zero, mul_one, neg_one_mul]
    calc Real.exp (-2 * U) * (Real.exp U * 4) = (Real.exp (-2 * U) * Real.exp U) * 4 := by ring
      _ = Real.exp (-U) * 4 := by rw [h1]
      _ = 4 * Real.exp (-U) := by ring
  rw [heq] at hstep
  exact hstep

/-! ## 3. Exact isolation: the coboundary alone can never carry `aT`-window growth -/

/-- **`normalizedATWindowEnergy_le_innovation_energy` (mission §7/§8 terminal
isolation).** The `aT`-window energy is bounded by the innovation-residual window energy
plus the (unconditionally subexponential) coboundary window energy, with no cross-term
cancellation assumed. Consequently, ANY growth in `normalizedATWindowEnergy` beyond
subexponential must be carried entirely by `normalizedInnovationWindowEnergy`. -/
theorem normalizedATWindowEnergy_le_innovation_energy {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    normalizedATWindowEnergy r U
      ≤ 2 * normalizedInnovationWindowEnergy r U + 2 * normalizedCoboundaryWindowEnergy r U := by
  unfold normalizedATWindowEnergy normalizedInnovationWindowEnergy
    normalizedCoboundaryWindowEnergy
  have hterm : ∀ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (aT (j + 1)) ^ 2
        ≤ gramWindowWeight r U j
            * (2 * (innovationJ (j + 1)) ^ 2 + 2 * (phiOf (j + 2) - phiOf (j + 1)) ^ 2) := by
    intro j _
    have hcorr : aT (j + 1) = innovationJ (j + 1) + (phiOf (j + 2) - phiOf (j + 1)) :=
      aT_eq_innovationJ_add_coboundary (j + 1)
    have hsq : (aT (j + 1)) ^ 2
        ≤ 2 * (innovationJ (j + 1)) ^ 2 + 2 * (phiOf (j + 2) - phiOf (j + 1)) ^ 2 := by
      rw [hcorr]; exact sq_add_le_two_mul_add_two_mul _ _
    exact mul_le_mul_of_nonneg_left hsq (gramWindowWeight_nonneg hr U j)
  have hsum := Finset.sum_le_sum hterm
  have hsum_eq : ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j
        * (2 * (innovationJ (j + 1)) ^ 2 + 2 * (phiOf (j + 2) - phiOf (j + 1)) ^ 2)
      = 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (innovationJ (j + 1)) ^ 2)
        + 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (phiOf (j + 2) - phiOf (j + 1)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum_eq] at hsum
  have hexp_nonneg : 0 ≤ Real.exp (-2 * U) := (Real.exp_pos _).le
  have hstep := mul_le_mul_of_nonneg_left hsum hexp_nonneg
  calc Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
        gramWindowWeight r U j * (aT (j + 1)) ^ 2
      ≤ Real.exp (-2 * U)
          * (2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
                gramWindowWeight r U j * (innovationJ (j + 1)) ^ 2)
            + 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
                gramWindowWeight r U j * (phiOf (j + 2) - phiOf (j + 1)) ^ 2)) := hstep
    _ = 2 * (Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (innovationJ (j + 1)) ^ 2)
        + 2 * (Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (phiOf (j + 2) - phiOf (j + 1)) ^ 2) := by ring

/-- **Converse bound (no cross-term cancellation assumed), completing the exact
equivalence up to bounded correction.** -/
theorem normalizedInnovationWindowEnergy_le_AT {r : ℝ} (hr : 1 ≤ r) (U : ℝ) :
    normalizedInnovationWindowEnergy r U
      ≤ 2 * normalizedATWindowEnergy r U + 2 * normalizedCoboundaryWindowEnergy r U := by
  unfold normalizedATWindowEnergy normalizedInnovationWindowEnergy
    normalizedCoboundaryWindowEnergy
  have hterm : ∀ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j * (innovationJ (j + 1)) ^ 2
        ≤ gramWindowWeight r U j
            * (2 * (aT (j + 1)) ^ 2 + 2 * (phiOf (j + 2) - phiOf (j + 1)) ^ 2) := by
    intro j _
    have hcorr : aT (j + 1) = innovationJ (j + 1) + (phiOf (j + 2) - phiOf (j + 1)) :=
      aT_eq_innovationJ_add_coboundary (j + 1)
    have hJ : innovationJ (j + 1) = aT (j + 1) + (-(phiOf (j + 2) - phiOf (j + 1))) := by
      linarith [hcorr]
    have hsq : (innovationJ (j + 1)) ^ 2
        ≤ 2 * (aT (j + 1)) ^ 2 + 2 * (phiOf (j + 2) - phiOf (j + 1)) ^ 2 := by
      rw [hJ]
      have := sq_add_le_two_mul_add_two_mul (aT (j + 1)) (-(phiOf (j + 2) - phiOf (j + 1)))
      nlinarith [this]
    exact mul_le_mul_of_nonneg_left hsq (gramWindowWeight_nonneg hr U j)
  have hsum := Finset.sum_le_sum hterm
  have hsum_eq : ∑ j ∈ Finset.range (canonicalTHorizon U),
      gramWindowWeight r U j
        * (2 * (aT (j + 1)) ^ 2 + 2 * (phiOf (j + 2) - phiOf (j + 1)) ^ 2)
      = 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (aT (j + 1)) ^ 2)
        + 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (phiOf (j + 2) - phiOf (j + 1)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum_eq] at hsum
  have hexp_nonneg : 0 ≤ Real.exp (-2 * U) := (Real.exp_pos _).le
  have hstep := mul_le_mul_of_nonneg_left hsum hexp_nonneg
  calc Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
        gramWindowWeight r U j * (innovationJ (j + 1)) ^ 2
      ≤ Real.exp (-2 * U)
          * (2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
                gramWindowWeight r U j * (aT (j + 1)) ^ 2)
            + 2 * (∑ j ∈ Finset.range (canonicalTHorizon U),
                gramWindowWeight r U j * (phiOf (j + 2) - phiOf (j + 1)) ^ 2)) := hstep
    _ = 2 * (Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (aT (j + 1)) ^ 2)
        + 2 * (Real.exp (-2 * U) * ∑ j ∈ Finset.range (canonicalTHorizon U),
              gramWindowWeight r U j * (phiOf (j + 2) - phiOf (j + 1)) ^ 2) := by ring

end RhGap

#print axioms RhGap.phiOf_mem_zero_one
#print axioms RhGap.aT_eq_innovationJ_add_coboundary
#print axioms RhGap.innovationJ_eq_explicit_form
#print axioms RhGap.normalizedInnovationWindowEnergy_nonneg
#print axioms RhGap.normalizedCoboundaryWindowEnergy_nonneg
#print axioms RhGap.normalizedCoboundaryWindowEnergy_subexponential
#print axioms RhGap.normalizedATWindowEnergy_le_innovation_energy
#print axioms RhGap.normalizedInnovationWindowEnergy_le_AT
