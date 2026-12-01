/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round26B4GlobalPrimeLawConstructiveAudit

namespace RhGapCriterion

noncomputable section

/-!
# Fixed positive-measure obstruction

A finite, index-independent positive measure gives a useful sign certificate,
but also forces a uniform upper bound. Therefore such a representation cannot
serve as the final model for an unbounded global coefficient sequence.
-/

/-- The cosine kernel is uniformly bounded by two. -/
theorem one_sub_cos_le_two (x : ℝ) : 1 - Real.cos x ≤ 2 := by
  nlinarith [Real.neg_one_le_cos x]

/-- Every finite positive weighted cosine certificate is bounded by twice its total mass. -/
theorem weightedCosineCertificate_le_two_mul_sum
    {ι : Type*} (s : Finset ι) (w θ : ι → ℝ) (n : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    weightedCosineCertificate s w θ n ≤ 2 * Finset.sum s w := by
  unfold weightedCosineCertificate
  calc
    Finset.sum s (fun i => w i * (1 - Real.cos ((n : ℝ) * θ i)))
        ≤ Finset.sum s (fun i => w i * 2) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_left
            (one_sub_cos_le_two ((n : ℝ) * θ i)) (hw i hi)
    _ = 2 * Finset.sum s w := by
          rw [← Finset.sum_mul]
          ring

/-- A fixed finite positive-measure representation is uniformly bounded in the index. -/
theorem fixedPositiveMeasureRepresentation_uniformlyBounded
    {ι : Type*} (s : Finset ι) (w θ : ι → ℝ) (L : ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hrep : ∀ n, L n = weightedCosineCertificate s w θ n) :
    ∀ n, L n ≤ 2 * Finset.sum s w := by
  intro n
  rw [hrep n]
  exact weightedCosineCertificate_le_two_mul_sum s w θ n hw

/-- An explicitly unbounded sequence has no fixed finite positive-measure representation. -/
theorem no_fixedPositiveMeasureRepresentation_of_unbounded
    {ι : Type*} (s : Finset ι) (w θ : ι → ℝ) (L : ℕ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hunbounded : ∀ C : ℝ, ∃ n, C < L n) :
    ¬ (∀ n, L n = weightedCosineCertificate s w θ n) := by
  intro hrep
  obtain ⟨n, hn⟩ := hunbounded (2 * Finset.sum s w)
  have hle := fixedPositiveMeasureRepresentation_uniformlyBounded s w θ L hw hrep n
  exact (not_lt_of_ge hle) hn

end

end RhGapCriterion
