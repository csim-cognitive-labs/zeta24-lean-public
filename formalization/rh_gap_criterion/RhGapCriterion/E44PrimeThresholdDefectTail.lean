/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.E44MirrorPrimeThreshold
import RhGapCriterion.Round26AVReflectedDifferenceClosedForm

/-!
# Prime-threshold events inside the eventual reflected-defect tail

For every true nontrivial zero assumed off the critical line, Round26AV already proves a
cofinite tail of consecutive prime columns carrying a source-sensitive reflected-row defect.
This module adds only the exact indexing bridge needed by the E44 multistage programme:
a genuine prime lying beyond `p N` has a canonical prime rank `j > N`, hence its outgoing
prime column lies inside that already-proved defect tail.

No prime-side mirror compatibility is assumed. In particular this module never uses
`ReflectedChangeFamilyCompatibility`, which Round26AU proves RH-strength once eventual
strictness is available.
-/

noncomputable section

namespace RhGap

/-- Any genuine prime strictly beyond `p N` has a unique canonical nth-prime representation
at a strictly larger rank. -/
theorem exists_prime_rank_gt_of_p_lt_prime
    {N q : ℕ} (hq : Nat.Prime q) (hNq : p N < q) :
    ∃ j : ℕ, N < j ∧ p j = q := by
  let j : ℕ := Nat.count Nat.Prime q
  have hpj : p j = q := Nat.nth_count hq
  refine ⟨j, ?_, hpj⟩
  by_contra hnot
  have hjN : j ≤ N := Nat.le_of_not_gt hnot
  have hp_le : p j ≤ p N := p_strictMono.monotone hjN
  rw [hpj] at hp_le
  exact (not_le_of_gt hNq) hp_le

/-!
The exact cofinite defect tail is already unconditionally proved upstream as
`RhGap.reflectedDefectTail_proved` in `Round26AVReflectedDifferenceClosedForm`.  It is reused
here rather than redeclared; a second declaration of the same name was a duplication defect.
-/

/-- Every sufficiently large genuine prime threshold can be localized to a canonical outgoing
prime column that carries the exact mirror row defect.

The lower bound is given by the canonical prime value `p N`, so this theorem composes directly
with a future E44 threshold theorem that can force its separated prime beyond an arbitrary real
or prime bound. -/
theorem prime_beyond_defect_threshold_has_row_defect
    (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ N : ℕ, ∀ q : ℕ, Nat.Prime q → p N < q →
      ∃ j : ℕ,
        N < j
          ∧ p j = q
          ∧ RowContributionDefect ρ (reflectConjZero ρ) j 0 := by
  obtain ⟨N, htail⟩ := reflectedDefectTail_proved ρ hoff
  refine ⟨N, ?_⟩
  intro q hq hNq
  obtain ⟨j, hNj, hpj⟩ := exists_prime_rank_gt_of_p_lt_prime hq hNq
  exact ⟨j, hNj, hpj, htail j hNj.le⟩

/-- At the localized threshold rank, the row defect is exactly a change of the true reflected
Perron difference across the consecutive prime scales. -/
theorem prime_beyond_defect_threshold_changes_reflected_residue
    (ρ : {z : ℂ // IsNontrivialZetaZero z})
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ N : ℕ, ∀ q : ℕ, Nat.Prime q → p N < q →
      ∃ j : ℕ,
        N < j
          ∧ p j = q
          ∧ reflectedResidueDifference ρ (p (j + 1) : ℝ)
              ≠ reflectedResidueDifference ρ (p j : ℝ) := by
  obtain ⟨N, hN⟩ := prime_beyond_defect_threshold_has_row_defect ρ hoff
  refine ⟨N, ?_⟩
  intro q hq hNq
  obtain ⟨j, hNj, hpj, hdef⟩ := hN q hq hNq
  exact ⟨j, hNj, hpj,
    (rowContributionDefect_iff_reflectedResidueDifference_changes ρ j).mp hdef⟩

end RhGap

#print axioms RhGap.exists_prime_rank_gt_of_p_lt_prime
#print axioms RhGap.reflectedDefectTail_proved
#print axioms RhGap.prime_beyond_defect_threshold_has_row_defect
#print axioms RhGap.prime_beyond_defect_threshold_changes_reflected_residue
