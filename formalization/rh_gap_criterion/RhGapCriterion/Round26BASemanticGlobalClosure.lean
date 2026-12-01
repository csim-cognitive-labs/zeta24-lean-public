/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round26BASemanticIntruderChain
import RhGapCriterion.ZeroPrimeIntruderExclusion

noncomputable section
namespace RhGap

theorem independent_passage_law_scheme_forces_bounded_critical_line
    (T : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (law : ∀ (z : ℕ)
      (hfull : z + (1 + 1) ≤ (positiveRepresentatives T).card),
      IndependentPassageRigidity
        (canonicalSemanticStructuralRaccord T z n 1 hfull hn)) :
    ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2 := by
  have hno := independent_passage_law_scheme_excludes_offline T n hn law
  intro ρ hρ
  by_contra hoff
  exact hno ⟨ρ, hρ, hoff⟩

theorem independent_passage_law_scheme_gives_global_critical_line
    (n : ℕ) (hn : 2 ≤ n)
    (law : ∀ (T : ℝ) (z : ℕ)
      (hfull : z + (1 + 1) ≤ (positiveRepresentatives T).card),
      IndependentPassageRigidity
        (canonicalSemanticStructuralRaccord T z n 1 hfull hn)) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 := by
  apply bounded_critical_line_gives_global
  intro T
  exact independent_passage_law_scheme_forces_bounded_critical_line T n hn (law T)

#print axioms RhGap.independent_passage_law_scheme_forces_bounded_critical_line
#print axioms RhGap.independent_passage_law_scheme_gives_global_critical_line

end RhGap
