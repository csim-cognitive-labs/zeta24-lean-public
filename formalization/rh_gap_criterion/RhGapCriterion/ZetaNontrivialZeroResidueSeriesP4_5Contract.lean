/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaNontrivialZeroResidueSeriesP4_5

/-!
# Contract for P4.5 non-trivial zero residue series
-/

open Complex Set Filter Finset BigOperators
open scoped Topology

noncomputable section

namespace RhGap

example {x : ℝ} (hx : 1 < x) :
    Summable
      (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} =>
        nontrivialZeroResidueTerm x ρ) :=
  nontrivial_zero_residue_series_summable hx

example {x : ℝ} (hx : 1 < x) :
    Tendsto
      (fun T : ℝ =>
        ∑ ρ ∈ nontrivialZetaZerosByHeightFinset T,
          -(zetaZeroMultiplicity ρ : ℂ) *
            Perron.f x ρ)
      atTop
      (𝓝
        (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
          nontrivialZeroResidueTerm x ρ)) :=
  nontrivial_zero_residue_series_symmetric_convergent hx

example {x σR T : ℝ} {N : ℕ}
    (h : PerronRectangleAdmissible x σR N T) :
    sumResiduesIn (zetaPerronIntegrand x)
        (zetaPerronNontrivialZeroSet σR N T) =
      ∑ ρ ∈ nontrivialZetaZerosByHeightFinset T,
        -(zetaZeroMultiplicity ρ : ℂ) * Perron.f x ρ :=
  zetaPerron_nontrivial_zero_residue_sum_eq_byHeight h

end RhGap
