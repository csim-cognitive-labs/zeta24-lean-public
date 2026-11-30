/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaTrivialZeroResidueSeriesP4_5

/-!
# Contract for P4.5 trivial zero residue series
-/

open Complex Set Filter Finset BigOperators
open scoped Topology

noncomputable section

namespace RhGap

example {x : ℝ} (hx : 1 < x) (n : ℕ) :
    trivialZeroResidueTerm x n =
      -Perron.f x (trivialZetaZeroAt n) :=
  trivial_zero_residue_term_eq hx n

example {x : ℝ} (hx : 1 < x) :
    Summable
      (fun n : ℕ =>
        trivialZeroResidueTerm x n) :=
  trivial_zero_residue_series_summable hx

example {x : ℝ} (hx : 1 < x) :
    Tendsto
      (fun N : ℕ =>
        ∑ n ∈ Finset.range N,
          trivialZeroResidueTerm x n)
      atTop
      (𝓝
        (∑' n : ℕ,
          trivialZeroResidueTerm x n)) :=
  trivial_zero_residue_partial_sums_tendsto hx

example {x σR T : ℝ} {N n : ℕ}
    (h : PerronRectangleAdmissible x σR N T) :
    trivialZetaZeroAt n ∈
        zetaPerronTrivialZeroSet σR N T
      ↔
    n < N :=
  trivialZetaZeroAt_mem_rectangle_iff h

example {x σR T : ℝ} {N : ℕ}
    (h : PerronRectangleAdmissible x σR N T) :
    sumResiduesIn
        (zetaPerronIntegrand x)
        (zetaPerronTrivialZeroSet σR N T)
      =
    ∑ n ∈ Finset.range N,
      trivialZeroResidueTerm x n :=
  zetaPerron_trivial_zero_residue_sum_eq_range h

end RhGap
