/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaP4_5Closure

/-!
# Contract for P4.5 closure
-/

open Complex Set Filter Finset BigOperators
open scoped Topology

noncomputable section

namespace RhGap

example {x σR : ℝ} (hx : 1 < x) (hσR : 1 < σR) :
    Tendsto
      (fun T : ℝ =>
        rightVerticalLowerTail'
          (zetaPerronIntegrand x)
          σR
          T)
      atTop
      (𝓝 0) ∧
    Tendsto
      (fun T : ℝ =>
        rightVerticalUpperTail'
          (zetaPerronIntegrand x)
          σR
          T)
      atTop
      (𝓝 0) :=
  (p4_5_boundary_and_zero_series_complete hx hσR).1

example {x σR : ℝ} (hx : 1 < x) (hσR : 1 < σR) :
    Tendsto
      (fun N : ℕ =>
        VerticalIntegral'
          (zetaPerronIntegrand x)
          (perronRectangleSigmaL (N + 1)))
      atTop
      (𝓝 0) :=
  (p4_5_boundary_and_zero_series_complete hx hσR).2.1

example {x σR : ℝ} (hx : 1 < x) (hσR : 1 < σR) :
    Summable (fun n : ℕ => trivialZeroResidueTerm x n) :=
  (p4_5_boundary_and_zero_series_complete hx hσR).2.2.1

example {x σR : ℝ} (hx : 1 < x) (hσR : 1 < σR) :
    Summable
      (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} =>
        nontrivialZeroResidueTerm x ρ) :=
  (p4_5_boundary_and_zero_series_complete hx hσR).2.2.2.1

example {x σR : ℝ} (hx : 1 < x) (hσR : 1 < σR) :
    Tendsto
      (fun T : ℝ =>
        ∑ ρ ∈ nontrivialZetaZerosByHeightFinset T,
          -(zetaZeroMultiplicity ρ : ℂ) *
            Perron.f x ρ)
      atTop
      (𝓝
        (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
          nontrivialZeroResidueTerm x ρ)) :=
  (p4_5_boundary_and_zero_series_complete hx hσR).2.2.2.2.1

example {x σR : ℝ} (hx : 1 < x) (hσR : 1 < σR)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ T : ℕ → ℝ,
      (∀ n, PerronRectangleAdmissible x σR N (T n)) ∧
      Tendsto
        (fun n =>
          HIntegral' (zetaPerronIntegrand x)
            (perronRectangleSigmaL N) σR (T n))
        atTop (𝓝 0) ∧
      Tendsto
        (fun n =>
          HIntegral' (zetaPerronIntegrand x)
            (perronRectangleSigmaL N) σR (-(T n)))
        atTop (𝓝 0) ∧
      Tendsto
        (fun n =>
          VIntegral' (zetaPerronIntegrand x)
            (perronRectangleSigmaL N) (-(T n)) (T n))
        atTop
        (𝓝
          (VerticalIntegral'
            (zetaPerronIntegrand x)
            (perronRectangleSigmaL N))) :=
  (p4_5_boundary_and_zero_series_complete hx hσR).2.2.2.2.2 hN

end RhGap
