/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaSmoothedExplicitFormulaP4_6

/-!
# P4.6 contract checks
-/

open Complex Filter Finset BigOperators
open scoped Topology

noncomputable section

namespace RhGap

example
    {x σR : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    {N : ℕ}
    (hN : 1 ≤ N) :
    smoothedVonMangoldtSum x
      =
    (x : ℂ) / 2
      + (-logDeriv riemannZeta 0)
      + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
      + (∑ n ∈ Finset.range N,
          trivialZeroResidueTerm x n)
      + (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
          nontrivialZeroResidueTerm x ρ)
      + VerticalIntegral'
          (zetaPerronIntegrand x)
          (perronRectangleSigmaL N) :=
  smoothedVonMangoldtSum_eq_fixed_left_boundary_limit hx hσR hN

example
    {x : ℝ}
    (hx : 1 < x) :
    smoothedVonMangoldtSum x
      =
    (x : ℂ) / 2
      + (-logDeriv riemannZeta 0)
      + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
      + (∑' n : ℕ,
          trivialZeroResidueTerm x n)
      + (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
          nontrivialZeroResidueTerm x ρ) :=
  smoothed_riemann_explicit_formula hx

example
    {x σR : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    {N : ℕ}
    (hN : 1 ≤ N) :
    ∃ T : ℕ → ℝ,
      (∀ n : ℕ,
        (n : ℝ) + 1 < T n ∧
        T n < (n : ℝ) + 2 ∧
        PerronRectangleAdmissible x σR N (T n)) ∧
      Tendsto T atTop atTop ∧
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
  exists_admissible_heights_all_boundary_limits_with_tendsto hx hσR hN

end RhGap
