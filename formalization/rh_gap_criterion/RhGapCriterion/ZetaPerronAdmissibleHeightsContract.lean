/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaPerronAdmissibleHeights

/-!
# Contract tests for P4.3 admissible Perron heights
-/

open Set Complex
open scoped Topology ComplexConjugate

namespace RhGap

example {U T : ℝ} :
    T ∈ nontrivialZetaForbiddenHeightsBelow U ↔
      ∃ ρ ∈ nontrivialZetaZerosByHeightFinset U,
        |ρ.im| = T :=
  mem_nontrivialZetaForbiddenHeightsBelow

example (H : ℝ) :
    ∃ T : ℝ,
      T ∈ Set.Ioo (max H 0) (max H 0 + 1) ∧
      ∀ ρ : ℂ,
        IsNontrivialZetaZero ρ →
        |ρ.im| ≠ T :=
  exists_nontrivial_zero_free_height_between H

example (H : ℝ) :
    ∃ T : ℝ,
      H < T ∧
      0 < T ∧
      ∀ ρ : ℂ,
        IsNontrivialZetaZero ρ →
        |ρ.im| ≠ T :=
  exists_nontrivial_zero_free_height_gt H

example {x : ℝ} (hx : 1 < x) {s : ℂ}
    (hs : meromorphicOrderAt (zetaPerronIntegrand x) s < 0) :
    s = 1 ∨
    s = 0 ∨
    s = -1 ∨
    IsTrivialZetaZero s ∨
    IsNontrivialZetaZero s :=
  zetaPerronIntegrand_pole_classified_global hx hs

example {x σR T : ℝ} {N : ℕ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (hN : 1 ≤ N)
    (hT : 0 < T)
    (hfree :
      ∀ ρ : ℂ,
        IsNontrivialZetaZero ρ →
        |ρ.im| ≠ T) :
    Disjoint
      (RectangleBorder
        (perronRectangleLowerLeft N T)
        (perronRectangleUpperRight σR T))
      {s | meromorphicOrderAt (zetaPerronIntegrand x) s < 0} :=
  perronRectangle_no_boundary_poles_of_zero_free_height hx hσR hN hT hfree

example {x σR T : ℝ} {N : ℕ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (hN : 1 ≤ N)
    (hT : 0 < T)
    (hfree :
      ∀ ρ : ℂ,
        IsNontrivialZetaZero ρ →
        |ρ.im| ≠ T) :
    PerronRectangleAdmissible x σR N T :=
  perronRectangleAdmissible_of_zero_free_height hx hσR hN hT hfree

example {x σR : ℝ} {N : ℕ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (hN : 1 ≤ N)
    (H : ℝ) :
    ∃ T : ℝ,
      max H 0 < T ∧
      T < max H 0 + 1 ∧
      PerronRectangleAdmissible x σR N T :=
  exists_perronRectangleAdmissible_height_between hx hσR hN H

example {x σR : ℝ} {N : ℕ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (hN : 1 ≤ N)
    (H : ℝ) :
    ∃ T : ℝ,
      H < T ∧
      PerronRectangleAdmissible x σR N T :=
  exists_perronRectangleAdmissible_height_gt hx hσR hN H

end RhGap
