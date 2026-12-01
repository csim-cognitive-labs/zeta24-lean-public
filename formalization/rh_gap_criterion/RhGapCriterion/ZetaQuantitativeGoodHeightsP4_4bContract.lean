/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaQuantitativeGoodHeightsP4_4b

/-!
# Contract for P4.4b quantitative good heights
-/

open Complex Set Finset
open scoped Topology ComplexConjugate

noncomputable section

namespace RhGap

namespace P4_4b

example (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 1 ≤ R →
        Complex.Hadamard.divisorMassClosedBall₀ Complex.riemannXi R
          ≤ C * (1 + R) ^ (1 + ε) :=
  riemannXi_divisorMassClosedBall₀_le_order_one_plus ε hε

example (R : ℝ) (hR : 1 ≤ R) :
    ((RhGap.nontrivialZetaZerosByHeightFinset R).card : ℝ)
      ≤ Complex.Hadamard.divisorMassClosedBall₀ Complex.riemannXi (R + 1) :=
  nontrivialZetaZerosByHeightFinset_card_le_riemannXi_divisorMassClosedBall₀ R hR

example (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 1 ≤ R →
        ((RhGap.nontrivialZetaZerosByHeightFinset R).card : ℝ)
          ≤ C * (1 + R) ^ (1 + ε) :=
  nontrivialZetaZerosByHeightFinset_card_le_order_one_plus ε hε

example (s : Finset ℝ) (H : ℝ) :
    ∃ T : ℝ,
      H < T ∧
      T < H + 1 ∧
      ∀ x : ℝ, x ∈ s →
        1 / (4 * ((s.card : ℝ) + 1)) ≤ |T - x| :=
  exists_point_Ioo_separated_from_finset s H

example (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ H : ℝ, 1 ≤ H →
        ∃ T : ℝ,
          H < T ∧
          T < H + 1 ∧
          ∀ ρ : ℂ,
            RhGap.IsNontrivialZetaZero ρ →
            1 / (C * (1 + H) ^ (1 + ε))
              ≤ |T - (|ρ.im|)| :=
  exists_quantitative_good_height_between ε hε

example {x σR : ℝ} {N : ℕ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (hN : 1 ≤ N)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ H : ℝ, 1 ≤ H →
        ∃ T : ℝ,
          H < T ∧
          T < H + 1 ∧
          RhGap.PerronRectangleAdmissible x σR N T ∧
          ∀ ρ : ℂ,
            RhGap.IsNontrivialZetaZero ρ →
            1 / (C * (1 + H) ^ (1 + ε))
              ≤ |T - (|ρ.im|)| :=
  exists_quantitative_perronRectangleAdmissible_height_between hx hσR hN ε hε

end P4_4b

end RhGap
