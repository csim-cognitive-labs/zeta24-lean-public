/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaHorizontalPerronVanishingP4_4d

/-!
# P4.4 closure: quantitative horizontal Perron control
-/

open Complex Set Filter
open scoped Topology Interval

noncomputable section

namespace RhGap

theorem p4_4_quantitative_horizontal_control_complete
    {x σR : ℝ} {N : ℕ}
    (hx : 1 < x)
    (hσR : 1 < σR)
    (hN : 1 ≤ N) :
    ∃ T : ℕ → ℝ,
      (∀ n : ℕ,
        (n : ℝ) + 1 < T n ∧
        T n < (n : ℝ) + 2 ∧
        PerronRectangleAdmissible x σR N (T n)) ∧
      Tendsto T atTop atTop ∧
      Tendsto
        (fun n =>
          HIntegral'
            (zetaPerronIntegrand x)
            (perronRectangleSigmaL N)
            σR
            (T n))
        atTop
        (𝓝 0) ∧
      Tendsto
        (fun n =>
          HIntegral'
            (zetaPerronIntegrand x)
            (perronRectangleSigmaL N)
            σR
            (-(T n)))
        atTop
        (𝓝 0) :=
  P4_4d.exists_admissible_heights_horizontal_perron_integrals_tendsto_zero
    (x := x) (σR := σR) (N := N) hx hσR hN

end RhGap
