/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaRightVerticalTailsP4_5

/-!
# Contract for P4.5 right vertical tails
-/

open Complex Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section

namespace RhGap

example {x σR : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR) :
    Integrable (fun t : ℝ => zetaPerronIntegrand x (σR + t * I)) :=
  integrable_zetaPerronIntegrand_vertical (x := x) (σR := σR) hx hσR

example {x σR T : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR) :
    VerticalIntegral' (zetaPerronIntegrand x) σR =
      rightVerticalLowerTail' (zetaPerronIntegrand x) σR T +
        VIntegral' (zetaPerronIntegrand x) σR (-T) T +
        rightVerticalUpperTail' (zetaPerronIntegrand x) σR T :=
  right_vertical_split_zetaPerron hx hσR

example {x σR : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR) :
    Tendsto
      (fun T : ℝ =>
        rightVerticalLowerTail'
          (zetaPerronIntegrand x)
          σR
          T)
      atTop
      (𝓝 0) :=
  right_vertical_lower_tail_tendsto_zero hx hσR

example {x σR : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR) :
    Tendsto
      (fun T : ℝ =>
        rightVerticalUpperTail'
          (zetaPerronIntegrand x)
          σR
          T)
      atTop
      (𝓝 0) :=
  right_vertical_upper_tail_tendsto_zero hx hσR

example {x σR : ℝ}
    (hx : 1 < x)
    (hσR : 1 < σR) :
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
  right_vertical_tails_tendsto_zero hx hσR

end RhGap
