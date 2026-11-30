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
# Contract for P4.4d horizontal Perron-zeta vanishing
-/

open Complex Set Filter
open scoped Topology Interval

noncomputable section

namespace RhGap

namespace P4_4d

example {x σR : ℝ} {N : ℕ}
    (hx : 1 < x) (hσR : 1 < σR) (hN : 1 ≤ N) :
    ∃ CK : ℝ, 0 < CK ∧
      ∀ T : ℝ, 1 ≤ T →
      ∀ σ : ℝ, perronRectangleSigmaL N ≤ σ → σ ≤ σR →
        ‖Perron.f x (σ + T * I)‖ ≤ CK / T ^ 2 ∧
        ‖Perron.f x (σ - T * I)‖ ≤ CK / T ^ 2 :=
  perron_kernel_horizontal_bound hx hσR hN

example {x σR : ℝ} {N : ℕ}
    (hx : 1 < x) (hσR : 1 < σR) (hN : 1 ≤ N) :
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ H : ℝ, 1 ≤ H →
        ∃ T : ℝ,
          H < T ∧ T < H + 1 ∧ PerronRectangleAdmissible x σR N T ∧
          (∀ σ : ℝ, perronRectangleSigmaL N ≤ σ → σ ≤ σR →
            ‖zetaPerronIntegrand x (σ + T * I)‖
              ≤ C0 * (1 + H) ^ (3 / 2 : ℝ) / T ^ 2) ∧
          (∀ σ : ℝ, perronRectangleSigmaL N ≤ σ → σ ≤ σR →
            ‖zetaPerronIntegrand x (σ - T * I)‖
              ≤ C0 * (1 + H) ^ (3 / 2 : ℝ) / T ^ 2) :=
  zetaPerronIntegrand_horizontal_pointwise_bound hx hσR hN

example {F : ℂ → ℂ} {σL σR y B : ℝ}
    (hσ : σL ≤ σR)
    (hB : 0 ≤ B)
    (hF : ∀ σ : ℝ, σL ≤ σ → σ ≤ σR → ‖F (σ + y * I)‖ ≤ B) :
    ‖HIntegral' F σL σR y‖ ≤
      ‖(1 / (2 * Real.pi * I) : ℂ)‖ * ((σR - σL) * B) :=
  horizontal_HIntegral'_norm_le hσ hB hF

example {H T : ℝ} (hH : 1 ≤ H) (hHT : H < T) :
    (1 + H) ^ (3 / 2 : ℝ) / T ^ 2 ≤ 4 / Real.sqrt (1 + H) :=
  rpow_three_halves_div_sq_le_four_inv_sqrt hH hHT

example {x σR : ℝ} {N : ℕ}
    (hx : 1 < x) (hσR : 1 < σR) (hN : 1 ≤ N) :
    ∃ C2 : ℝ, 0 < C2 ∧
      ∀ H : ℝ, 1 ≤ H →
        ∃ T : ℝ,
          H < T ∧ T < H + 1 ∧ PerronRectangleAdmissible x σR N T ∧
          ‖HIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) σR T‖
            ≤ C2 / Real.sqrt (1 + H) ∧
          ‖HIntegral' (zetaPerronIntegrand x) (perronRectangleSigmaL N) σR (-T)‖
            ≤ C2 / Real.sqrt (1 + H) :=
  zetaPerron_horizontal_integrals_sqrt_bound hx hσR hN

example (F : ℂ → ℂ) (σR : ℝ) (N : ℕ) (T : ℝ) :
    RectangleIntegral' F (perronRectangleLowerLeft N T) (perronRectangleUpperRight σR T)
      =
    HIntegral' F (perronRectangleSigmaL N) σR (-T)
      - HIntegral' F (perronRectangleSigmaL N) σR T
      + VIntegral' F σR (-T) T
      - VIntegral' F (perronRectangleSigmaL N) (-T) T :=
  zetaPerron_finite_rectangle_four_boundaries F σR N T

example {x σR : ℝ} {N : ℕ}
    (hx : 1 < x) (hσR : 1 < σR) (hN : 1 ≤ N) :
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
            (perronRectangleSigmaL N) σR (-T n))
        atTop (𝓝 0) :=
  exists_admissible_heights_horizontal_perron_integrals_tendsto_zero hx hσR hN

end P4_4d

end RhGap
