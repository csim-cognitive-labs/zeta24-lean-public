/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaZeroCountingCrude

/-!
# P4.1 contract tests

These examples consume the public P4.1 theorems with their intended signatures.
They intentionally introduce no RH, simplicity, convergence, Perron-height, P4.2,
P4.3, P4.4, P4.5, P4.6, P5, or global-gate hypothesis.
-/

open Complex

example :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 2 ≤ T →
      |riemannZeta.N T| ≤ A * T ^ (3/2 : ℝ) :=
  Backlund.zetaCounting_crude_majorant

example :
    ∃ A : ℝ, 0 < A := by
  obtain ⟨A, hApos, _hA⟩ := Backlund.zetaCounting_crude_majorant
  exact ⟨A, hApos⟩

example (T : ℝ) (hT : 2 ≤ T) :
    ∃ A : ℝ, 0 < A ∧ |riemannZeta.N T| ≤ A * T ^ (3/2 : ℝ) := by
  obtain ⟨A, hApos, hA⟩ := Backlund.zetaCounting_crude_majorant
  exact ⟨A, hApos, hA T hT⟩

example {ρ : ℂ} (hzero : riemannZeta ρ = 0) (him : 0 < ρ.im) :
    0 ≤ ρ.re ∧ ρ.re ≤ 1 :=
  zeta_zero_re_mem_of_im_pos hzero him

example {ρ : ℂ} (hzero : riemannZeta ρ = 0) (him : 0 < ρ.im) :
    0 ≤ ρ.re :=
  (zeta_zero_re_mem_of_im_pos hzero him).1

example {ρ : ℂ} (hzero : riemannZeta ρ = 0) (him : 0 < ρ.im) :
    ρ.re ≤ 1 :=
  (zeta_zero_re_mem_of_im_pos hzero him).2

example {ρ : ℂ} (hzero : riemannZeta ρ = 0) (him : 0 < ρ.im) :
    0 ≤ ρ.re ∧ ρ.re ≤ 1 := by
  exact zeta_zero_re_mem_of_im_pos hzero him

