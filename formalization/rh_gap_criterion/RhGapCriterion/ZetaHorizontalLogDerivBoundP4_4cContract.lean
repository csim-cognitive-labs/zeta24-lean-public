/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaHorizontalLogDerivBoundP4_4c

/-!
# Contract for P4.4c horizontal zeta logarithmic-derivative bounds
-/

open Complex Set Finset BigOperators
open scoped Topology ComplexConjugate

noncomputable section

namespace RhGap

namespace P4_4c

example {α : Type*} [DecidableEq α] (θ : ℝ) (hθ : 0 < θ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (S : Finset α) (a : α → ℝ) (H : ℝ),
        ∃ T : ℝ,
          H < T ∧ T < H + 1 ∧
          (∀ p ∈ S, 1 / (K * ((S.card : ℝ) + 1) ^ (1 + θ)) ≤ |T - (|a p|)|) ∧
          ∑ p ∈ S, 1 / |T - (|a p|)| ≤ K * ((S.card : ℝ) + 1) ^ (1 + θ) :=
  exists_height_with_separation_and_inverse_sum_bound θ hθ

example {S : Finset XiDivisorIndex} {σ τ T : ℝ}
    (hτ : |τ| = T)
    (hsep : ∀ p ∈ S,
      0 < |T - (|(Complex.Hadamard.divisorZeroIndex₀_val p).im|)|) :
    ‖∑ p ∈ S, xiHadamardTerm (σ + τ * Complex.I) p‖ ≤
      (∑ p ∈ S,
        1 / |T - (|(Complex.Hadamard.divisorZeroIndex₀_val p).im|)|) +
        ((S.card : ℝ) + xiDivisorZ₂) :=
  hadamard_near_sum_norm_le hτ hsep

example {S : Finset XiDivisorIndex} {z : ℂ} {Q : ℝ}
    (hQ_nonneg : 0 ≤ Q) (hzQ : ‖z‖ ≤ Q)
    (hfar : ∀ p : XiDivisorIndex, p ∉ S →
      2 * Q ≤ ‖Complex.Hadamard.divisorZeroIndex₀_val p‖) :
    ‖∑' p : {p : XiDivisorIndex // p ∉ S}, xiHadamardTerm z p.1‖ ≤
      2 * Q * xiDivisorZ₂ :=
  hadamard_far_tsum_norm_le hQ_nonneg hzQ hfar

example {A K AQ H ε θ η Bsel Q polyNorm : ℝ} {S : Finset XiDivisorIndex}
    (hH : 1 ≤ H) (hε0 : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hη0 : 0 ≤ η)
    (hA1 : 1 ≤ A) (hK0 : 0 ≤ K) (hAQ0 : 0 ≤ AQ) (hpoly0 : 0 ≤ polyNorm)
    (hcard : ((S.card : ℝ) + 1) ≤ A * (1 + H) ^ (1 + ε))
    (hBsel : Bsel ≤ K * ((S.card : ℝ) + 1) ^ (1 + θ))
    (hQ : Q ≤ AQ * (1 + H))
    (hexp_sel : (1 + ε) * (1 + θ) ≤ 1 + η)
    (hraw :
      ‖logDeriv Complex.riemannXi z‖ ≤
        polyNorm + (Bsel + ((S.card : ℝ) + xiDivisorZ₂)) + 2 * Q * xiDivisorZ₂) :
    ‖logDeriv Complex.riemannXi z‖ ≤
      (polyNorm + (K * A ^ (1 + θ) + (A + xiDivisorZ₂)) +
          2 * AQ * xiDivisorZ₂ + 1) * (1 + H) ^ (1 + η) :=
  xi_logDeriv_horizontal_absorption hH hε0 hθ0 hη0 hA1 hK0 hAQ0 hpoly0
    hcard hBsel hQ hexp_sel hraw

example {σL σR : ℝ} (hσLR : σL ≤ σR)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ Cξ : ℝ, 0 < Cξ ∧
      ∀ H : ℝ, 1 ≤ H →
        ∃ T : ℝ,
          H < T ∧ T < H + 1 ∧
          (∀ ρ : ℂ, RhGap.IsNontrivialZetaZero ρ → |ρ.im| ≠ T) ∧
          (∀ σ : ℝ, σL ≤ σ → σ ≤ σR →
            ‖logDeriv Complex.riemannXi (σ + T * Complex.I)‖
              ≤ Cξ * (1 + H) ^ (1 + η)) ∧
          (∀ σ : ℝ, σL ≤ σ → σ ≤ σR →
            ‖logDeriv Complex.riemannXi (σ - T * Complex.I)‖
              ≤ Cξ * (1 + H) ^ (1 + η)) :=
  xi_horizontal_logDeriv_bound_from_quantitative_hadamard hσLR η hη0 hη1

example {N : ℕ} (hN : 1 ≤ N) {σR δ : ℝ} (hδ : 0 < δ) :
    ∃ CΓ : ℝ, 0 < CΓ ∧
      ∀ H : ℝ, 1 ≤ H → ∀ T : ℝ, H < T → T < H + 1 →
      ∀ τ : ℝ, |τ| = T →
      ∀ σ : ℝ, perronRectangleSigmaL N ≤ σ → σ ≤ σR →
        ‖Complex.digamma (((σ + τ * Complex.I : ℂ) / 2) + 1)‖
          ≤ CΓ * (1 + H) ^ δ :=
  exists_horizontal_digamma_rpow_bound hN hδ

example {x σR : ℝ} {N : ℕ}
    (hx : 1 < x) (hσR : 1 < σR) (hN : 1 ≤ N)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ H : ℝ, 1 ≤ H →
        ∃ T : ℝ,
          H < T ∧
          T < H + 1 ∧
          RhGap.PerronRectangleAdmissible x σR N T ∧
          (∀ σ : ℝ, RhGap.perronRectangleSigmaL N ≤ σ → σ ≤ σR →
            ‖-deriv riemannZeta (σ + T * Complex.I) /
                riemannZeta (σ + T * Complex.I)‖
              ≤ C * (1 + H) ^ (1 + η)) ∧
          (∀ σ : ℝ, RhGap.perronRectangleSigmaL N ≤ σ → σ ≤ σR →
            ‖-deriv riemannZeta (σ - T * Complex.I) /
                riemannZeta (σ - T * Complex.I)‖
              ≤ C * (1 + H) ^ (1 + η)) :=
  exists_perron_height_with_horizontal_negLogDeriv_bound hx hσR hN η hη0 hη1

end P4_4c

end RhGap
