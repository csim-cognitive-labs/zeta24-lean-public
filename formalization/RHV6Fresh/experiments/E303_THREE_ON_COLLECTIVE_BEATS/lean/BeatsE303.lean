/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.ExactSignalArchitecture

/-!
# E303 — battements exacts de trois Tours (module EXPÉRIMENTAL, HORS du graphe de build)

Compilé seul, depuis `formalization/RHV6Fresh` : `lake env lean experiments/E303_THREE_ON_COLLECTIVE_BEATS/lean/BeatsE303.lean`.
N'est importé par aucun module de `RHV6Fresh` ; `DemonstrationChain.lean` n'est pas touché ; le but `:399` n'est pas utilisé.

Signal exact `E_ρ(t) = e^{ρt}/ρ` (`ExactZeroSignal`, `t = log x`, coefficient `1/ρ` conservé, `β` quelconque `> 0`) :

1. `re_mul_conj_eq_pairBeat` : `Re(E₁ Ē₂) = e^{(β₁+β₂)t}/(‖ρ₁‖‖ρ₂‖)·cos((T₂ − T₁)t + θ₁ − θ₂)` (`pairBeat`).
2. `exact_three_interference_normSq` : `‖E₁ + E₂ + E₃‖² = Σ e^{2β_j t}/‖ρ_j‖² + 2(B₁₂ + B₁₃ + B₂₃)` : les seules fréquences
   de `|Q₃|²` sont les différences `T_k − T_j` (battements).
3. `pairBeat_period` : `B₁₂(t + P) = e^{(β₁+β₂)P}·B₁₂(t)`, `P = 2π/(T₂ − T₁)` : période EXACTE en `log x`, facteur de
   croissance qui lit `β₁ + β₂` ; `beat_growth_eq_exp_iff` : facteur `= e^{P}` ⟺ `β₁ + β₂ = 1` (caractérisation, aucune
   contrainte : vraie pour toute paire de signaux, n'impose rien à un vrai zéro).
4. `pairBeat_abs_le` : `|B₁₂| ≤ e^{(β₁+β₂)t}/(‖ρ₁‖‖ρ₂‖)` (constructif ⟺ cos = 1, destructif ⟺ cos = −1).
5. `exactSignal_deriv_re` : `Re(ρ·E(t)) = e^{βt} cos(Tt)` : les extrema de `Re E` (en `t`, donc en `x`) sont aux abscisses
   `Tt = π/2 + kπ`, qui ne dépendent pas de `β` (le `1/ρ` disparaît à la dérivation).
6. Paires conjuguées (correction de l'auteur) : `conjSignal_eval` (`E_ρ̄ = conj E_ρ`), `pair_eval_eq_two_re`
   (`E_ρ + E_ρ̄ = 2 Re E_ρ` : oscillation réelle, le conjugué n'est pas une Tour supplémentaire).
7. Deux échelles d'interférence : `real_pair_product` (`(2Re E₁)(2Re E₂) = 2B₁₂ + 2B⁺₁₂`, différence `T₂ − T₁` et somme
   `T₁ + T₂`), `real_two_pair_energy` (énergie de la superposition de deux paires).

Aucun `sorry`, aucun `admit`, aucun axiome nouveau.
-/

namespace RHV6Fresh.E303

open RHV6Fresh

/-- Terme de battement exact de deux Tours. -/
noncomputable def pairBeat (s₁ s₂ : ExactZeroSignal) (t : ℝ) : ℝ :=
  Real.exp ((s₁.β + s₂.β) * t) / (Real.sqrt (s₁.β ^ 2 + s₁.T ^ 2) * Real.sqrt (s₂.β ^ 2 + s₂.T ^ 2)) *
    Real.cos ((s₂.T - s₁.T) * t + Real.arctan (s₁.T / s₁.β) - Real.arctan (s₂.T / s₂.β))

theorem re_mul_conj_eq_pairBeat (s₁ s₂ : ExactZeroSignal) (hβ₁ : 0 < s₁.β) (hβ₂ : 0 < s₂.β) (t : ℝ) :
    (s₁.eval t * starRingEnd ℂ (s₂.eval t)).re = pairBeat s₁ s₂ t := by
  have hre : (s₁.eval t * starRingEnd ℂ (s₂.eval t)).re = (starRingEnd ℂ (s₁.eval t) * s₂.eval t).re := by
    rw [← Complex.conj_re (starRingEnd ℂ (s₁.eval t) * s₂.eval t), map_mul, Complex.conj_conj, mul_comm]
  rw [hre, conj_mul_exactSignal s₁ s₂ hβ₁ hβ₂, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rfl

/-- **Interférence exacte de trois Tours.** -/
theorem exact_three_interference_normSq (s₁ s₂ s₃ : ExactZeroSignal) (h₁ : 0 < s₁.β) (h₂ : 0 < s₂.β)
    (h₃ : 0 < s₃.β) (t : ℝ) :
    ‖s₁.eval t + s₂.eval t + s₃.eval t‖ ^ 2 =
      Real.exp (2 * s₁.β * t) / (s₁.β ^ 2 + s₁.T ^ 2) + Real.exp (2 * s₂.β * t) / (s₂.β ^ 2 + s₂.T ^ 2) +
        Real.exp (2 * s₃.β * t) / (s₃.β ^ 2 + s₃.T ^ 2) +
        2 * (pairBeat s₁ s₂ t + pairBeat s₁ s₃ t + pairBeat s₂ s₃ t) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_add, add_mul, Complex.add_re,
    exactSignal_normSq s₁ h₁, exactSignal_normSq s₂ h₂, exactSignal_normSq s₃ h₃,
    re_mul_conj_eq_pairBeat s₁ s₂ h₁ h₂, re_mul_conj_eq_pairBeat s₁ s₃ h₁ h₃, re_mul_conj_eq_pairBeat s₂ s₃ h₂ h₃]
  ring

/-- **Période exacte du battement en `log x`** ; le facteur de croissance lit `β₁ + β₂`. -/
theorem pairBeat_period (s₁ s₂ : ExactZeroSignal) (hT : s₁.T ≠ s₂.T) (t : ℝ) :
    pairBeat s₁ s₂ (t + 2 * Real.pi / (s₂.T - s₁.T)) =
      Real.exp ((s₁.β + s₂.β) * (2 * Real.pi / (s₂.T - s₁.T))) * pairBeat s₁ s₂ t := by
  unfold pairBeat
  have hd : s₂.T - s₁.T ≠ 0 := sub_ne_zero.mpr (Ne.symm hT)
  have harg : (s₂.T - s₁.T) * (t + 2 * Real.pi / (s₂.T - s₁.T)) + Real.arctan (s₁.T / s₁.β) -
      Real.arctan (s₂.T / s₂.β) =
      ((s₂.T - s₁.T) * t + Real.arctan (s₁.T / s₁.β) - Real.arctan (s₂.T / s₂.β)) + 2 * Real.pi := by
    field_simp; ring
  rw [harg, Real.cos_add_two_pi, mul_add, Real.exp_add]
  ring

/-- Le facteur de croissance du battement sur une période vaut `e^{P}` (celui de deux Tours ON) ⟺ `β₁ + β₂ = 1`. -/
theorem beat_growth_eq_exp_iff (β₁ β₂ P : ℝ) (hP : P ≠ 0) :
    Real.exp ((β₁ + β₂) * P) = Real.exp P ↔ β₁ + β₂ = 1 := by
  rw [Real.exp_eq_exp]
  constructor
  · intro h
    have : (β₁ + β₂ - 1) * P = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' hP
  · intro h; rw [h, one_mul]

/-- Enveloppe du battement : `|B₁₂| ≤ e^{(β₁+β₂)t}/(‖ρ₁‖‖ρ₂‖)`. -/
theorem pairBeat_abs_le (s₁ s₂ : ExactZeroSignal) (t : ℝ) :
    |pairBeat s₁ s₂ t| ≤
      Real.exp ((s₁.β + s₂.β) * t) / (Real.sqrt (s₁.β ^ 2 + s₁.T ^ 2) * Real.sqrt (s₂.β ^ 2 + s₂.T ^ 2)) := by
  unfold pairBeat
  rw [abs_mul]
  have hA : 0 ≤ Real.exp ((s₁.β + s₂.β) * t) /
      (Real.sqrt (s₁.β ^ 2 + s₁.T ^ 2) * Real.sqrt (s₂.β ^ 2 + s₂.T ^ 2)) := by positivity
  rw [abs_of_nonneg hA]
  exact mul_le_of_le_one_right hA (Real.abs_cos_le_one _)

/-- **Extrema aveugles à `β`** : la dérivée de `E` est `ρE = e^{ρt}`, de partie réelle `e^{βt} cos(Tt)`. -/
theorem exactSignal_deriv_re (s : ExactZeroSignal) (hβ : 0 < s.β) (t : ℝ) :
    (s.ρ * s.eval t).re = Real.exp (s.β * t) * Real.cos (s.T * t) := by
  have hρ : s.ρ ≠ 0 := zeroCoeff_ne_zero hβ
  unfold ExactZeroSignal.eval
  rw [mul_div_cancel₀ _ hρ, Complex.exp_re]
  have h1 : (s.ρ * (t : ℂ)).re = s.β * t := by
    show (zeroCoeff s.β s.T * (t : ℂ)).re = _
    simp [zeroCoeff]
  have h2 : (s.ρ * (t : ℂ)).im = s.T * t := by
    show (zeroCoeff s.β s.T * (t : ℂ)).im = _
    simp [zeroCoeff]
  rw [h1, h2]

/-! ## Paires conjuguées et deux échelles d'interférence (correction de l'auteur, 2026-10-14) -/

/-- Signal du zéro conjugué `ρ̄ = β − iT`. -/
def _root_.RHV6Fresh.ExactZeroSignal.conjSignal (s : ExactZeroSignal) : ExactZeroSignal := ⟨s.β, -s.T⟩

/-- `E_ρ̄(t) = conj(E_ρ(t))` : le conjugué est la rotation opposée, pas une Tour indépendante. -/
theorem conjSignal_eval (s : ExactZeroSignal) (t : ℝ) : s.conjSignal.eval t = starRingEnd ℂ (s.eval t) := by
  unfold ExactZeroSignal.eval ExactZeroSignal.ρ ExactZeroSignal.conjSignal zeroCoeff
  rw [map_div₀, ← Complex.exp_conj]
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- **Paire conjuguée** : `E_ρ + E_ρ̄ = 2 Re E_ρ`, oscillation réelle. -/
theorem pair_eval_eq_two_re (s : ExactZeroSignal) (t : ℝ) :
    s.eval t + s.conjSignal.eval t = ((2 * (s.eval t).re : ℝ) : ℂ) := by
  rw [conjSignal_eval, Complex.add_conj]

/-- Terme de somme de fréquences : `e^{(β₁+β₂)t}/(‖ρ₁‖‖ρ₂‖)·cos((T₁ + T₂)t − θ₁ − θ₂)`. -/
noncomputable def pairSumBeat (s₁ s₂ : ExactZeroSignal) (t : ℝ) : ℝ :=
  Real.exp ((s₁.β + s₂.β) * t) / (Real.sqrt (s₁.β ^ 2 + s₁.T ^ 2) * Real.sqrt (s₂.β ^ 2 + s₂.T ^ 2)) *
    Real.cos ((s₁.T + s₂.T) * t - Real.arctan (s₁.T / s₁.β) - Real.arctan (s₂.T / s₂.β))

/-- **Deux échelles d'interférence** : produit de deux oscillations réelles (paires conjuguées) =
battement lent (différence `T₂ − T₁`) + oscillation rapide (somme `T₁ + T₂`). -/
theorem real_pair_product (s₁ s₂ : ExactZeroSignal) (h₁ : 0 < s₁.β) (h₂ : 0 < s₂.β) (t : ℝ) :
    (2 * (s₁.eval t).re) * (2 * (s₂.eval t).re) = 2 * pairBeat s₁ s₂ t + 2 * pairSumBeat s₁ s₂ t := by
  rw [exactSignal_re s₁ h₁, exactSignal_re s₂ h₂]
  unfold pairBeat pairSumBeat
  have hd : (s₂.T - s₁.T) * t + Real.arctan (s₁.T / s₁.β) - Real.arctan (s₂.T / s₂.β) =
      (s₂.T * t - Real.arctan (s₂.T / s₂.β)) - (s₁.T * t - Real.arctan (s₁.T / s₁.β)) := by ring
  have hs : (s₁.T + s₂.T) * t - Real.arctan (s₁.T / s₁.β) - Real.arctan (s₂.T / s₂.β) =
      (s₁.T * t - Real.arctan (s₁.T / s₁.β)) + (s₂.T * t - Real.arctan (s₂.T / s₂.β)) := by ring
  have he : Real.exp ((s₁.β + s₂.β) * t) = Real.exp (s₁.β * t) * Real.exp (s₂.β * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hd, hs, he]
  generalize s₁.T * t - Real.arctan (s₁.T / s₁.β) = a
  generalize s₂.T * t - Real.arctan (s₂.T / s₂.β) = b
  generalize Real.exp (s₁.β * t) = e₁
  generalize Real.exp (s₂.β * t) = e₂
  generalize Real.sqrt (s₁.β ^ 2 + s₁.T ^ 2) = r₁
  generalize Real.sqrt (s₂.β ^ 2 + s₂.T ^ 2) = r₂
  have key : Real.cos (b - a) + Real.cos (a + b) = 2 * (Real.cos a * Real.cos b) := by
    rw [Real.cos_sub, Real.cos_add]; ring
  linear_combination (-2 * (e₁ * e₂ / (r₁ * r₂))) * key

/-- **Énergie de deux paires** : `(2Re E₁ + 2Re E₂)² = 2‖E₁‖² + 2‖E₂‖² + 2Re(E₁²) + 2Re(E₂²) + 4B₁₂ + 4B⁺₁₂`. -/
theorem real_two_pair_energy (s₁ s₂ : ExactZeroSignal) (h₁ : 0 < s₁.β) (h₂ : 0 < s₂.β) (t : ℝ) :
    (2 * (s₁.eval t).re + 2 * (s₂.eval t).re) ^ 2 =
      (2 * (s₁.eval t).re) ^ 2 + (2 * (s₂.eval t).re) ^ 2 + 4 * pairBeat s₁ s₂ t + 4 * pairSumBeat s₁ s₂ t := by
  have := real_pair_product s₁ s₂ h₁ h₂ t
  nlinarith [this]

end RHV6Fresh.E303

#print axioms RHV6Fresh.E303.exact_three_interference_normSq
#print axioms RHV6Fresh.E303.pairBeat_period
#print axioms RHV6Fresh.E303.beat_growth_eq_exp_iff
#print axioms RHV6Fresh.E303.pairBeat_abs_le
#print axioms RHV6Fresh.E303.exactSignal_deriv_re
#print axioms RHV6Fresh.E303.conjSignal_eval
#print axioms RHV6Fresh.E303.pair_eval_eq_two_re
#print axioms RHV6Fresh.E303.real_pair_product
#print axioms RHV6Fresh.E303.real_two_pair_energy
