import Bridge.StepAW

/-!
# E504 (AX) : le reste exact à deux échelles, par notre preuve

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E504_LE_RESTE_EXACT_A_DEUX_ECHELLES_PAR_NOTRE_PREUVE_20261204.md`.
Les définitions (`Data`, `Data.remainder`, `Data.primeSum`, `Data.mainAsk`, `Data.tops`, `Data.thick`, `placeOfInt`,
`placeClass`, `primeError`, …), les lemmes de structure sur les places et les tailles, et la méthode sont de Levent
Alpöge avec Claude (paquet externe GRH, Apache 2.0). Leur lemme `Data.remainder_eq` et ses appuis `primeError_eq_sum`,
`re_logDerivMean_one` ne sont pas appelés.
-/

open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm Data

namespace RHClosure

/-- **AX1.** -/
theorem own_remainder_eq {P : Parameters} (D : Data P) :
    D.remainder = D.a * (#D.thick *
      (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁) := by
  have A (ν : ℕ) b : #{τ ∈ D.tops | D.placeOfInt (-ν) * τ ∈ D.thick} * (lambdaClass P.d 1 ν * b) =
      #D.thick * (lambdaClass P.d P.N₀ ν * b) := by
    rw [card_filter, tops, sum_filter, ← (Equiv.divRight (D.placeOfInt (-ν))).sum_comp]
    simp +contextual [← sum_filter, lambdaClass, filter_inter, Unique.eq_default,
      placeClass_of_thick, @eq_comm _ˣ (-1), apply_ite card, div_eq_one, Set.indicator]
  have asks : ∑ τ ∈ D.tops, D.primeSum D.a τ = D.a * (#D.thick * (primeError P.d P.N₀ D.x -
    primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁ + (#D.thick *
    ((D.logX - D.logX₁) / P.N₀.totient) + #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d))) := by
    first
    | (simp [A, @sum_ite D.Φ, filter_not, cast_card_sdiff, sub_mul, own_re_logDerivMean_one P.d,
        ← mul_sum, primeSum, nominalWeight, D.tops.sum_comm,
        own_primeError_eq_sum P.d 1 D.a D.logX₁.exp_pos D.le_of_hasLogBound,
        own_primeError_eq_sum P.d 1 D.a D.logX.exp_pos D.le_of_hasLogBound,
        own_primeError_eq_sum P.d P.N₀ D.a D.logX₁.exp_pos D.le_of_hasLogBound,
        own_primeError_eq_sum P.d P.N₀ D.a D.logX.exp_pos D.le_of_hasLogBound,
        div_ite, sub_ite, apply_ite posPart, ← sum_div]
       field [(HasLogBound.pos D).ne'])
    | (have e1 := own_primeError_eq_sum P.d 1 D.a D.logX₁.exp_pos D.le_of_hasLogBound
       have e2 := own_primeError_eq_sum P.d 1 D.a D.logX.exp_pos D.le_of_hasLogBound
       have e3 := own_primeError_eq_sum P.d P.N₀ D.a D.logX₁.exp_pos D.le_of_hasLogBound
       have e4 := own_primeError_eq_sum P.d P.N₀ D.a D.logX.exp_pos D.le_of_hasLogBound
       have e5 := own_re_logDerivMean_one P.d
       simp [A, @sum_ite D.Φ, filter_not, cast_card_sdiff, sub_mul, e5, ← mul_sum, primeSum,
         nominalWeight, D.tops.sum_comm, e1, e2, e3, e4, div_ite, sub_ite, apply_ite posPart,
         ← sum_div]
       field [(HasLogBound.pos D).ne'])
  have main : #D.tops * D.mainAsk = D.a * (#D.thick * ((D.logX - D.logX₁) / P.N₀.totient) +
      #D.tops * (D.logX₁ - 1 - chowlaSelbergConst P.d)) := by
    simp [mainAsk, nominalWeight, apply_ite, log_div, (HasLogBound.pos D).ne', sum_ite, filter_not,
      cast_card_sdiff, card_infinitePlace_E, show #D.tops = _ by apply card_placeClass_eq]
    field [(HasLogBound.pos D).ne']
  simp [*, remainder]
  ring

example {P : Parameters} (D : Data P) : D.remainder = D.a * (#D.thick *
    (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) + #D.tops * primeError P.d 1 D.x₁) :=
  own_remainder_eq D

end RHClosure

assert_avoids RHClosure.own_remainder_eq : Data.remainder_eq primeError_eq_sum re_logDerivMean_one New.grh riemannHypothesis star_inequality

#print axioms RHClosure.own_remainder_eq

audit_external RHClosure.own_remainder_eq
