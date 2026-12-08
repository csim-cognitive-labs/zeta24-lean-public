import Bridge.StepBJ1

/-!
# E514 (BM2) : reprise de `lambdaClass_nonneg_and_abs_le` et rejeu des deux énoncés qui en dépendaient

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E514_LA_LIMITE_LOCALE_REASSEMBLAGE_ET_REPRISES_20261205.md`.
`own_lambdaClass_nonneg_and_abs_le` (retiré en E510, `logs/E510BJ1_retires.txt`) est repris : l'accord d'instance
`DecidableEq (ZMod d)` est traité en prouvant la trichotomie de `quadraticChar` pour une instance arbitraire, puis en
la spécialisant à l'instance de `chiK` (`ZMod.decidableEq d`). Les définitions du paquet externe GRH (Levent Alpöge
avec Claude, Apache 2.0) sont gardées.

`own_sum_allowedLoss_mul_log_le` (énoncé de `Data.sum_allowedLoss_mul_log_le`) n'est pas écrit ici : voir le rapport.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Trichotomie des valeurs de `chiK`, pour l'instance de décidabilité de sa définition. -/
theorem own_chiK_trichotomy (d : ℕ) [Fact d.Prime] (a : ZMod d) :
    chiK d a = 0 ∨ chiK d a = 1 ∨ chiK d a = -1 := by
  have key : ∀ [inst : DecidableEq (ZMod d)] (b : ZMod d),
      (@quadraticChar (ZMod d) _ _ inst : MulChar (ZMod d) ℤ) b = 0 ∨
      (@quadraticChar (ZMod d) _ _ inst : MulChar (ZMod d) ℤ) b = 1 ∨
      (@quadraticChar (ZMod d) _ _ inst : MulChar (ZMod d) ℤ) b = -1 :=
    fun [inst : DecidableEq (ZMod d)] b => quadraticChar_isQuadratic (ZMod d) b
  first
    | exact @key (ZMod.decidableEq d) a
    | (unfold chiK; exact @key (ZMod.decidableEq d) a)
    | (unfold chiK; simp only [quadraticChar_apply, quadraticCharFun]; split_ifs <;> simp)
    | (have h := key (inst := ZMod.decidableEq d) a; convert h using 2)

/-- **BM2-a.** Énoncé de `lambdaClass_nonneg_and_abs_le`, sur Mathlib seul. -/
theorem own_lambdaClass_nonneg_and_abs_le (d : ℕ) [Fact d.Prime] (M ν : ℕ) :
    0 ≤ lambdaClass d M ν ∧ |lambdaClass d M ν| ≤ 2 * ν := by
  have r0 : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) ν :=
    ArithmeticFunction.vonMangoldt.residueClass_nonneg (1 : ZMod M) ν
  have rle : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) ν ≤ ν :=
    (ArithmeticFunction.vonMangoldt.residueClass_le (1 : ZMod M) ν).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg _)))
  have hq := own_chiK_trichotomy d (ν : ZMod d)
  have hL : lambdaClass d M ν =
      ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) ν * (1 - ((chiK d (ν : ZMod d) : ℤ) : ℝ)) :=
    rfl
  have hk : 0 ≤ 1 - ((chiK d (ν : ZMod d) : ℤ) : ℝ) ∧ 1 - ((chiK d (ν : ZMod d) : ℤ) : ℝ) ≤ 2 := by
    rcases hq with h | h | h <;> rw [h] <;> norm_num
  rw [hL]
  have hnn : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) ν *
      (1 - ((chiK d (ν : ZMod d) : ℤ) : ℝ)) := mul_nonneg r0 hk.1
  refine ⟨hnn, ?_⟩
  rw [abs_of_nonneg hnn]
  nlinarith [mul_le_mul_of_nonneg_left hk.2 r0, rle]

/-- **BM2-b1.** Énoncé de `own_abs_primeSum_le`, avec `own_lambdaClass_nonneg_and_abs_le`. -/
theorem own_abs_primeSum_le' {P : Parameters} (D : Data P) (σ : D.Φ) (y : ℝ) :
    |D.primeSum y σ| ≤ |(D.a : ℝ) * (2 * y)| := by
  have key : |D.primeSum y σ| ≤ (Finset.Icc 1 D.a).card • |2 * y| := by
    unfold Data.primeSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ ?_)
    intro ν hν
    have hν1 : 1 ≤ ν := (Finset.mem_Icc.1 hν).1
    exact own_primeSum_term_le _ _ y ν hν1 (own_lambdaClass_nonneg_and_abs_le P.d 1 ν).1
      (le_trans (le_abs_self _) (own_lambdaClass_nonneg_and_abs_le P.d 1 ν).2)
      (own_nominalWeight_nonneg D _)
  have hc : (Finset.Icc 1 D.a).card = D.a := by simp
  rw [hc, nsmul_eq_mul] at key
  calc |D.primeSum y σ| ≤ (D.a : ℝ) * |2 * y| := key
    _ = |(D.a : ℝ) * (2 * y)| := by
      rw [abs_mul (D.a : ℝ) (2 * y), abs_of_nonneg (Nat.cast_nonneg D.a : (0 : ℝ) ≤ (D.a : ℝ))]

theorem own_hasLogUpper_primeSum' {P : Parameters} (D : Data P) (σ : D.Φ) (y : ℝ) {l : ℝ}
    [D.HasLogUpper ((D.a : ℝ) * (2 * y)) l] : D.HasLogUpper (D.primeSum y σ) l :=
  own_mk_upper (le_trans (own_abs_primeSum_le' D σ y) (own_out_upper (D := D)))

/-- **BM2-b2.** Énoncé de `Data.abs_mainHeight_add_remainder_le`, sans entrée externe sur `λ`. -/
theorem own_abs_mainHeight_add_remainder_le' {P : Parameters} (D : Data P) :
    |D.mainHeight| + D.m * |D.remainder| ≤ D.b ^ 2 * D.x ^ 99 := by
  have hc : |chowlaSelbergConst P.d| ≤ P.c := by
    first
      | (unfold Parameters.c
         have h1 : (0 : ℝ) ≤ ((Parameters.exists_isJetConjugate_generator P).choose : ℝ) :=
           Nat.cast_nonneg _
         have h2 : (0 : ℝ) ≤ (P.d : ℝ) := Nat.cast_nonneg _
         have h3 : (0 : ℝ) ≤ (P.N₀ : ℝ) := Nat.cast_nonneg _
         have h4 : 0 ≤ ∑ w ∈ primitiveRoots P.N₀ ℂ,
             |Real.log ‖(Polynomial.cyclotomic P.N₀ ℂ).derivative.eval w‖| :=
           Finset.sum_nonneg fun _ _ => abs_nonneg _
         linarith)
      | grind [Parameters.c, Finset.sum_nonneg]
  have hch : D.HasLogUpper (chowlaSelbergConst P.d) D.logB.log :=
    own_hasLogUpper_of_abs_le (D := D) (F := P.c) hc
  have hps : ∀ {σ : D.Φ} {y l : ℝ} [D.HasLogUpper ((D.a : ℝ) * (2 * y)) l],
      D.HasLogUpper (D.primeSum y σ) l := by
    intro σ y l _
    exact own_hasLogUpper_primeSum' D σ y
  first
    | simpa [Data.mainHeight, Data.dirCost, Data.remainder, Data.mainAsk, Data.jetSize]
        using own_le_of_hasLogBound D
    | (simp only [Data.mainHeight, Data.dirCost, Data.remainder, Data.mainAsk, Data.jetSize]
       exact own_le_of_hasLogBound D)

end RHClosure

assert_avoids RHClosure.own_lambdaClass_nonneg_and_abs_le : lambdaClass_nonneg_and_abs_le
assert_avoids RHClosure.own_abs_primeSum_le' : lambdaClass_nonneg_and_abs_le
assert_avoids RHClosure.own_abs_mainHeight_add_remainder_le' : Data.abs_mainHeight_add_remainder_le lambdaClass_nonneg_and_abs_le star_inequality

#print axioms RHClosure.own_lambdaClass_nonneg_and_abs_le
#print axioms RHClosure.own_abs_primeSum_le'
#print axioms RHClosure.own_abs_mainHeight_add_remainder_le'

audit_external RHClosure.own_lambdaClass_nonneg_and_abs_le
audit_external RHClosure.own_abs_primeSum_le'
audit_external RHClosure.own_abs_mainHeight_add_remainder_le'
