import Bridge.StepBI

/-!
# E510 (BJ1) : couche 2 de l'inégalité étoile, la taille et la hauteur par notre dérivation

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E510_LA_LIMITE_LOCALE_COUCHE_2_LES_CINQ_ENTREES_DE_L_INEGALITE_ETOILE_20261205.md`.
Trois énoncés `own_…` ont l'énoncé de `Data.le_of_hasLogBound`, `Data.abs_mainHeight_add_remainder_le`,
`Data.heightPerRow_le` (paquet externe GRH, Levent Alpöge avec Claude, Apache 2.0) et sont démontrés sans les appeler.
Les définitions et les instances de `HasLogBound` sont gardées ; les faits élémentaires sous-jacents (comparaison
des échelles, positivité, Stirling, bornes des sommes premières) sont redémontrés ici.
RETRAIT : `own_lambdaClass_nonneg_and_abs_le` a échoué au second essai et est retiré (voir
`logs/E510BJ1_retires.txt`) ; `own_abs_primeSum_le` appelle donc encore l'original externe
`lambdaClass_nonneg_and_abs_le` (New/Endgame/PrimeError.lean).
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-! ### Le socle : lecture et construction des bornes d'échelle -/

theorem own_out_upper {P : Parameters} {D : Data P} {F l : ℝ} [h : D.HasLogUpper F l] :
    |F| ≤ Real.exp l := by
  first
    | exact h.out
    | simpa using h.out

theorem own_out_lower {P : Parameters} {D : Data P} {F l : ℝ} [h : D.HasLogLower F l] :
    Real.exp l ≤ F := by
  first
    | exact h.out
    | simpa using h.out

theorem own_mk_upper {P : Parameters} {D : Data P} {F l : ℝ} (h : |F| ≤ Real.exp l) :
    D.HasLogUpper F l := by
  first
    | exact ⟨h⟩
    | exact ⟨by simpa using h⟩

/-- **BJ1-1.** Énoncé de `Data.le_of_hasLogBound`. -/
theorem own_le_of_hasLogBound {P : Parameters} (D : Data P) {F G l l' : ℝ}
    [D.HasLogUpper F l] [D.HasLogLower G l']
    (e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale]) :
    F ≤ G := by
  have h1 : |F| ≤ Real.exp l := own_out_upper (D := D)
  have h2 : Real.exp l' ≤ G := own_out_lower (D := D)
  have h3 : Real.exp l < Real.exp l' := Real.exp_lt_exp.2 e
  exact le_trans (le_abs_self F) (le_trans h1 (le_trans h3.le h2))

/-- Énoncé de `Data.nat_le_of_hasLogBound`. -/
theorem own_nat_le_of_hasLogBound {P : Parameters} (D : Data P) {l l' : ℝ} {A B : ℕ}
    [D.HasLogUpper (A : ℝ) l] [D.HasLogLower (B : ℝ) l']
    (e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale]) :
    A ≤ B :=
  (Nat.cast_le (α := ℝ)).1 (own_le_of_hasLogBound D e)

/-- Énoncé de `Data.HasLogBound.pos`. -/
theorem own_hasLogBound_pos {P : Parameters} (D : Data P) {F l : ℝ} [D.HasLogLower F l] : 0 < F :=
  lt_of_lt_of_le (Real.exp_pos l) (own_out_lower (D := D))

/-- Énoncé de `Data.hasLogUpper_of_abs_le`. -/
theorem own_hasLogUpper_of_abs_le {P : Parameters} {D : Data P} {F G l : ℝ} [D.HasLogUpper F l]
    (h : |G| ≤ F) : D.HasLogUpper G l :=
  own_mk_upper (le_trans h (le_trans (le_abs_self F) (own_out_upper (D := D))))

/-! ### Faits élémentaires sur les poids et sur `λ` -/

/-- Énoncé de `Data.nominalWeight_nonneg`. -/
theorem own_nominalWeight_nonneg {P : Parameters} (D : Data P) (σ : D.Φ) : 0 ≤ D.nominalWeight σ := by
  unfold Data.nominalWeight
  refine div_nonneg (Nat.cast_nonneg _) ?_
  split_ifs
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le

/-- Énoncé de `rootDiscr_pos`. -/
theorem own_rootDiscr_pos (K : Type*) [Field K] [NumberField K] : 0 < NumberField.rootDiscr K := by
  first
    | exact Real.rpow_pos_of_pos (by simp [NumberField.discr_ne_zero]) _
    | (rw [NumberField.rootDiscr_def]; exact Real.rpow_pos_of_pos (by simp [NumberField.discr_ne_zero]) _)

/-- Un terme de la somme première : `|L · (y/ν − w)⁺| ≤ |2y|` si `0 ≤ L ≤ 2ν`, `w ≥ 0`, `ν ≥ 1`. -/
theorem own_primeSum_term_le (L w y : ℝ) (ν : ℕ) (hν : 1 ≤ ν) (hL0 : 0 ≤ L) (hL : L ≤ 2 * ν)
    (hw : 0 ≤ w) : |L * posPart (y / ν - w)| ≤ |2 * y| := by
  have hν0 : (0 : ℝ) < ν := Nat.cast_pos.2 hν
  have hνne : (ν : ℝ) ≠ 0 := hν0.ne'
  have hp0 : 0 ≤ posPart (y / ν - w) := posPart_nonneg _
  have hy : y / ν ≤ |y| / ν := by
    first
      | exact div_le_div_of_nonneg_right (le_abs_self y) hν0.le
      | exact (div_le_div_iff_of_pos_right hν0).2 (le_abs_self y)
      | (gcongr; exact le_abs_self y)
      | gcongr
  have hp : posPart (y / ν - w) ≤ |y| / ν := by
    rw [posPart_def]
    exact sup_le (by linarith) (by positivity)
  have h1 : L * posPart (y / ν - w) ≤ 2 * ν * (|y| / ν) :=
    mul_le_mul hL hp hp0 (by positivity)
  have h2 : 2 * (ν : ℝ) * (|y| / ν) = |2 * y| := by
    calc 2 * (ν : ℝ) * (|y| / ν) = 2 * |y| * (ν / ν) := by ring
      _ = 2 * |y| := by rw [div_self hνne, mul_one]
      _ = |2 * y| := by rw [abs_mul, abs_two]
  rw [abs_of_nonneg (mul_nonneg hL0 hp0)]
  linarith

/-- La somme première est bornée par `|a · 2y|` : c'est l'entrée « `λ(ν) ≤ 2ν` » de l'original. -/
theorem own_abs_primeSum_le {P : Parameters} (D : Data P) (σ : D.Φ) (y : ℝ) :
    |D.primeSum y σ| ≤ |(D.a : ℝ) * (2 * y)| := by
  have key : |D.primeSum y σ| ≤ (Finset.Icc 1 D.a).card • |2 * y| := by
    unfold Data.primeSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ ?_)
    intro ν hν
    have hν1 : 1 ≤ ν := (Finset.mem_Icc.1 hν).1
    exact own_primeSum_term_le _ _ y ν hν1 (lambdaClass_nonneg_and_abs_le P.d 1 ν).1
      (le_trans (le_abs_self _) (lambdaClass_nonneg_and_abs_le P.d 1 ν).2)
      (own_nominalWeight_nonneg D _)
  have hc : (Finset.Icc 1 D.a).card = D.a := by simp
  rw [hc, nsmul_eq_mul] at key
  calc |D.primeSum y σ| ≤ (D.a : ℝ) * |2 * y| := key
    _ = |(D.a : ℝ) * (2 * y)| := by
      rw [abs_mul (D.a : ℝ) (2 * y), abs_of_nonneg (Nat.cast_nonneg D.a : (0 : ℝ) ≤ (D.a : ℝ))]

/-- L'instance locale de l'original (`primeSum` hérite de la borne de `a · 2y`). -/
theorem own_hasLogUpper_primeSum {P : Parameters} (D : Data P) (σ : D.Φ) (y : ℝ) {l : ℝ}
    [D.HasLogUpper ((D.a : ℝ) * (2 * y)) l] : D.HasLogUpper (D.primeSum y σ) l :=
  own_mk_upper (le_trans (own_abs_primeSum_le D σ y) (own_out_upper (D := D)))

/-- **BJ1-2.** Énoncé de `Data.abs_mainHeight_add_remainder_le`. -/
theorem own_abs_mainHeight_add_remainder_le {P : Parameters} (D : Data P) :
    |D.mainHeight| + D.m * |D.remainder| ≤ D.b ^ 2 * D.x ^ 99 := by
  -- `|chowlaSelbergConst d| ≤ P.c` : somme de termes positifs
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
  -- `|λ(ν)| ≤ 2ν` borne les demandes `Ask`
  have hps : ∀ {σ : D.Φ} {y l : ℝ} [D.HasLogUpper ((D.a : ℝ) * (2 * y)) l],
      D.HasLogUpper (D.primeSum y σ) l := by
    intro σ y l _
    exact own_hasLogUpper_primeSum D σ y
  first
    | simpa [Data.mainHeight, Data.dirCost, Data.remainder, Data.mainAsk, Data.jetSize]
        using own_le_of_hasLogBound D
    | (simp only [Data.mainHeight, Data.dirCost, Data.remainder, Data.mainAsk, Data.jetSize]
       exact own_le_of_hasLogBound D)
    | (unfold Data.mainHeight Data.dirCost Data.remainder Data.mainAsk Data.jetSize
       exact own_le_of_hasLogBound D)

/-- **BJ1-3.** Énoncé de `Data.heightPerRow_le`. -/
theorem own_heightPerRow_le {P : Parameters} (D : Data P) :
    D.heightPerRow ≤ D.mainHeight - D.m * D.remainder + D.budget := by
  have ha1 : 1 ≤ D.a := own_nat_le_of_hasLogBound D
  have haR : (0 : ℝ) < (D.a : ℝ) := own_hasLogBound_pos D
  have hm : (0 : ℝ) ≤ (D.m : ℝ) := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (#D.tops : ℝ) := Nat.cast_nonneg _
  -- Stirling : log a! ≤ a log a − a + (1 + log a / 2)
  have stir : ∀ n : ℕ, 1 ≤ n →
      Real.log ((n.factorial : ℕ) : ℝ) ≤ n * Real.log n - n + (1 + Real.log n / 2) := by
    intro n hn
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    have S : Real.log (Stirling.stirlingSeq (c + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
      Stirling.log_stirlingSeq'_antitone (Nat.zero_le c)
    have o : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
      rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne'
        (Real.sqrt_pos.2 (by norm_num)).ne', Real.log_exp, Real.log_sqrt (by norm_num)]
    have f := Stirling.log_stirlingSeq_formula (c + 1)
    have hx : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos c)
    have e1 : Real.log (2 * ((c + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((c + 1 : ℕ) : ℝ) :=
      Real.log_mul (by norm_num) hx.ne'
    have e2 : Real.log (((c + 1 : ℕ) : ℝ) / Real.exp 1) = Real.log ((c + 1 : ℕ) : ℝ) - 1 := by
      rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]
    rw [e1, e2] at f
    first
      | linarith
      | nlinarith [S, f, o]
  have hst := stir D.a ha1
  -- positivité des trois quantités qui entrent dans les logarithmes
  have hrd : 0 < D.rootDisc := own_rootDiscr_pos D.E
  have hg : (0 : ℝ) < (D.gProd : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D.gProd)
  have h2π : 0 < 2 * Real.pi := by positivity
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (∑ τ, Real.log (D.nominalWeight τ)) / D.f := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Real.log (D.gProd * D.rootDisc / (2 * Real.pi)) := ⟨_, rfl⟩
  have hjet : D.jetSize D.a =
      Real.log ((D.a.factorial : ℕ) : ℝ) - D.a * Real.log (P.bigOmega D.s / D.gProd) := rfl
  have hmain : D.mainAsk =
      D.a * (Real.log D.a - 1 - chowlaSelbergConst P.d - w) := by
    rw [hw]; rfl
  have hOm : Real.log (P.bigOmega D.s / D.gProd) =
      chowlaSelbergConst P.d + (Real.log (2 * Real.pi) - Real.log D.rootDisc) - Real.log D.gProd := by
    have e : P.bigOmega D.s = Real.exp (chowlaSelbergConst P.d) * (2 * Real.pi / D.rootDisc) := rfl
    rw [e, Real.log_div (mul_pos (Real.exp_pos _) (div_pos h2π hrd)).ne' hg.ne',
      Real.log_mul (Real.exp_pos _).ne' (div_pos h2π hrd).ne', Real.log_exp,
      Real.log_div h2π.ne' hrd.ne']
  have hGe : G = Real.log D.gProd + Real.log D.rootDisc - Real.log (2 * Real.pi) := by
    rw [hG, Real.log_div (mul_pos hg hrd).ne' h2π.ne', Real.log_mul hg.ne' hrd.ne']
  -- l'excès de la taille des relevés sur la divisibilité attendue
  have excess : D.jetSize D.a - D.mainAsk ≤ D.a * (w + G) + (1 + Real.log D.a / 2) := by
    rw [hjet, hmain, hOm, hGe]
    first
      | linarith [hst]
      | nlinarith [hst]
  -- le côté gauche est la cible du niveau
  have hlevel : D.m * (w + G) - (G + 15 / 2 * D.logB) ≤ Real.log D.N := by
    have hN' : D.logLevelTarget ≤ Real.log D.N := D.log_N_mem_window.1
    unfold Data.logLevelTarget at hN'
    rw [hw, hG]
    first
      | linarith [hN']
      | nlinarith [hN']
  -- décomposition exacte de la hauteur par ligne
  have hdecomp : D.heightPerRow = D.mainHeight - D.m * D.remainder +
      #D.tops * (D.m * (D.jetSize D.a - D.mainAsk) - D.a * Real.log D.N) := by
    first
      | (simp only [Data.heightPerRow, Data.mainHeight, Data.remainder, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
         ring)
      | (simp [Data.heightPerRow, Data.mainHeight, Data.remainder]
         ring)
  have s1 := mul_le_mul_of_nonneg_left excess hm
  have s2 := mul_le_mul_of_nonneg_left hlevel haR.le
  have s3 : D.m * (D.jetSize D.a - D.mainAsk) - D.a * Real.log D.N ≤
      D.m * (1 + Real.log D.a / 2) + D.a * (G + 15 / 2 * D.logB) := by
    first
      | linarith [s1, s2]
      | nlinarith [s1, s2]
  have s4 := mul_le_mul_of_nonneg_left s3 ht
  have s5 : (#D.tops : ℝ) * (D.m * (1 + Real.log D.a / 2) + D.a * (G + 15 / 2 * D.logB)) ≤
      D.budget := by
    rw [hG]
    exact own_le_of_hasLogBound D
  rw [hdecomp]
  first
    | linarith [s4, s5]
    | nlinarith [s4, s5]

end RHClosure

assert_avoids RHClosure.own_le_of_hasLogBound : Data.le_of_hasLogBound star_inequality
assert_avoids RHClosure.own_abs_mainHeight_add_remainder_le : Data.abs_mainHeight_add_remainder_le star_inequality
assert_avoids RHClosure.own_heightPerRow_le : Data.heightPerRow_le star_inequality

#print axioms RHClosure.own_le_of_hasLogBound
#print axioms RHClosure.own_abs_mainHeight_add_remainder_le
#print axioms RHClosure.own_heightPerRow_le

audit_external RHClosure.own_le_of_hasLogBound
audit_external RHClosure.own_abs_mainHeight_add_remainder_le
audit_external RHClosure.own_heightPerRow_le
