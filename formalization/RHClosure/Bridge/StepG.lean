import Bridge.StepF
import RHV6Fresh.Terminal.ClosureRoutes
import RHV6Fresh.Terminal.RemainderExponent
import RHV6Fresh.Terminal.RawMeetingRemainder

/-!
# E485 : du plafond du reste lissé au plafond du reste brut, et collision aux rencontres

G1 est de nous et élémentaire : un plafond `‖A(x)‖ ≤ C·x^θ` du reste lissé donne un plafond
`|ψ(N) − N| ≤ C'·N^{(1+θ)/2}` du reste brut aux entiers (sommation de Cesàro inversée : le reste brut
varie d'au plus une unité par entier, donc une moyenne sur une fenêtre de longueur `N^{(1+θ)/2}` le
contrôle). G2 à G4 appellent le théorème externe `riemannHypothesis` d'Alpöge avec Claude, à travers
`own_ceiling` (StepF). G4 ne couvre que les porteurs OFF dont le miroir est à droite de `3/4`.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Somme partielle des restes bruts. -/
noncomputable def rawPartialSum (M : ℕ) : ℝ := ∑ k ∈ Finset.range M, RHV6Fresh.psiRemainder k

theorem rawPartialSum_succ (M : ℕ) :
    rawPartialSum (M + 1) = rawPartialSum M + RHV6Fresh.psiRemainder M := by
  unfold rawPartialSum
  rw [Finset.sum_range_succ]

theorem psiRemainder_zero' : RHV6Fresh.psiRemainder 0 = 0 := by
  simp [RHV6Fresh.psiRemainder, RHV6Fresh.massA]

theorem rawPartialSum_small {M : ℕ} (hM : M < 2) : rawPartialSum M = 0 := by
  interval_cases M
  · simp [rawPartialSum]
  · rw [show (1 : ℕ) = 0 + 1 from rfl, rawPartialSum_succ]
    simp [rawPartialSum, psiRemainder_zero']

/-! ## L1 : le reste brut descend d'au plus une unité par entier -/

theorem psiRemainder_succ_ge (N : ℕ) :
    RHV6Fresh.psiRemainder N - 1 ≤ RHV6Fresh.psiRemainder (N + 1) := by
  have h := RHV6Fresh.psiRemainder_succ N
  have hv : 0 ≤ ArithmeticFunction.vonMangoldt (N + 1) := ArithmeticFunction.vonMangoldt_nonneg
  linarith

theorem psiRemainder_add_ge (N j : ℕ) :
    RHV6Fresh.psiRemainder N - (j : ℝ) ≤ RHV6Fresh.psiRemainder (N + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := psiRemainder_succ_ge (N + j)
    show _ ≤ RHV6Fresh.psiRemainder (N + j + 1)
    push_cast
    linarith

theorem psiRemainder_sub_le (N j : ℕ) (hj : j ≤ N) :
    RHV6Fresh.psiRemainder (N - j) ≤ RHV6Fresh.psiRemainder N + (j : ℝ) := by
  have h := psiRemainder_add_ge (N - j) j
  rw [Nat.sub_add_cancel hj] at h
  linarith

/-! ## L3 et L4 : sommes sur une fenêtre -/

theorem sum_up (N h : ℕ) :
    (h : ℝ) * RHV6Fresh.psiRemainder N - (h : ℝ) * h / 2 ≤
      rawPartialSum (N + h) - rawPartialSum N := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e := rawPartialSum_succ (N + h)
    have g := psiRemainder_add_ge N h
    rw [← add_assoc, e]
    push_cast
    nlinarith [ih, g]

theorem sum_down (N h : ℕ) (hh : h ≤ N + 1) :
    rawPartialSum (N + 1) - rawPartialSum (N + 1 - h) ≤
      (h : ℝ) * RHV6Fresh.psiRemainder N + (h : ℝ) * h / 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have ih' := ih (by omega)
    have hjN : h ≤ N := by omega
    have e1 : rawPartialSum (N + 1 - h) =
        rawPartialSum (N - h) + RHV6Fresh.psiRemainder (N - h) := by
      rw [show N + 1 - h = (N - h) + 1 by omega]
      exact rawPartialSum_succ _
    have e2 : N + 1 - (h + 1) = N - h := by omega
    have g := psiRemainder_sub_le N h hjN
    rw [e2]
    push_cast
    nlinarith [ih', e1, g]

/-! ## L2 : somme partielle contrôlée par le reste lissé -/

theorem rawPartialSum_abs_le {θ C : ℝ} (hθ : 0 ≤ θ) (hC : 0 ≤ C)
    (h : ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ θ) {M : ℕ} (hM : 2 ≤ M) :
    |rawPartialSum M| ≤ (C + 1 / 2 + RHV6Fresh.backgroundConstant) * (M : ℝ) ^ (1 + θ) := by
  have hbg := RHV6Fresh.backgroundConstant_nonneg
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hMpos : (0 : ℝ) < M := by linarith
  have hid := RHV6Fresh.natMul_smoothedVonMangoldtSum_eq M
  have hz : (((RHV6Fresh.rawCumulative M - (M : ℝ) ^ 2 / 2 : ℝ)) : ℂ) =
      ((M : ℝ) : ℂ) * (RHV6Fresh.smoothedRemainder (M : ℝ) +
        (smoothedZeroBackground (M : ℝ) - ((M : ℝ) : ℂ) / 2)) := by
    unfold RHV6Fresh.smoothedRemainder
    push_cast
    linear_combination (-1 : ℂ) * hid
  have hB := RHV6Fresh.norm_background_sub_half_le hM1
  have hnorm : |RHV6Fresh.rawCumulative M - (M : ℝ) ^ 2 / 2| ≤
      (M : ℝ) * (‖RHV6Fresh.smoothedRemainder (M : ℝ)‖ + RHV6Fresh.backgroundConstant) := by
    have h1 := congrArg norm hz
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    rw [abs_of_pos hMpos] at h1
    rw [h1]
    have h2 := norm_add_le (RHV6Fresh.smoothedRemainder (M : ℝ))
      (smoothedZeroBackground (M : ℝ) - ((M : ℝ) : ℂ) / 2)
    exact mul_le_mul_of_nonneg_left (by linarith) hMpos.le
  have hS : rawPartialSum M = (RHV6Fresh.rawCumulative M - (M : ℝ) ^ 2 / 2) + (M : ℝ) / 2 := by
    unfold rawPartialSum
    rw [RHV6Fresh.sum_psiRemainder]
    ring
  have habs : |rawPartialSum M| ≤
      |RHV6Fresh.rawCumulative M - (M : ℝ) ^ 2 / 2| + (M : ℝ) / 2 := by
    rw [hS, abs_le]
    constructor
    · linarith [neg_abs_le (RHV6Fresh.rawCumulative M - (M : ℝ) ^ 2 / 2)]
    · linarith [le_abs_self (RHV6Fresh.rawCumulative M - (M : ℝ) ^ 2 / 2)]
  have hR := h (M : ℝ) hM1
  have hMθ : (1 : ℝ) ≤ (M : ℝ) ^ θ := Real.one_le_rpow hM1.le hθ
  have hpow : (M : ℝ) ^ (1 + θ) = (M : ℝ) * (M : ℝ) ^ θ := by
    rw [Real.rpow_add hMpos, Real.rpow_one]
  rw [hpow]
  have k1 := mul_le_mul_of_nonneg_left hR hMpos.le
  have k2 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 + RHV6Fresh.backgroundConstant)
    hMpos.le) (sub_nonneg.mpr hMθ)
  nlinarith [habs, hnorm, k1, k2]

/-! ## Borne uniforme sur `M ≤ 2N` -/

theorem rawPartialSum_bound_le_two_mul {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C)
    (h : ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ θ) {N : ℕ} (hN : 1 ≤ N)
    {M : ℕ} (hM : M ≤ 2 * N) :
    |rawPartialSum M| ≤ 4 * (C + 1 / 2 + RHV6Fresh.backgroundConstant) *
      ((N : ℝ) ^ ((1 + θ) / 2) * (N : ℝ) ^ ((1 + θ) / 2)) := by
  have hbg := RHV6Fresh.backgroundConstant_nonneg
  have hD : 0 ≤ C + 1 / 2 + RHV6Fresh.backgroundConstant := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hQQ : (N : ℝ) ^ ((1 + θ) / 2) * (N : ℝ) ^ ((1 + θ) / 2) = (N : ℝ) ^ (1 + θ) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  rw [hQQ]
  have hNθ : 0 ≤ (N : ℝ) ^ (1 + θ) := Real.rpow_nonneg hNpos.le _
  rcases lt_or_ge M 2 with hM2 | hM2
  · rw [rawPartialSum_small hM2, abs_zero]
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hD) hNθ
    exact this
  · have h1 := rawPartialSum_abs_le hθ0 hC h hM2
    have hMN : (M : ℝ) ≤ 2 * N := by exact_mod_cast hM
    have h2 : (M : ℝ) ^ (1 + θ) ≤ ((2 : ℝ) * N) ^ (1 + θ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hMN (by linarith)
    have h3 : ((2 : ℝ) * N) ^ (1 + θ) = (2 : ℝ) ^ (1 + θ) * (N : ℝ) ^ (1 + θ) :=
      Real.mul_rpow (by norm_num) hNpos.le
    have h4 : (2 : ℝ) ^ (1 + θ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h5 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
      rw [Real.rpow_two]; norm_num
    rw [h5] at h4
    have h6 : (M : ℝ) ^ (1 + θ) ≤ 4 * (N : ℝ) ^ (1 + θ) := by
      calc (M : ℝ) ^ (1 + θ) ≤ (2 : ℝ) ^ (1 + θ) * (N : ℝ) ^ (1 + θ) := h2.trans h3.le
        _ ≤ 4 * (N : ℝ) ^ (1 + θ) := mul_le_mul_of_nonneg_right h4 hNθ
    calc |rawPartialSum M| ≤ (C + 1 / 2 + RHV6Fresh.backgroundConstant) * (M : ℝ) ^ (1 + θ) := h1
      _ ≤ (C + 1 / 2 + RHV6Fresh.backgroundConstant) * (4 * (N : ℝ) ^ (1 + θ)) :=
          mul_le_mul_of_nonneg_left h6 hD
      _ = 4 * (C + 1 / 2 + RHV6Fresh.backgroundConstant) * (N : ℝ) ^ (1 + θ) := by ring

/-! ## Passage de la somme partielle au reste brut -/

theorem psiRemainder_abs_le_aux (N h : ℕ) (hN : 1 ≤ N) (hhN : h ≤ N) (D Q : ℝ) (hD : 0 ≤ D) (hQ : 0 < Q)
    (hhQ : Q ≤ (h : ℝ)) (h2Q : (h : ℝ) ≤ 2 * Q)
    (hS : ∀ M : ℕ, M ≤ 2 * N → |rawPartialSum M| ≤ 4 * D * (Q * Q)) :
    |RHV6Fresh.psiRemainder N| ≤ (8 * D + 1) * Q := by
  have hhpos : (0 : ℝ) < h := lt_of_lt_of_le hQ hhQ
  have up := sum_up N h
  have down := sum_down N h (by omega)
  obtain ⟨s1a, s1b⟩ := abs_le.mp (hS (N + h) (by omega))
  obtain ⟨s2a, s2b⟩ := abs_le.mp (hS N (by omega))
  obtain ⟨s3a, s3b⟩ := abs_le.mp (hS (N + 1) (by omega))
  obtain ⟨s4a, s4b⟩ := abs_le.mp (hS (N + 1 - h) (by omega))
  have t1 : D * (Q * Q) ≤ D * (Q * (h : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhQ hQ.le) hD
  have t2 : (h : ℝ) * h ≤ (h : ℝ) * (2 * Q) :=
    mul_le_mul_of_nonneg_left h2Q hhpos.le
  rw [abs_le]
  constructor
  · have key : (h : ℝ) * (-((8 * D + 1) * Q)) ≤ (h : ℝ) * RHV6Fresh.psiRemainder N := by
      nlinarith [t1, t2, down, s3a, s4b]
    exact le_of_mul_le_mul_left key hhpos
  · have key : (h : ℝ) * RHV6Fresh.psiRemainder N ≤ (h : ℝ) * ((8 * D + 1) * Q) := by
      nlinarith [t1, t2, up, s1b, s2a]
    exact le_of_mul_le_mul_left key hhpos

/-- **G1.** Un plafond du reste lissé d'exposant `θ` donne un plafond du reste brut aux entiers
d'exposant `(1+θ)/2`. -/
theorem raw_ceiling_of_smoothed_ceiling {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (h : ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ θ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N : ℕ, 1 ≤ N →
      |RHV6Fresh.psiRemainder N| ≤ C' * (N : ℝ) ^ ((1 + θ) / 2) := by
  have hbg := RHV6Fresh.backgroundConstant_nonneg
  have h0 : ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ max C 0 * x ^ θ :=
    fun x hx => (h x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (zero_lt_one.trans hx).le _))
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hD : 0 ≤ max C 0 + 1 / 2 + RHV6Fresh.backgroundConstant := by linarith
  refine ⟨8 * (max C 0 + 1 / 2 + RHV6Fresh.backgroundConstant) + 1, by linarith, ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hQ1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 + θ) / 2) := Real.one_le_rpow hN1 (by linarith)
  have hQN : (N : ℝ) ^ ((1 + θ) / 2) ≤ N := by
    calc (N : ℝ) ^ ((1 + θ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hQh : (N : ℝ) ^ ((1 + θ) / 2) ≤ ((⌈(N : ℝ) ^ ((1 + θ) / 2)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hhlt : ((⌈(N : ℝ) ^ ((1 + θ) / 2)⌉₊ : ℕ) : ℝ) < (N : ℝ) ^ ((1 + θ) / 2) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hhN : ⌈(N : ℝ) ^ ((1 + θ) / 2)⌉₊ ≤ N := Nat.ceil_le.mpr hQN
  exact psiRemainder_abs_le_aux N _ hN hhN _ _ hD (by linarith) hQh (by linarith)
    (fun M hM => rawPartialSum_bound_le_two_mul hθ0 hθ1 hC0 h0 hN hM)

/-- **G2.** Notre plafond du reste brut aux entiers, exposant `3/4 + ε`. -/
theorem own_raw_ceiling {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N : ℕ, 1 ≤ N →
      |RHV6Fresh.psiRemainder N| ≤ C' * (N : ℝ) ^ (3 / 4 + ε) := by
  obtain ⟨C, hC⟩ := own_ceiling (2 * ε) (by linarith)
  obtain ⟨C', hC'0, hC'⟩ := raw_ceiling_of_smoothed_ceiling (θ := 1 / 2 + 2 * ε) (C := C)
    (by linarith) (by linarith) hC
  have e : (1 + (1 / 2 + 2 * ε)) / 2 = 3 / 4 + ε := by ring
  refine ⟨C', hC'0, fun N hN => ?_⟩
  have := hC' N hN
  rwa [e] at this

theorem isRawEvent_two_le {E : ℕ} (hE : RHV6Fresh.IsRawEvent E) : 2 ≤ E := by
  by_contra hlt
  have h : E < 2 := by omega
  unfold RHV6Fresh.IsRawEvent at hE
  interval_cases E
  · exact hE ArithmeticFunction.map_zero
  · exact hE ArithmeticFunction.vonMangoldt_apply_one

/-- **G3.** Notre plafond du reste brut aux deux côtés de chaque rencontre brute. -/
theorem own_raw_ceiling_at_meetings {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ E : ℕ, RHV6Fresh.IsRawEvent E →
      |RHV6Fresh.psiRemainder E| ≤ C' * (E : ℝ) ^ (3 / 4 + ε) ∧
        |RHV6Fresh.psiRemainder (E - 1)| ≤ C' * (E : ℝ) ^ (3 / 4 + ε) := by
  obtain ⟨C', hC'0, hC'⟩ := own_raw_ceiling hε hε'
  refine ⟨C', hC'0, fun E hE => ?_⟩
  have hE2 := isRawEvent_two_le hE
  refine ⟨hC' E (by omega), ?_⟩
  have h1 := hC' (E - 1) (by omega)
  have h2 : ((E - 1 : ℕ) : ℝ) ^ (3 / 4 + ε) ≤ (E : ℝ) ^ (3 / 4 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le E 1)) (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hC'0)

/-- **G4.** Un porteur OFF dont le miroir est à droite de `3/4` : une rencontre brute où le plafond
de G3 est à la fois vrai et faux d'un même côté. -/
theorem deep_OffCarrier_raw_collision_at_meeting (C : RHV6Fresh.OffCarrier)
    (hdeep : 1 / 4 < C.radialShift) :
    ∃ (ε K : ℝ) (E : ℕ), RHV6Fresh.IsRawEvent E ∧
      ((|RHV6Fresh.psiRemainder E| ≤ K * (E : ℝ) ^ (3 / 4 + ε) ∧
          K * (E : ℝ) ^ (3 / 4 + ε) < |RHV6Fresh.psiRemainder E|) ∨
        (|RHV6Fresh.psiRemainder (E - 1)| ≤ K * (E : ℝ) ^ (3 / 4 + ε) ∧
          K * (E : ℝ) ^ (3 / 4 + ε) < |RHV6Fresh.psiRemainder (E - 1)|)) := by
  have hlt1 := thm_zeroRadialPosition_lt_one (RHV6Fresh.mirrorMember C.zero).1
  have hmir := C.mirror_radial_eq
  have hs : C.radialShift < 1 / 2 := by linarith
  obtain ⟨K, hK0, hK⟩ := own_raw_ceiling_at_meetings
    (ε := (C.radialShift - 1 / 4) / 2) (by linarith) (by linarith)
  obtain ⟨E, hE, hor⟩ := OffCarrier_raw_excess_at_meeting C
    (θ := 3 / 4 + (C.radialShift - 1 / 4) / 2) (by linarith) (by rw [hmir]; linarith) K
  refine ⟨(C.radialShift - 1 / 4) / 2, K, E, hE, ?_⟩
  obtain ⟨hb1, hb2⟩ := hK E hE
  rcases hor with h | h
  · exact Or.inl ⟨hb1, h⟩
  · exact Or.inr ⟨hb2, h⟩

/-- **Aucun porteur OFF dont le miroir est à droite de `3/4`**, par collision brute aux rencontres. -/
theorem no_deep_off_carrier_by_raw_collision :
    ∀ C : RHV6Fresh.OffCarrier, 1 / 4 < C.radialShift → False := by
  intro C hC
  obtain ⟨ε, K, E, _, h⟩ := deep_OffCarrier_raw_collision_at_meeting C hC
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd h1 (not_le.mpr h2)
  · exact absurd h1 (not_le.mpr h2)

end RHClosure

assert_avoids RHClosure.raw_ceiling_of_smoothed_ceiling : New.grh riemannHypothesis
#print axioms RHClosure.raw_ceiling_of_smoothed_ceiling
#print axioms RHClosure.own_raw_ceiling
#print axioms RHClosure.own_raw_ceiling_at_meetings
#print axioms RHClosure.deep_OffCarrier_raw_collision_at_meeting
#print axioms RHClosure.no_deep_off_carrier_by_raw_collision
