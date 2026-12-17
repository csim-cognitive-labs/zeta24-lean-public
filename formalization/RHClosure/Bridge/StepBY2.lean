import Bridge.StepN
import Bridge.StepBW2
import Bridge.StepBV5
import RHV6Fresh.Terminal.FrequencyCap
import RHV6Fresh.Terminal.CollectiveGapRecomposition
import Mathlib.NumberTheory.Chebyshev

/-!
# E525 BY2 : borne locale au premier partagé, comptage et prédécesseurs, sans plafond ni preuve externe

Aucun théorème de ce fichier n'appelle la preuve externe, ni `riemannHypothesis`, ni les plafonds de classe,
ni l'exclusion du porteur (liste vérifiée par `assert_avoids` en fin de fichier). La Tour
`K : RHV6Fresh.OffCarrier` reste une hypothèse active ; sa preuve n'utilise jamais son absence.

* A. Bornes de Tchebychev (Mathlib : `psi_ge`, `psi_le_primeCounting_mul_log`) : `p_{n+1} ≤ (n+2)²` pour `n ≥ 47`.
* B. Comptage (plancher de Riemann–von Mangoldt porté) : hauteur du zéro de rang `n` au moins `(n+1)^(2/3)/2`
  pour `n` grand ; multiplicité au plus `A log(T+3)` ; poids au plus `B T^(-7/4)`.
* C. Comparaison : `w · p_{n+1}^(1/2) < ε` pour tout `ε > 0` à partir d'un rang ; cible P3 pour le porteur,
  et version paramétrique sans porteur.
* D. Prédécesseurs exacts par `K.hist`, comparaison des tailles, renvoi à la cassure.
-/

open Real Finset Filter Topology RHV3Lean

namespace RHClosure.BY2
open RHV6Fresh


/-- `log y ≤ 4 y^(1/4)`. -/
theorem log_le_four_rpow {y : ℝ} (hy : 0 < y) : Real.log y ≤ 4 * y ^ ((1:ℝ)/4) := by
  have h1 : Real.log (y ^ ((1:ℝ)/4)) ≤ y ^ ((1:ℝ)/4) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy _)
  rw [Real.log_rpow hy] at h1
  linarith

/-- `log (y+3) ≤ 16 y^(1/4)` pour `y ≥ 1`. -/
theorem log_add_three_le {y : ℝ} (hy : 1 ≤ y) : Real.log (y + 3) ≤ 16 * y ^ ((1:ℝ)/4) := by
  have hy0 : 0 < y := by linarith
  have h1 := log_le_four_rpow (y := y + 3) (by linarith)
  have h2 : (y + 3) ^ ((1:ℝ)/4) ≤ (4 * y) ^ ((1:ℝ)/4) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h3 : (4 * y) ^ ((1:ℝ)/4) = 4 ^ ((1:ℝ)/4) * y ^ ((1:ℝ)/4) :=
    Real.mul_rpow (by norm_num) hy0.le
  have h4 : (4:ℝ) ^ ((1:ℝ)/4) ≤ 4 := by
    calc (4:ℝ) ^ ((1:ℝ)/4) ≤ (4:ℝ) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := Real.rpow_one 4
  have h5 : 0 ≤ y ^ ((1:ℝ)/4) := Real.rpow_nonneg hy0.le _
  nlinarith

/-- Borne de Tchebychev (Mathlib) : `m ≤ π(m²)` pour `m ≥ 49`. -/
theorem le_primeCounting_sq {m : ℕ} (hm : 49 ≤ m) : m ≤ Nat.primeCounting (m ^ 2) := by
  by_contra hlt
  have hlt : Nat.primeCounting (m ^ 2) < m := not_le.mp hlt
  have hmR : (49:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have h1 := Chebyshev.psi_ge (m ^ 2)
  have h2 := Chebyshev.psi_le_primeCounting_mul_log (m ^ 2)
  have hπ : ((Nat.primeCounting (m ^ 2) : ℕ) : ℝ) ≤ (m:ℝ) := by exact_mod_cast hlt.le
  have hlogN : Real.log ((m ^ 2 : ℕ) : ℝ) = 2 * Real.log m := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have h3 : ((Nat.primeCounting (m ^ 2) : ℕ) : ℝ) * Real.log ((m ^ 2 : ℕ) : ℝ) ≤ m * (2 * Real.log m) := by
    rw [hlogN]
    exact mul_le_mul_of_nonneg_right hπ (by linarith)
  push_cast at h1
  set s := Real.sqrt m with hs
  have hs2 : s ^ 2 = m := Real.sq_sqrt hm0.le
  have hs7 : 7 ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le; linarith
  have hlogm2 : Real.log m ≤ 2 * s := by
    have : Real.log m = 2 * Real.log s := by
      rw [← hs2, Real.log_pow]; push_cast; ring
    have h := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
    linarith
  have hlog1 : Real.log ((m:ℝ) ^ 2 + 1) ≤ 1 + 4 * s := by
    have hle : ((m:ℝ) ^ 2 + 1) ≤ 2 * (m:ℝ)^2 := by nlinarith
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    push_cast at this
    linarith
  have hl2 : (0.69:ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hmain : (m:ℝ) ^ 2 * Real.log 2 - Real.log ((m:ℝ) ^ 2 + 1) ≤ m * (2 * Real.log m) := by
    have h2' : Chebyshev.psi ((m ^ 2 : ℕ) : ℝ) ≤ m * (2 * Real.log m) := le_trans h2 h3
    have hc : ((m ^ 2 : ℕ) : ℝ) = (m:ℝ)^2 := by push_cast; ring
    rw [hc] at h2'
    linarith
  have hmm : (m:ℝ) = s ^ 2 := hs2.symm
  have hlogm3 : (m:ℝ) * (2 * Real.log m) ≤ (m:ℝ) * (4 * s) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0.le
  have hfin : (m:ℝ)^2 * Real.log 2 ≤ (m:ℝ) * (4 * s) + (1 + 4 * s) := by linarith
  rw [hmm] at hfin
  nlinarith [sq_nonneg s, mul_pos (show (0:ℝ) < s by linarith) (show (0:ℝ) < s by linarith),
    mul_pos (mul_pos (show (0:ℝ) < s by linarith) (show (0:ℝ) < s by linarith)) (show (0:ℝ) < s by linarith)]



theorem nth_prime_le_sq {m : ℕ} (hm : 49 ≤ m) : Nat.nth Nat.Prime (m - 1) ≤ m ^ 2 := by
  have h := le_primeCounting_sq hm
  have h2 : m - 1 < Nat.count Nat.Prime (m ^ 2 + 1) := by
    have : Nat.primeCounting (m ^ 2) = Nat.count Nat.Prime (m ^ 2 + 1) := rfl
    omega
  have := Nat.nth_lt_of_lt_count h2
  omega

theorem primeAtRank_succ_le_sq {n : ℕ} (hn : 47 ≤ n) : fnPrimeAtRank (n + 1) ≤ (n + 2) ^ 2 := by
  have := nth_prime_le_sq (m := n + 2) (by omega)
  have e : n + 2 - 1 = n + 1 := by omega
  rw [e] at this
  exact this



/-- Multiplicité d'un vrai zéro de hauteur `T ≥ 1` : au plus `A₀ log(T+3)` (comptage local porté). -/
theorem mult_le_log : ∃ A : ℝ, 1 ≤ A ∧ ∀ z : TrueZero, 1 ≤ rZeroHeight z.1 →
    (zetaZeroMultiplicity (zeroPoint z) : ℝ) ≤ A * Real.log (rZeroHeight z.1 + 3) := by
  obtain ⟨A, hA1, hA⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨A, hA1, fun z hT => ?_⟩
  have hmemW : zeroPoint z ∈ upperWindow (rZeroHeight z.1) := mem_upperWindow_iff.mpr ⟨z, rfl, le_rfl⟩
  obtain ⟨hz, h0, hle⟩ := mem_upperWindow.mp hmemW
  have him : (zeroPoint z).im = rZeroHeight z.1 := zeroPoint_im z
  have hmem : zeroPoint z ∈ Zeta23.zerosIn ((zeroPoint z).im - 1) ((zeroPoint z).im - 1 + 1) := by
    simp only [Zeta23.zerosIn, Set.mem_ofPred_eq]
    exact ⟨hz, by linarith, by linarith⟩
  have h1 : (zetaZeroMultiplicity (zeroPoint z) : ℝ) ≤ Zeta23.Ncount ((zeroPoint z).im - 1) ((zeroPoint z).im - 1 + 1) := by
    exact_mod_cast zeroMult_le_Ncount hmem
  have h2 := hA ((zeroPoint z).im - 1)
  have h3 : |(zeroPoint z).im - 1| + 3 ≤ rZeroHeight z.1 + 3 := by
    rw [him]; rw [abs_of_nonneg (by linarith)]; linarith
  have h4 : Real.log (|(zeroPoint z).im - 1| + 3) ≤ Real.log (rZeroHeight z.1 + 3) :=
    Real.log_le_log (by positivity) h3
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ A * Real.log (rZeroHeight z.1 + 3) := mul_le_mul_of_nonneg_left h4 (by linarith)

/-- Poids d'un vrai zéro de hauteur `T ≥ 1` : `poids · T^(7/4) ≤ B`. -/
theorem weight_mul_le : ∃ B : ℝ, 0 < B ∧ ∀ z : TrueZero, 1 ≤ rZeroHeight z.1 →
    indexWeight (memberIndex z) * rZeroHeight z.1 ^ ((7:ℝ)/4) ≤ B := by
  obtain ⟨A, hA1, hA⟩ := mult_le_log
  refine ⟨16 * A, by linarith, fun z hT => ?_⟩
  set T := rZeroHeight z.1 with hTdef
  have hT0 : 0 < T := by linarith
  have hm := hA z hT
  have hl := log_add_three_le hT
  have hnorm1 : T ≤ ‖zeroPoint z‖ := by
    have := Complex.abs_im_le_norm (zeroPoint z)
    rw [zeroPoint_im, abs_of_pos hT0] at this; exact this
  have hnorm2 : T ≤ ‖zeroPoint z + 1‖ := by
    have := Complex.abs_im_le_norm (zeroPoint z + 1)
    have e : (zeroPoint z + 1).im = T := by simpa using zeroPoint_im z
    rw [e, abs_of_pos hT0] at this; exact this
  have hden : T * T ≤ ‖zeroPoint z‖ * ‖zeroPoint z + 1‖ := mul_le_mul hnorm1 hnorm2 hT0.le (by linarith)
  have hw : indexWeight (memberIndex z) ≤ (16 * A * T ^ ((1:ℝ)/4)) / (T * T) := by
    unfold indexWeight
    show (zetaZeroMultiplicity (zeroPoint z) : ℝ) / (‖zeroPoint z‖ * ‖zeroPoint z + 1‖) ≤ _
    have hnum : (zetaZeroMultiplicity (zeroPoint z) : ℝ) ≤ 16 * A * T ^ ((1:ℝ)/4) := by
      calc _ ≤ A * Real.log (T + 3) := hm
        _ ≤ A * (16 * T ^ ((1:ℝ)/4)) := mul_le_mul_of_nonneg_left hl (by linarith)
        _ = _ := by ring
    calc (zetaZeroMultiplicity (zeroPoint z) : ℝ) / (‖zeroPoint z‖ * ‖zeroPoint z + 1‖)
        ≤ (zetaZeroMultiplicity (zeroPoint z) : ℝ) / (T * T) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
      _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)
  have hpow : T ^ ((1:ℝ)/4) * T ^ ((7:ℝ)/4) = T * T := by
    rw [← Real.rpow_add hT0]
    have : (1:ℝ)/4 + 7/4 = (1:ℝ) + 1 := by norm_num
    rw [this, Real.rpow_add hT0, Real.rpow_one]
  have h7 : 0 < T ^ ((7:ℝ)/4) := Real.rpow_pos_of_pos hT0 _
  calc indexWeight (memberIndex z) * T ^ ((7:ℝ)/4)
      ≤ (16 * A * T ^ ((1:ℝ)/4)) / (T * T) * T ^ ((7:ℝ)/4) := mul_le_mul_of_nonneg_right hw h7.le
    _ = 16 * A := by
        rw [div_mul_eq_mul_div, mul_assoc (16 * A), hpow]
        field_simp



theorem rpow_quarter_pow4 {u : ℝ} (hu : 0 ≤ u) : (u ^ 4) ^ ((1:ℝ)/4) = u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num

/-- Minoration de la hauteur par le rang (plancher porté), forme paramétrée par `u = (n+1)^(1/6)`. -/
theorem height_ge_of_rank : ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) (u : ℝ), u ^ 6 = (n : ℝ) + 1 → 2 ≤ u → 16 * A < u →
    u ^ 4 / 2 ≤ rZeroHeight (canonicalMember n).1 := by
  obtain ⟨A, hA1, hA⟩ := lower_cap
  refine ⟨A, hA1, fun n u hu hu2 hu16 => ?_⟩
  have hu0 : 0 < u := by linarith
  set N : ℕ := ⌊u ^ 4⌋₊ with hN
  have hx0 : 0 ≤ u ^ 4 := by positivity
  have hNle : (N : ℝ) ≤ u ^ 4 := Nat.floor_le hx0
  have hNlt : u ^ 4 < N + 1 := Nat.lt_floor_add_one _
  have hu4 : 16 ≤ u ^ 4 := by nlinarith [sq_nonneg u, sq_nonneg (u^2 - 4)]
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hlog : Real.log ((N:ℝ) + 3) ≤ 16 * u := by
    have h := log_add_three_le hN1
    have h2 : (N:ℝ) ^ ((1:ℝ)/4) ≤ (u ^ 4) ^ ((1:ℝ)/4) :=
      Real.rpow_le_rpow (by linarith) hNle (by norm_num)
    rw [rpow_quarter_pow4 hu0.le] at h2
    linarith
  have hlow : (N:ℝ) * (A * Real.log ((N:ℝ) + 3)) < (n:ℝ) + 1 := by
    have h1 : (N:ℝ) * (A * Real.log ((N:ℝ) + 3)) ≤ u ^ 4 * (A * (16 * u)) := by
      apply mul_le_mul hNle (mul_le_mul_of_nonneg_left hlog (by linarith))
        (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) hx0
    have h2 : u ^ 4 * (A * (16 * u)) < u ^ 6 := by
      have : u ^ 4 * (A * (16 * u)) = u ^ 5 * (16 * A) := by ring
      rw [this]
      have h5 : 0 < u ^ 5 := by positivity
      have : u ^ 6 = u ^ 5 * u := by ring
      rw [this]
      exact mul_lt_mul_of_pos_left hu16 h5
    linarith
  have := hA n N hlow
  linarith



/-- Poids du premier zéro canonique. -/
noncomputable def firstWeight : ℝ := indexWeight (memberIndex (canonicalMember 0))

theorem indexWeight_pos (σ : ExplicitIndex) : 0 < indexWeight σ := by
  unfold indexWeight
  exact div_pos (Nat.cast_pos.mpr (zetaZeroMultiplicity_pos σ.property.1)) (indexDenominator_pos σ)

theorem firstWeight_pos : 0 < firstWeight := indexWeight_pos _

/-- Racine du premier au rang `n+1`, majorée par `n+2`. -/
theorem sqrt_prime_le {n : ℕ} (hn : 47 ≤ n) :
    ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ ((1:ℝ)/2) ≤ (n : ℝ) + 2 := by
  have h := primeAtRank_succ_le_sq hn
  have hR : ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by exact_mod_cast h
  calc ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ ((1:ℝ)/2) ≤ (((n : ℝ) + 2) ^ 2) ^ ((1:ℝ)/2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hR (by norm_num)
    _ = (n : ℝ) + 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

/-- **Cœur** : à partir d'un rang seuil, tout vrai zéro au moins aussi haut que le zéro canonique de rang `n`
a un poids `w` avec `w · p_{n+1}^(1/2) < w₀` (poids du premier zéro). -/
theorem weight_sqrt_prime_lt_eps {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ z : TrueZero,
    rZeroHeight (canonicalMember n).1 ≤ rZeroHeight z.1 →
    indexWeight (memberIndex z) * ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ ((1:ℝ)/2) < ε := by
  obtain ⟨A, hA1, hA⟩ := height_ge_of_rank
  obtain ⟨B, hB0, hB⟩ := weight_mul_le
  set U0 : ℝ := max (max 3 (16 * A + 1)) (8 * B / ε + 1) with hU0
  have hU3 : 3 ≤ U0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hUA : 16 * A + 1 ≤ U0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hUB : 8 * B / ε + 1 ≤ U0 := le_max_right _ _
  refine ⟨⌈U0 ^ 6⌉₊ + 47, fun n hn z hz => ?_⟩
  have hn47 : 47 ≤ n := by omega
  have hnU : U0 ^ 6 ≤ (n : ℝ) + 1 := by
    have : (⌈U0 ^ 6⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈U0 ^ 6⌉₊ ≤ n)
    linarith [Nat.le_ceil (U0 ^ 6)]
  set u : ℝ := ((n : ℝ) + 1) ^ ((1:ℝ)/6) with hu
  have hn0 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hu6 : u ^ 6 = (n : ℝ) + 1 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hu0 : 0 ≤ u := Real.rpow_nonneg hn0.le _
  have huU : U0 ≤ u := by
    by_contra h
    push Not at h
    have : u ^ 6 < U0 ^ 6 := pow_lt_pow_left₀ h hu0 (by norm_num)
    linarith
  have hu2 : 2 ≤ u := by linarith
  have hT4 : u ^ 4 / 2 ≤ rZeroHeight z.1 :=
    le_trans (hA n u hu6 hu2 (by linarith)) hz
  have hu4 : 16 ≤ u ^ 4 := by nlinarith [sq_nonneg u, sq_nonneg (u^2 - 4)]
  have hT1 : 1 ≤ rZeroHeight z.1 := by linarith
  have hw := hB z hT1
  set T := rZeroHeight z.1 with hT
  have hT0 : 0 < T := by linarith
  -- T^(7/4) ≥ u^7 / 4
  have hTp : u ^ 7 / 4 ≤ T ^ ((7:ℝ)/4) := by
    have h1 : (u ^ 4 / 2) ^ ((7:ℝ)/4) ≤ T ^ ((7:ℝ)/4) :=
      Real.rpow_le_rpow (by positivity) hT4 (by norm_num)
    have h2 : (u ^ 4 / 2) ^ ((7:ℝ)/4) = (u ^ 4) ^ ((7:ℝ)/4) / 2 ^ ((7:ℝ)/4) :=
      Real.div_rpow (by positivity) (by norm_num) _
    have h3 : (u ^ 4) ^ ((7:ℝ)/4) = u ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0]; norm_num
    have h4 : (2:ℝ) ^ ((7:ℝ)/4) ≤ 4 := by
      calc (2:ℝ) ^ ((7:ℝ)/4) ≤ (2:ℝ) ^ (2:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have h5 : 0 < (2:ℝ) ^ ((7:ℝ)/4) := by positivity
    have h6 : u ^ 7 / 4 ≤ u ^ 7 / 2 ^ ((7:ℝ)/4) :=
      div_le_div_of_nonneg_left (by positivity) h5 h4
    rw [h2, h3] at h1
    linarith
  have hT7 : 0 < T ^ ((7:ℝ)/4) := Real.rpow_pos_of_pos hT0 _
  -- w ≤ 4 B / u^7
  have hu7 : 0 < u ^ 7 := by positivity
  have hwle : indexWeight (memberIndex z) * (u ^ 7 / 4) ≤ B := by
    have := mul_le_mul_of_nonneg_left hTp (indexWeight_pos (memberIndex z)).le
    linarith
  have hsq := sqrt_prime_le hn47
  have hsq0 : 0 ≤ ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ ((1:ℝ)/2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hw0 := (indexWeight_pos (memberIndex z)).le
  have hprod : indexWeight (memberIndex z) * ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ ((1:ℝ)/2) ≤
      indexWeight (memberIndex z) * ((n : ℝ) + 2) := mul_le_mul_of_nonneg_left hsq hw0
  have hn2 : (n : ℝ) + 2 ≤ 2 * u ^ 6 := by rw [hu6]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hprod2 : indexWeight (memberIndex z) * ((n : ℝ) + 2) ≤ indexWeight (memberIndex z) * (2 * u ^ 6) :=
    mul_le_mul_of_nonneg_left hn2 hw0
  -- w * 2 u^6 = (w u^7/4) * 8 / u ≤ 8B/u
  have hfin : indexWeight (memberIndex z) * (2 * u ^ 6) * u ≤ 8 * B := by
    have : indexWeight (memberIndex z) * (2 * u ^ 6) * u = 8 * (indexWeight (memberIndex z) * (u ^ 7 / 4)) := by ring
    rw [this]; linarith
  have hfw := hε
  have hu_gt : 8 * B / ε < u := by linarith
  have hu_pos : 0 < u := by linarith
  have h8 : 8 * B < ε * u := by
    rw [div_lt_iff₀ hε] at hu_gt; linarith
  have : indexWeight (memberIndex z) * (2 * u ^ 6) * u < ε * u := by linarith
  have h9 : indexWeight (memberIndex z) * (2 * u ^ 6) < ε :=
    lt_of_mul_lt_mul_right this hu_pos.le
  linarith


/-! ## D. Prédécesseurs exacts (a), cible (c), tailles (d), cassure (e) -/

/-- Norme exacte du terme d'un zéro canonique : `poids · x^(partie réelle)`. -/
theorem canonical_term_norm (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖nontrivialZeroResidueTerm x (memberIndex (canonicalMember k))‖ =
      indexWeight (memberIndex (canonicalMember k)) * x ^ (rZeroRadialPosition (canonicalMember k).1) := by
  rw [norm_residueTerm_eq _ hx]
  rfl

/-- **(a) Prédécesseurs exacts.** Pour `k < K.n`, le terme du zéro canonique de rang `k` au premier partagé a
pour norme `poids_k · p^(1/2)` (par `K.hist`). -/
theorem predecessor_term_norm (K : RHV6Fresh.OffCarrier) {k : ℕ} (hk : k < K.n) :
    ‖nontrivialZeroResidueTerm (sharedPrime K) (memberIndex (canonicalMember k))‖ =
      indexWeight (memberIndex (canonicalMember k)) * sharedPrime K ^ ((1:ℝ)/2) := by
  rw [canonical_term_norm k (lt_trans zero_lt_one (one_lt_sharedPrime K)), K.hist k hk]

/-- **(c, forme paramétrique, sans porteur.)** Pour tout `ε > 0`, il existe un rang seuil `N` tel que, pour tout
rang `n ≥ N`, tout vrai zéro `z` au moins aussi haut que le zéro canonique de rang `n` (position radiale
quelconque) et tout exposant `e ≤ 1` : `poids(z) · p_{n+1}^e < ε · p_{n+1}^(1/2)`. -/
theorem weight_pow_lt_eps {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : TrueZero,
    rZeroHeight (canonicalMember n).1 ≤ rZeroHeight z.1 → ∀ e : ℝ, e ≤ 1 →
    indexWeight (memberIndex z) * ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ e <
      ε * ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) ^ ((1:ℝ)/2) := by
  obtain ⟨n0, hn0⟩ := weight_sqrt_prime_lt_eps hε
  refine ⟨n0, fun n hn z hz e he => ?_⟩
  have h := hn0 n hn z hz
  set p : ℝ := ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) with hp
  have hp1 : 1 ≤ p := by
    rw [hp]; exact_mod_cast (thm_primeAtRank_isPrime (n + 1)).one_lt.le
  have hp0 : 0 < p := by linarith
  have hsq : 0 < p ^ ((1:ℝ)/2) := Real.rpow_pos_of_pos hp0 _
  have hpe : p ^ e ≤ p := by
    calc p ^ e ≤ p ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 he
      _ = p := Real.rpow_one p
  have hpp : p = p ^ ((1:ℝ)/2) * p ^ ((1:ℝ)/2) := by
    rw [← Real.rpow_add hp0]; norm_num
  have hw0 := (indexWeight_pos (memberIndex z)).le
  calc indexWeight (memberIndex z) * p ^ e ≤ indexWeight (memberIndex z) * p :=
        mul_le_mul_of_nonneg_left hpe hw0
    _ = (indexWeight (memberIndex z) * p ^ ((1:ℝ)/2)) * p ^ ((1:ℝ)/2) := by rw [mul_assoc, ← hpp]
    _ < ε * p ^ ((1:ℝ)/2) := mul_lt_mul_of_pos_right h hsq

/-- Même énoncé avec `ε = poids du premier zéro` ; version paramétrique sans porteur, sur les normes des termes
(l'exposant est la partie réelle du zéro, `≤ 1`). Le premier zéro canonique est supposé sur la ligne. -/
theorem term_norm_lt_first_term_param (h0 : rZeroRadialPosition (canonicalMember 0).1 = 1 / 2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : TrueZero,
      rZeroHeight (canonicalMember n).1 ≤ rZeroHeight z.1 →
      ‖nontrivialZeroResidueTerm ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) (memberIndex z)‖ <
        ‖nontrivialZeroResidueTerm ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) (memberIndex (canonicalMember 0))‖ := by
  obtain ⟨N, hN⟩ := weight_pow_lt_eps firstWeight_pos
  refine ⟨N, fun n hn z hz => ?_⟩
  have hx : (0:ℝ) < ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) :=
    lt_trans zero_lt_one (by exact_mod_cast (thm_primeAtRank_isPrime (n + 1)).one_lt)
  rw [norm_residueTerm_eq _ hx, canonical_term_norm 0 hx, h0]
  have := hN n hn z hz ((memberIndex z : ExplicitIndex) : ℂ).re (explicitIndex_re_le_one _)
  exact this

/-- Le zéro miroir du porteur a la hauteur du zéro canonique de rang `K.n`. -/
theorem mirror_height_eq (K : RHV6Fresh.OffCarrier) :
    rZeroHeight (mirrorMember K.zero).1 = rZeroHeight (canonicalMember K.n).1 := by
  exact mirrorMember_ordinate K.zero

/-- **(c) CIBLE PRINCIPALE, forme uniforme sur les porteurs, avec `ε` quelconque.** Pour tout `ε > 0`, il existe un
rang seuil `N` tel que, pour toute Tour `K` de rang canonique `≥ N`, l'amplitude de la Tour au premier partagé est
inférieure à `ε · p^(1/2)`. -/
theorem tower_amplitude_lt_eps {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ K : RHV6Fresh.OffCarrier, N ≤ K.n →
    mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) < ε * sharedPrime K ^ ((1:ℝ)/2) := by
  obtain ⟨N, hN⟩ := weight_pow_lt_eps hε
  refine ⟨N, fun K hK => ?_⟩
  have := hN K.n hK (mirrorMember K.zero) (le_of_eq (mirror_height_eq K).symm) (1 / 2 + K.radialShift)
    (BW2.mirror_exponent_lt_one K).le
  exact this

/-- **(c) CIBLE PRINCIPALE.** Il existe un rang seuil `N` tel que, pour toute Tour `K` de rang canonique `≥ N`,
l'amplitude de la Tour au premier partagé est strictement inférieure à celle du premier zéro canonique
(sur la ligne par `K.hist`) au même point. -/
theorem tower_amplitude_lt_first_zero : ∃ N : ℕ, ∀ K : RHV6Fresh.OffCarrier, N ≤ K.n →
    mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) <
      indexWeight (memberIndex (canonicalMember 0)) * sharedPrime K ^ ((1:ℝ)/2) :=
  tower_amplitude_lt_eps firstWeight_pos

/-- Même énoncé sur les normes des termes en `p`. Seuil `N ≥ 1` pour que le rang `0` soit un prédécesseur. -/
theorem tower_term_norm_lt_first_term : ∃ N : ℕ, ∀ K : RHV6Fresh.OffCarrier, N ≤ K.n →
    ‖nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)‖ <
      ‖nontrivialZeroResidueTerm (sharedPrime K) (memberIndex (canonicalMember 0))‖ := by
  obtain ⟨N, hN⟩ := tower_amplitude_lt_first_zero
  refine ⟨max N 1, fun K hK => ?_⟩
  have h1 : N ≤ K.n := le_trans (le_max_left _ _) hK
  have h2 : 0 < K.n := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hK)
  rw [mirror_term_norm_at_sharedPrime, predecessor_term_norm K h2]
  exact hN K h1

/-- **(d) Tailles.** Sous le seuil de (c) : la somme des normes des autres termes en `p` est au moins
`amplitude + poids₀ · p^(1/2) > 2 · amplitude`. -/
theorem tsum_norm_others_ge_amplitude_add_first (K : RHV6Fresh.OffCarrier)
    (hlt : mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) <
      indexWeight (memberIndex (canonicalMember 0)) * sharedPrime K ^ ((1:ℝ)/2)) (h2 : 0 < K.n) :
    mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) +
        indexWeight (memberIndex (canonicalMember 0)) * sharedPrime K ^ ((1:ℝ)/2) ≤
      ∑' σ : ExplicitIndex, (if σ = memberIndex (mirrorMember K.zero) then 0 else
        ‖nontrivialZeroResidueTerm (sharedPrime K) σ‖) := by
  have hp1 := one_lt_sharedPrime K
  have hs : Summable fun σ : ExplicitIndex =>
      (if σ = memberIndex (mirrorMember K.zero) then 0 else ‖nontrivialZeroResidueTerm (sharedPrime K) σ‖) :=
    (BW2.summable_norm_others (mirrorMember K.zero) hp1).congr fun σ => by split_ifs <;> simp
  have hfirst := predecessor_term_norm K h2
  have hconj := BW2.mirrorConj_term_norm K (lt_trans zero_lt_one hp1)
  have hmir := mirror_term_norm K (lt_trans zero_lt_one hp1)
  have hne1 : memberIndex (canonicalMember 0) ≠ BW2.mirrorConjIndex K := by
    intro h
    have := congrArg (fun σ => ‖nontrivialZeroResidueTerm (sharedPrime K) σ‖) h
    rw [hfirst, hconj] at this
    linarith
  have hne2 : memberIndex (canonicalMember 0) ≠ memberIndex (mirrorMember K.zero) := by
    intro h
    have := congrArg (fun σ => ‖nontrivialZeroResidueTerm (sharedPrime K) σ‖) h
    rw [hfirst] at this
    have e : ‖nontrivialZeroResidueTerm (sharedPrime K) (memberIndex (mirrorMember K.zero))‖ =
        mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) := mirror_term_norm_at_sharedPrime K
    rw [e] at this
    linarith
  have hne3 : BW2.mirrorConjIndex K ≠ memberIndex (mirrorMember K.zero) := BW2.mirrorConjIndex_ne_mirrorIndex K
  have h := hs.sum_le_tsum {BW2.mirrorConjIndex K, memberIndex (canonicalMember 0)}
    (fun j _ => by split_ifs <;> simp [norm_nonneg])
  rw [Finset.sum_pair hne1.symm] at h
  simp only [hne3, hne2, ite_false] at h
  rw [hfirst, hconj] at h
  exact h

/-- **(d) Conséquence.** Sous (c), aucune majoration terme à terme (par les normes) de la somme des autres
termes en `p` n'est au plus `b · amplitude` avec `b ≤ 2` ; cela renforce `BW2.no_norm_majorant_below_amplitude`
(`b < 1`). Seuil : celui de (c), rang `≥ 1`. -/
theorem no_norm_majorant_le_two_amplitude : ∃ N : ℕ, ∀ K : RHV6Fresh.OffCarrier, N ≤ K.n → ∀ b : ℝ, b ≤ 2 →
    ¬ (∑' σ : ExplicitIndex, (if σ = memberIndex (mirrorMember K.zero) then 0 else
        ‖nontrivialZeroResidueTerm (sharedPrime K) σ‖) ≤
      b * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift))) := by
  obtain ⟨N, hN⟩ := tower_amplitude_lt_first_zero
  refine ⟨max N 1, fun K hK b hb => ?_⟩
  have h1 : N ≤ K.n := le_trans (le_max_left _ _) hK
  have h2 : 0 < K.n := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hK)
  have hlt := hN K h1
  have hge := tsum_norm_others_ge_amplitude_add_first K hlt h2
  have hA := BW2.amplitude_pos K
  intro h
  nlinarith

/-! ## (e) Cassure : renvoi à l'énoncé compilé du corpus -/

/-- **(e) Renvoi.** Aucune famille finie de Tours ne recompose le saut du premier partagé de `K` : le reste
explicite d'aucune famille finie de couples `(β, T)` n'est constant sur `[p−1, p[` jusqu'à `p`.
Énoncé du corpus : `RHV6Fresh.meeting_not_recomposed_by_finite_family`
(`RHV6Fresh/Terminal/CollectiveGapRecomposition.lean`, canal brut). -/
theorem no_finite_family_recomposes_at_sharedPrime (K : RHV6Fresh.OffCarrier) (s : Finset (ℝ × ℝ)) :
    ¬ ∀ x ∈ Set.Ico (sharedPrime K - 1) (sharedPrime K),
        rawResidual s (sharedPrime K) = rawResidual s x :=
  meeting_not_recomposed_by_finite_family s ⟨K.n⟩

/-- Le saut du reste explicite au premier partagé de `K` vaut `log p`, pour toute famille finie. -/
theorem residual_jump_at_sharedPrime (K : RHV6Fresh.OffCarrier) (s : Finset (ℝ × ℝ)) :
    Tendsto (fun x => rawResidual s (sharedPrime K) - rawResidual s x) (𝓝[<] (sharedPrime K))
      (𝓝 (Real.log (sharedPrime K))) :=
  meeting_jump_carried_by_residual s ⟨K.n⟩

end RHClosure.BY2

assert_avoids RHClosure.BY2.le_primeCounting_sq : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.nth_prime_le_sq : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.primeAtRank_succ_le_sq : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.mult_le_log : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.weight_mul_le : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.height_ge_of_rank : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.sqrt_prime_le : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.weight_sqrt_prime_lt_eps : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.predecessor_term_norm : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.weight_pow_lt_eps : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.term_norm_lt_first_term_param : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.mirror_height_eq : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.tower_amplitude_lt_eps : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.tower_amplitude_lt_first_zero : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.tower_term_norm_lt_first_term : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.tsum_norm_others_ge_amplitude_add_first : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.no_norm_majorant_le_two_amplitude : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.no_finite_family_recomposes_at_sharedPrime : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings
assert_avoids RHClosure.BY2.residual_jump_at_sharedPrime : New.grh riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHV6Fresh.radial_le_of_remainder_growth RHClosure.classCeiling RHClosure.classCeiling_all_exponents RHClosure.classCeiling_at_meetings RHClosure.classCeiling_by_own_assembly RHClosure.classCeiling_by_own_window RHClosure.classCeiling_by_own_window_and_remainder RHClosure.explicitIndex_on_line RHClosure.no_off_carrier RHClosure.no_off_carrier_by_ceiling_and_excess RHClosure.no_off_carrier_by_collision_after_sharedPrime RHClosure.no_off_carrier_by_own_assembly RHClosure.no_off_carrier_by_own_collision RHClosure.no_off_carrier_by_own_criterion RHClosure.no_off_carrier_by_own_criterion_and_window RHClosure.no_off_carrier_by_own_criterion_window_remainder_and_twist RHClosure.no_off_carrier_by_own_criterion_window_and_remainder RHClosure.no_off_carrier_by_raw_collision_at_meeting RHClosure.own_ceiling RHClosure.own_ceiling_at_meetings RHClosure.own_raw_ceiling RHClosure.own_raw_ceiling_at_meetings RHClosure.own_raw_ceiling_half RHClosure.own_raw_ceiling_half_at_meetings

#print axioms RHClosure.BY2.le_primeCounting_sq
#print axioms RHClosure.BY2.nth_prime_le_sq
#print axioms RHClosure.BY2.primeAtRank_succ_le_sq
#print axioms RHClosure.BY2.mult_le_log
#print axioms RHClosure.BY2.weight_mul_le
#print axioms RHClosure.BY2.height_ge_of_rank
#print axioms RHClosure.BY2.sqrt_prime_le
#print axioms RHClosure.BY2.weight_sqrt_prime_lt_eps
#print axioms RHClosure.BY2.predecessor_term_norm
#print axioms RHClosure.BY2.weight_pow_lt_eps
#print axioms RHClosure.BY2.term_norm_lt_first_term_param
#print axioms RHClosure.BY2.mirror_height_eq
#print axioms RHClosure.BY2.tower_amplitude_lt_eps
#print axioms RHClosure.BY2.tower_amplitude_lt_first_zero
#print axioms RHClosure.BY2.tower_term_norm_lt_first_term
#print axioms RHClosure.BY2.tsum_norm_others_ge_amplitude_add_first
#print axioms RHClosure.BY2.no_norm_majorant_le_two_amplitude
#print axioms RHClosure.BY2.no_finite_family_recomposes_at_sharedPrime
#print axioms RHClosure.BY2.residual_jump_at_sharedPrime
