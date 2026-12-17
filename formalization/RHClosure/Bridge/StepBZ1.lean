import Bridge.StepBX1
import Bridge.StepBW2

/-!
# E526 BZ1 : la limite lue dans la fenêtre ouverte au raccord

Types de `LimitFromJunction` et `WindowCollisionAtJunction` : ceux du pré-enregistrement E526 (espace de noms
`RHClosure.BZ1`, seuls les noms qualifiés diffèrent). La Tour `K : RHV6Fresh.OffCarrier` reste une hypothèse active.
La limite est un théorème d'Alpöge avec Claude ; nous ne démontrons pas l'hypothèse de Riemann.
Aucun appel à `no_off_carrier*`, `reference_test`, `q475`. Section Z2b : seul usage de `own_ceiling`.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure.BZ1

/-! ## Types figés -/

/-- La limite à partir du raccord : plafond de la somme lissée sur `[p, ∞)`, sous la position de la Tour. -/
def LimitFromJunction (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ θ C : ℝ, θ < 1 / 2 + K.radialShift ∧
    ∀ x : ℝ, sharedPrime K ≤ x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ θ

/-- Le test de fenêtre : collision dans la fenêtre d'Alpöge ouverte au raccord de `K`. -/
def WindowCollisionAtJunction (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ (ε : ℝ) (d : Nat.Primes) (u : ℝ), u ∈ Set.Icc (alpogeT K.n) (alpogeT K.n ^ 2) ∧
    primeError d (18480 * 1) (Real.exp u) ≤ Real.exp u ^ (8 * ε + 2⁻¹ - 1) ∧
    Real.exp u ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) (Real.exp u)

/-! ## Z1 : la limite depuis le raccord équivaut à la limite partout -/

theorem limitFromJunction_iff (K : RHV6Fresh.OffCarrier) :
    LimitFromJunction K ↔ LimitEverywhereBelowTower K := by
  constructor
  · rintro ⟨θ, C, hθ, h⟩
    obtain ⟨C1, hC1⟩ := RHV6Fresh.one_mem_remainderExponents
    have hp : 1 < sharedPrime K := one_lt_sharedPrime K
    have hp0 : 0 < sharedPrime K := lt_trans zero_lt_one hp
    have hm0 : 0 < min 1 (sharedPrime K ^ θ) :=
      lt_min zero_lt_one (Real.rpow_pos_of_pos hp0 _)
    refine ⟨θ, max C (|C1| * sharedPrime K / min 1 (sharedPrime K ^ θ)), hθ, fun x hx => ?_⟩
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    by_cases hxp : sharedPrime K ≤ x
    · exact (h x hxp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hx0.le _))
    · push Not at hxp
      have hmx : min 1 (sharedPrime K ^ θ) ≤ x ^ θ := by
        rcases le_or_gt 0 θ with hθ0 | hθ0
        · exact (min_le_left _ _).trans (Real.one_le_rpow hx.le hθ0)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos hx0 hxp.le hθ0.le)
      have h1 := hC1 x hx
      rw [Real.rpow_one] at h1
      have h2 : C1 * x ≤ |C1| * sharedPrime K := by
        calc C1 * x ≤ |C1| * x := mul_le_mul_of_nonneg_right (le_abs_self _) hx0.le
          _ ≤ |C1| * sharedPrime K := mul_le_mul_of_nonneg_left hxp.le (abs_nonneg _)
      have h3 : |C1| * sharedPrime K ≤
          (|C1| * sharedPrime K / min 1 (sharedPrime K ^ θ)) * x ^ θ := by
        calc |C1| * sharedPrime K
            = (|C1| * sharedPrime K / min 1 (sharedPrime K ^ θ)) * min 1 (sharedPrime K ^ θ) := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hmx
              (div_nonneg (mul_nonneg (abs_nonneg _) hp0.le) hm0.le)
      have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hx0.le _
      calc ‖RHV6Fresh.smoothedRemainder x‖ ≤ C1 * x := h1
        _ ≤ _ := h2.trans h3
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hxθ
  · rintro ⟨θ, C, hθ, h⟩
    exact ⟨θ, C, hθ, fun x hx => h x (lt_of_lt_of_le (one_lt_sharedPrime K) hx)⟩

/-! ## Z2 : la contradiction par notre chaîne -/

/-- La limite depuis le raccord contredit la Tour active (lecture exacte du terme miroir au premier partagé). -/
theorem junction_contradiction_from (K : RHV6Fresh.OffCarrier) : LimitFromJunction K → False :=
  fun h => junction_contradiction_tower K
    (towerLimitAtJunction_of_limitEverywhere K ((limitFromJunction_iff K).mp h))

/-- La limite d'Alpöge avec Claude (via `own_ceiling`) donne la limite depuis le raccord. Seul usage de `own_ceiling`. -/
theorem limitFromJunction_of_ceiling (K : RHV6Fresh.OffCarrier) : LimitFromJunction K :=
  (limitFromJunction_iff K).mpr (limitEverywhereBelowTower_of_ceiling K)

theorem reference_test_from_junction (K : RHV6Fresh.OffCarrier) : False :=
  junction_contradiction_from K (limitFromJunction_of_ceiling K)

/-! ## Z3 : la fenêtre du raccord -/

/-- Le type écrit tel quel est insatisfiable par lui-même (`A ≤ B ∧ B < A`) : l'obtenir pour `K` revient à
fournir une collision réelle (même `ε`, même `d`, même `u`) ; il n'a pas de contenu autre que cette collision. -/
theorem windowCollisionAtJunction_iff_false (K : RHV6Fresh.OffCarrier) :
    WindowCollisionAtJunction K ↔ False :=
  ⟨fun ⟨_, _, _, _, h1, h2⟩ => absurd h1 (not_le.mpr h2), False.elim⟩

/-- La collision dans la fenêtre du rang `m` (le type de `WindowCollisionAtJunction` pour `m = K.n`). -/
def WindowCollisionAt (m : ℕ) : Prop :=
  ∃ (ε : ℝ) (d : Nat.Primes) (u : ℝ), u ∈ Set.Icc (alpogeT m) (alpogeT m ^ 2) ∧
    primeError d (18480 * 1) (Real.exp u) ≤ Real.exp u ^ (8 * ε + 2⁻¹ - 1) ∧
    Real.exp u ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) (Real.exp u)

theorem windowCollisionAtJunction_iff_at (K : RHV6Fresh.OffCarrier) :
    WindowCollisionAtJunction K ↔ WindowCollisionAt K.n := Iff.rfl

/-- (i-a) Le plafond de leur théorème vaut sur toute la fenêtre `[t_m, t_m²]` dès que `m` est assez grand
(seuil non explicite, indépendant de la Tour). -/
theorem window_ceiling_eventually (q : ℕ) [NeZero q] {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100)
    (d : Nat.Primes) (hd : InClass q d) :
    ∀ᶠ m : ℕ in atTop, ∀ u ∈ Set.Icc (alpogeT m) (alpogeT m ^ 2),
      primeError d (18480 * q) (Real.exp u) ≤ Real.exp u ^ (8 * ε + 2⁻¹ - 1) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp (classCeiling q hε d hd).2
  filter_upwards [(Real.tendsto_exp_atTop.comp alpogeT_tendsto).eventually_ge_atTop A] with m hm u hu
  exact hA _ (hm.trans (Real.exp_le_exp.mpr hu.1))

/-- (i-b) Le dépassement au-delà de toute échelle, avec `ε` et `d` fixés par la Tour (non par `m`). -/
theorem excess_beyond_every_scale (K : RHV6Fresh.OffCarrier) :
    ∃ ε : ℝ, (0 < ε / 6 ∧ ε < 1 / 100) ∧ ∃ d : Nat.Primes, InClass 1 d ∧
      ∀ A : ℝ, ∃ u : ℝ, A ≤ u ∧
        Real.exp u ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) (Real.exp u) := by
  obtain ⟨ε, hε, d, hd, hex⟩ := OffCarrier_excess_after_sharedPrime K
  refine ⟨ε, hε, d, hd, fun A => ?_⟩
  obtain ⟨x, hAx, _, hx⟩ := hex (max 1 (Real.exp A))
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hAx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  refine ⟨Real.log x, ?_, by rwa [Real.exp_log hx0]⟩
  exact (Real.le_log_iff_exp_le hx0).mpr ((le_max_right _ _).trans hAx)

/-- (i-c) Collision, uniforme en l'échelle : mêmes `ε`, `d` (fixés par la Tour), et pour toute borne `A`, un
`u ≥ A` où la somme est sous le plafond et au-dessus. Localisation : bornée par le bas seulement. -/
theorem collision_beyond_every_scale (K : RHV6Fresh.OffCarrier) :
    ∃ ε : ℝ, (0 < ε / 6 ∧ ε < 1 / 100) ∧ ∃ d : Nat.Primes, InClass 1 d ∧
      ∀ A : ℝ, ∃ u : ℝ, A ≤ u ∧
        primeError d (18480 * 1) (Real.exp u) ≤ Real.exp u ^ (8 * ε + 2⁻¹ - 1) ∧
        Real.exp u ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) (Real.exp u) := by
  obtain ⟨ε, hε, d, hd, hex⟩ := excess_beyond_every_scale K
  obtain ⟨A0, hA0⟩ := eventually_atTop.mp (classCeiling 1 hε d hd).2
  refine ⟨ε, hε, d, hd, fun A => ?_⟩
  obtain ⟨u, hu, hlt⟩ := hex (max A (Real.log (max A0 1)))
  refine ⟨u, (le_max_left _ _).trans hu, hA0 _ ?_, hlt⟩
  have h1 : Real.log (max A0 1) ≤ u := (le_max_right _ _).trans hu
  have h2 : max A0 1 ≤ Real.exp u :=
    (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).mp h1
  exact (le_max_left _ _).trans h2

/-- (i-d) Pour la Tour `K` : collision en un `u ≥ t_{K.n}` (début de la fenêtre du raccord, sans borne
supérieure `u ≤ t_{K.n}²`). -/
def CollisionBeyondWindowStart (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ (ε : ℝ) (d : Nat.Primes) (u : ℝ), alpogeT K.n ≤ u ∧
    primeError d (18480 * 1) (Real.exp u) ≤ Real.exp u ^ (8 * ε + 2⁻¹ - 1) ∧
    Real.exp u ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) (Real.exp u)

theorem collisionBeyondWindowStart (K : RHV6Fresh.OffCarrier) : CollisionBeyondWindowStart K := by
  obtain ⟨ε, _, d, _, h⟩ := collision_beyond_every_scale K
  obtain ⟨u, hu, h1, h2⟩ := h (alpogeT K.n)
  exact ⟨ε, d, u, hu, h1, h2⟩

/-! ### Les fenêtres `[t_m, t_m²]` se recouvrent : toute grande valeur de `u` est dans une fenêtre -/

theorem alpogeT_strictMono : StrictMono alpogeT := by
  intro a b hab
  have h1 : fnPrimeAtRank (a + 1) < fnPrimeAtRank (b + 1) := by
    unfold fnPrimeAtRank
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have h2 : meetingScale a < meetingScale b := by
    unfold meetingScale; exact_mod_cast h1
  have h3 : 0 < meetingScale a := by
    unfold meetingScale
    exact_mod_cast (thm_primeAtRank_isPrime (a + 1)).pos
  unfold alpogeT
  exact mul_lt_mul_of_pos_left (Real.log_lt_log h3 h2) (by norm_num)

/-- Postulat de Bertrand sur les rangs consécutifs de premiers. -/
theorem nth_prime_succ_le_two_mul (k : ℕ) : fnPrimeAtRank (k + 1) ≤ 2 * fnPrimeAtRank k := by
  have hk : fnPrimeAtRank k ≠ 0 := (thm_primeAtRank_isPrime k).ne_zero
  obtain ⟨P, hP, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (fnPrimeAtRank k) hk
  have hcount : Nat.nth Nat.Prime (Nat.count Nat.Prime P) = P := Nat.nth_count hP
  have hsm := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
  have hkj : k < Nat.count Nat.Prime P := by
    rw [← hsm.lt_iff_lt, hcount]
    exact hlt
  have : Nat.nth Nat.Prime (k + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime P) :=
    hsm.monotone (by omega)
  unfold fnPrimeAtRank
  rw [hcount] at this
  exact this.trans hle

theorem alpogeT_succ_le (m : ℕ) : alpogeT (m + 1) ≤ alpogeT m + 1e6 * Real.log 2 := by
  have h1 : (meetingScale (m + 1)) ≤ 2 * meetingScale m := by
    unfold meetingScale
    exact_mod_cast nth_prime_succ_le_two_mul (m + 1)
  have h3 : 0 < meetingScale m := by
    unfold meetingScale
    exact_mod_cast (thm_primeAtRank_isPrime (m + 1)).pos
  have h4 : 0 < meetingScale (m + 1) := by
    unfold meetingScale
    exact_mod_cast (thm_primeAtRank_isPrime (m + 1 + 1)).pos
  unfold alpogeT
  have := Real.log_le_log h4 h1
  rw [Real.log_mul (by norm_num) h3.ne'] at this
  nlinarith

/-- (i-e) Toute valeur `u` assez grande est dans une fenêtre `[t_m, t_m²]`, pour un `m ≥ m₀`. -/
theorem exists_window_containing (m₀ : ℕ) :
    ∃ N : ℕ, ∀ u : ℝ, alpogeT N ≤ u → ∃ m : ℕ, m₀ ≤ m ∧ u ∈ Set.Icc (alpogeT m) (alpogeT m ^ 2) := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (alpogeT_tendsto.eventually_ge_atTop (1e6 * Real.log 2 + 1))
  refine ⟨max m₀ N₁, fun u hu => ?_⟩
  classical
  have hex : ∃ k, u < alpogeT k :=
    (alpogeT_tendsto.eventually_gt_atTop u).exists
  set k := Nat.find hex with hk
  have hkP : u < alpogeT k := Nat.find_spec hex
  have hk0 : max m₀ N₁ < k := by
    by_contra hcon
    push Not at hcon
    have : alpogeT k ≤ alpogeT (max m₀ N₁) := alpogeT_strictMono.monotone hcon
    linarith
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hmN : max m₀ N₁ ≤ m := by omega
  have hnot : ¬ u < alpogeT m := Nat.find_min hex (by omega)
  push Not at hnot
  refine ⟨m, (le_max_left _ _).trans hmN, hnot, ?_⟩
  have h1 : 1e6 * Real.log 2 + 1 ≤ alpogeT m := hN₁ m ((le_max_right _ _).trans hmN)
  have h2 := alpogeT_succ_le m
  have hl : 0 ≤ 1e6 * Real.log 2 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    positivity
  rw [hm] at hkP
  nlinarith

/-- (i-f) Collision dans une fenêtre `[t_m, t_m²]` pour une infinité de rangs `m` (et non le seul `m = K.n`). -/
theorem collision_in_infinitely_many_windows (K : RHV6Fresh.OffCarrier) :
    ∀ m₀ : ℕ, ∃ m : ℕ, m₀ ≤ m ∧ WindowCollisionAt m := by
  intro m₀
  obtain ⟨N, hN⟩ := exists_window_containing m₀
  obtain ⟨ε, _, d, _, h⟩ := collision_beyond_every_scale K
  obtain ⟨u, hu, h1, h2⟩ := h (alpogeT N)
  obtain ⟨m, hm, hmem⟩ := hN u hu
  exact ⟨m, hm, ε, d, u, hmem, h1, h2⟩

/-- Les deux énoncés manquants pour le rang `m = K.n` (non obtenus ; définitions nommées, non supposées). -/
def WindowCeilingAtJunction (K : RHV6Fresh.OffCarrier) (ε : ℝ) (d : Nat.Primes) : Prop :=
  ∀ u ∈ Set.Icc (alpogeT K.n) (alpogeT K.n ^ 2),
    primeError d (18480 * 1) (Real.exp u) ≤ Real.exp u ^ (8 * ε + 2⁻¹ - 1)

def WindowExcessAtJunction (K : RHV6Fresh.OffCarrier) (ε : ℝ) (d : Nat.Primes) : Prop :=
  ∃ u ∈ Set.Icc (alpogeT K.n) (alpogeT K.n ^ 2),
    Real.exp u ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) (Real.exp u)

/-- Ces deux énoncés (mêmes `ε`, `d`) donnent exactement `WindowCollisionAtJunction K`. -/
theorem windowCollision_of_ceiling_and_excess (K : RHV6Fresh.OffCarrier) (ε : ℝ) (d : Nat.Primes)
    (hc : WindowCeilingAtJunction K ε d) (he : WindowExcessAtJunction K ε d) :
    WindowCollisionAtJunction K := by
  obtain ⟨u, hu, hlt⟩ := he
  exact ⟨ε, d, u, hu, hc u hu, hlt⟩

/-! ## Z4 : phase et amplitude du miroir dans la fenêtre du raccord -/

/-- La condition de longueur `2π ≤ T (t² − t)` pour la Tour `K` (non démontrée : aucune minoration de hauteur
dans le corpus ; hypothèse nommée). -/
def WindowLengthAtJunction (K : RHV6Fresh.OffCarrier) : Prop :=
  2 * Real.pi ≤ ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im *
    (alpogeT K.n ^ 2 - alpogeT K.n)

/-- Suffisant : `2 ≤ t` et `2π ≤ T t`. -/
theorem windowLength_of_le (K : RHV6Fresh.OffCarrier) (h2 : 2 ≤ alpogeT K.n)
    (h : 2 * Real.pi ≤ ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im * alpogeT K.n) :
    WindowLengthAtJunction K := by
  have hT := BW2.mirror_im_pos K
  unfold WindowLengthAtJunction
  nlinarith [mul_nonneg hT.le (by nlinarith : 0 ≤ alpogeT K.n ^ 2 - 2 * alpogeT K.n)]

/-- Phase alignée (signe moins) : dans la fenêtre du raccord, la partie réelle du terme du miroir vaut
`− w · (e^u)^{1/2+δ}`. -/
theorem mirror_term_re_neg_in_window (K : RHV6Fresh.OffCarrier) (hlen : WindowLengthAtJunction K) :
    ∃ u ∈ Set.Icc (alpogeT K.n) (alpogeT K.n ^ 2),
      (nontrivialZeroResidueTerm (Real.exp u) (mirrorIndex K)).re =
        -mirrorWeight K * (Real.exp u) ^ (1 / 2 + K.radialShift) := by
  have hT := BW2.mirror_im_pos K
  obtain ⟨u, hu, hc⟩ := phase_in_window hT hlen
    (φ := RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ))
  refine ⟨u, hu, ?_⟩
  rw [BW2.residueTerm_re_eq_cos _ (Real.exp_pos u), Real.log_exp, mirrorIndex_re, hc]
  unfold mirrorWeight
  ring

/-- Phase opposée (signe plus). -/
theorem mirror_term_re_pos_in_window (K : RHV6Fresh.OffCarrier) (hlen : WindowLengthAtJunction K) :
    ∃ u ∈ Set.Icc (alpogeT K.n) (alpogeT K.n ^ 2),
      (nontrivialZeroResidueTerm (Real.exp u) (mirrorIndex K)).re =
        mirrorWeight K * (Real.exp u) ^ (1 / 2 + K.radialShift) := by
  have hT := BW2.mirror_im_pos K
  obtain ⟨u, hu, hc⟩ := phase_in_window hT hlen
    (φ := RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) + Real.pi)
  refine ⟨u, hu, ?_⟩
  have hc' : Real.cos (((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im * u -
      RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ)) = -1 := by
    have h := hc
    rw [show ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im * u -
        (RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) + Real.pi) =
        (((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im * u -
          RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ)) - Real.pi by ring,
      Real.cos_sub_pi] at h
    linarith
  rw [BW2.residueTerm_re_eq_cos _ (Real.exp_pos u), Real.log_exp, mirrorIndex_re, hc']
  unfold mirrorWeight
  ring

/-- Version sans hypothèse de longueur : pour `m` assez grand, la fenêtre du rang `m` contient un `u` à phase
alignée (même énoncé que `mirror_phase_in_alpoge_window`, lu sur le terme). -/
theorem mirror_term_re_neg_in_window_eventually (K : RHV6Fresh.OffCarrier) :
    ∀ᶠ m : ℕ in atTop, ∃ u ∈ Set.Icc (alpogeT m) (alpogeT m ^ 2),
      (nontrivialZeroResidueTerm (Real.exp u) (mirrorIndex K)).re =
        -mirrorWeight K * (Real.exp u) ^ (1 / 2 + K.radialShift) := by
  have hT := BW2.mirror_im_pos K
  have hT' : 0 < rZeroHeight (RHV6Fresh.mirrorMember K.zero).1 := (RHV6Fresh.mirrorMember K.zero).2
  filter_upwards [mirror_phase_in_alpoge_window K
    (RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ))] with m hm
  obtain ⟨u, hu, hc⟩ := hm
  refine ⟨u, hu, ?_⟩
  have him : ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im =
      rZeroHeight (RHV6Fresh.mirrorMember K.zero).1 := RHV6Fresh.zeroPoint_im _
  rw [BW2.residueTerm_re_eq_cos _ (Real.exp_pos u), Real.log_exp, mirrorIndex_re, him, hc]
  unfold mirrorWeight
  ring

end RHClosure.BZ1

open RHClosure in
section
assert_avoids RHClosure.BZ1.limitFromJunction_iff : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling RHClosure.classCeiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test
assert_avoids RHClosure.BZ1.junction_contradiction_from : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling RHClosure.classCeiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test
assert_avoids RHClosure.BZ1.collision_beyond_every_scale : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.no_off_carrier_by_collision_after_sharedPrime
assert_avoids RHClosure.BZ1.collision_in_infinitely_many_windows : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.no_off_carrier_by_collision_after_sharedPrime
assert_avoids RHClosure.BZ1.window_ceiling_eventually : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test
assert_avoids RHClosure.BZ1.mirror_term_re_neg_in_window : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling RHClosure.classCeiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test
assert_avoids RHClosure.BZ1.mirror_term_re_pos_in_window : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling RHClosure.classCeiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test
assert_avoids RHClosure.BZ1.mirror_term_re_neg_in_window_eventually : New.grh riemannHypothesis RiemannHypothesis RHClosure.own_ceiling RHClosure.classCeiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test
end

#print axioms RHClosure.BZ1.limitFromJunction_iff
#print axioms RHClosure.BZ1.junction_contradiction_from
#print axioms RHClosure.BZ1.limitFromJunction_of_ceiling
#print axioms RHClosure.BZ1.reference_test_from_junction
#print axioms RHClosure.BZ1.window_ceiling_eventually
#print axioms RHClosure.BZ1.collision_beyond_every_scale
#print axioms RHClosure.BZ1.collisionBeyondWindowStart
#print axioms RHClosure.BZ1.exists_window_containing
#print axioms RHClosure.BZ1.collision_in_infinitely_many_windows
#print axioms RHClosure.BZ1.windowCollision_of_ceiling_and_excess
#print axioms RHClosure.BZ1.mirror_term_re_neg_in_window
#print axioms RHClosure.BZ1.mirror_term_re_pos_in_window
#print axioms RHClosure.BZ1.mirror_term_re_neg_in_window_eventually
