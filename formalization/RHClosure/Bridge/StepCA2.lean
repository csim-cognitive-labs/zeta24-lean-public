import Bridge.StepAV
import Bridge.StepBZ1
import Bridge.StepQ
import RHV6Fresh.Terminal.FrequencyCap

/-!
# E527 (CA2) : la Tour dans la fenêtre épinglée aux cassures

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E527_LA_CHAINE_D_ALPOGE_EPINGLEE_A_LA_CASSURE_NOS_CONTRAINTES_EN_PLUS_20261217.md`.
L'existence des données, le reste exact à deux échelles, l'inégalité (⋆), la fenêtre `[t, t²]`, le plafond et le choix du
premier `d` sont de Levent Alpöge avec Claude (paquet externe GRH, Apache 2.0) : ce n'est pas une fermeture
indépendante, et nous ne démontrons pas l'hypothèse de Riemann. Notre part : l'épinglage aux cassures `M_m`, la cellule,
la Tour `K` (hypothèse active, jamais éliminée par absence de porteur), l'enroulement et le premier zéro.
Aucune analyse radiale nouvelle : les lemmes compilés qui en contiennent sont appelés tels quels.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure.CA2

/-! ## B1 : ce que la Tour active apporte dans la fenêtre d'une cassure -/

/-- **B1a.** Le premier zéro canonique est sur la ligne dès que le rang de la Tour est `≥ 1` (type exact de `hist`
au rang `0`). -/
theorem first_zero_on_line (K : RHV6Fresh.OffCarrier) (h : 0 < K.n) :
    rZeroRadialPosition (RHV6Fresh.canonicalMember 0).1 = 1 / 2 :=
  K.hist 0 h

/-- La hauteur du miroir de la Tour (grandeur nommée du seuil). -/
noncomputable def mirrorHeight (K : RHV6Fresh.OffCarrier) : ℝ :=
  rZeroHeight (RHV6Fresh.mirrorMember K.zero).1

/-- **B1b.** Enroulement, rang `m` quelconque : si `2π ≤ T (t_m² − t_m)`, la paire passe à pleine lecture dans la
fenêtre `[t_m, t_m²]` de la cassure `M_m`. -/
theorem mirror_term_re_neg_at_rank (K : RHV6Fresh.OffCarrier) (m : ℕ)
    (hlen : 2 * Real.pi ≤ mirrorHeight K * (alpogeT m ^ 2 - alpogeT m)) :
    ∃ u ∈ Set.Icc (alpogeT m) (alpogeT m ^ 2),
      (nontrivialZeroResidueTerm (Real.exp u) (mirrorIndex K)).re =
        -mirrorWeight K * (Real.exp u) ^ (1 / 2 + K.radialShift) := by
  have hT : 0 < mirrorHeight K := (RHV6Fresh.mirrorMember K.zero).2
  obtain ⟨u, hu, hc⟩ := phase_in_window hT hlen
    (φ := RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ))
  refine ⟨u, hu, ?_⟩
  have him : ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im = mirrorHeight K :=
    RHV6Fresh.zeroPoint_im _
  rw [BW2.residueTerm_re_eq_cos _ (Real.exp_pos u), Real.log_exp, mirrorIndex_re, him, hc]
  unfold mirrorWeight
  ring

/-- **B1b (renvoi).** La version à seuil non explicite de `BZ1`. -/
theorem mirror_term_re_neg_eventually (K : RHV6Fresh.OffCarrier) :
    ∀ᶠ m : ℕ in atTop, ∃ u ∈ Set.Icc (alpogeT m) (alpogeT m ^ 2),
      (nontrivialZeroResidueTerm (Real.exp u) (mirrorIndex K)).re =
        -mirrorWeight K * (Real.exp u) ^ (1 / 2 + K.radialShift) :=
  BZ1.mirror_term_re_neg_in_window_eventually K

/-- Toute cassure est au moins `2` : `t_m ≥ 10⁶ log 2`. -/
theorem two_le_meetingScale (m : ℕ) : (2 : ℝ) ≤ meetingScale m := by
  unfold meetingScale fnPrimeAtRank
  exact_mod_cast (Nat.prime_nth_prime _).two_le

theorem alpogeT_ge (m : ℕ) : 1e6 * Real.log 2 ≤ alpogeT m := by
  unfold alpogeT
  have := Real.log_le_log (by norm_num) (two_le_meetingScale m)
  linarith

/-- **B1c.** Seuil de rang explicite, en la seule grandeur nommée `T = mirrorHeight K` : dès que `2π/T ≤ 10⁶ log 2`,
la paire passe à pleine lecture dans la fenêtre de TOUTE cassure `M_m`, `m ≥ 0` (donc aussi `m = K.n`). -/
theorem mirror_term_re_neg_every_rank (K : RHV6Fresh.OffCarrier)
    (hT : 2 * Real.pi / mirrorHeight K ≤ 1e6 * Real.log 2) (m : ℕ) :
    ∃ u ∈ Set.Icc (alpogeT m) (alpogeT m ^ 2),
      (nontrivialZeroResidueTerm (Real.exp u) (mirrorIndex K)).re =
        -mirrorWeight K * (Real.exp u) ^ (1 / 2 + K.radialShift) := by
  have hT0 : 0 < mirrorHeight K := (RHV6Fresh.mirrorMember K.zero).2
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h1 : 2 ≤ alpogeT m := by have := alpogeT_ge m; nlinarith
  have h2 : 2 * Real.pi ≤ mirrorHeight K * alpogeT m := by
    have := (div_le_iff₀ hT0).1 (hT.trans (alpogeT_ge m))
    linarith
  apply mirror_term_re_neg_at_rank
  nlinarith [mul_nonneg hT0.le (by nlinarith : 0 ≤ alpogeT m ^ 2 - 2 * alpogeT m)]

/-- La hauteur du miroir est celle du zéro de la Tour. -/
theorem mirrorHeight_eq (K : RHV6Fresh.OffCarrier) :
    mirrorHeight K = rZeroHeight (RHV6Fresh.canonicalMember K.n).1 :=
  RHV6Fresh.OffCarrier.mirror_height_eq K

/-- **B1c (explicite en `K.n`).** Plancher inconditionnel de `FrequencyCap.lower_cap` : il existe `A₀ ≥ 1` (absolu)
tel que, si `A₀ log 4 < K.n + 1`, la hauteur du miroir dépasse `1`, donc le seuil `2π/T ≤ 10⁶ log 2` est
satisfait et la pleine lecture a lieu à toutes les cassures. Pour `K.n ≤ A₀ log 4 − 1` (rangs finis non explicités) le
seuil reste conditionné à `2π/T ≤ 10⁶ log 2`. -/
theorem mirror_term_re_neg_every_rank_of_rank (K : RHV6Fresh.OffCarrier) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ((A₀ * Real.log 4 < K.n + 1) →
      ∀ m : ℕ, ∃ u ∈ Set.Icc (alpogeT m) (alpogeT m ^ 2),
        (nontrivialZeroResidueTerm (Real.exp u) (mirrorIndex K)).re =
          -mirrorWeight K * (Real.exp u) ^ (1 / 2 + K.radialShift)) := by
  obtain ⟨A₀, hA, hlow⟩ := RHV6Fresh.lower_cap
  refine ⟨A₀, hA, fun hk m => ?_⟩
  have h1 : ((1 : ℕ) : ℝ) < rZeroHeight (RHV6Fresh.canonicalMember K.n).1 := by
    apply hlow K.n 1
    have : Real.log (((1 : ℕ) : ℝ) + 3) = Real.log 4 := by norm_num
    rw [this]; simpa using hk
  rw [← mirrorHeight_eq] at h1
  have h1' : (1 : ℝ) < mirrorHeight K := by simpa using h1
  apply mirror_term_re_neg_every_rank K _ m
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hT0 : 0 < mirrorHeight K := lt_trans zero_lt_one h1'
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  rw [div_le_iff₀ hT0]
  nlinarith


/-! ## B2 : le dépassement ramené aux cassures -/

/-- Les paramètres de leur chaîne pour `d` de la classe (construction de `classCeiling_by_own_window`). -/
noncomputable def paramsOf (q : ℕ) [NeZero q] (d : Nat.Primes) (h : d = (9240 * q - 1 : ZMod (18480 * q))) :
    Parameters :=
  mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])

/-- Le dépassement de la Tour par le critère d'E500 (sans `classCeiling`), mêmes `ε`, `d` pour toute échelle. -/
theorem excess_own (K : RHV6Fresh.OffCarrier) :
    ∃ ε : ℝ, (0 < ε / 6 ∧ ε < 1 / 100) ∧ ∃ d : Nat.Primes, InClass 1 d ∧
      ∀ A : ℝ, ∃ u : ℝ, A ≤ u ∧
        Real.exp u ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) (Real.exp u) := by
  obtain ⟨ε, hε, h1, h2, h3⟩ := aq_epsilon_data K
  obtain ⟨d, hd, hexc⟩ := offCarrier_excess_own_at_exponent K h1 h2 h3
  refine ⟨ε, hε, d, hd, fun A => ?_⟩
  obtain ⟨x, hx, hlt⟩ := hexc 1 one_pos (max 1 (Real.exp A))
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  rw [one_mul] at hlt
  refine ⟨Real.log x, ?_, by rw [Real.exp_log hx0]; exact hlt⟩
  exact (Real.le_log_iff_exp_le hx0).mpr ((le_max_right _ _).trans hx)


theorem meetingScale_mono : Monotone meetingScale :=
  (strictMono_nat_of_lt_succ meetingScale_lt_succ).monotone

/-- Tout `x ≥ M_{m₀}` est dans une cellule `[M_m, M_{m+1})` de rang `m ≥ m₀`. -/
theorem exists_cell (m₀ : ℕ) {x : ℝ} (hx : meetingScale m₀ ≤ x) :
    ∃ m : ℕ, m₀ ≤ m ∧ meetingScale m ≤ x ∧ x < meetingScale (m + 1) := by
  classical
  have hex : ∃ k, x < meetingScale k := by
    have : Tendsto meetingScale atTop atTop := meetings_tendsto
    exact (this.eventually_gt_atTop x).exists
  set k := Nat.find hex with hk
  have hkP : x < meetingScale k := Nat.find_spec hex
  have hk0 : m₀ < k := by
    by_contra hcon
    push Not at hcon
    have := meetingScale_mono hcon
    linarith
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hnot : ¬ x < meetingScale m := Nat.find_min hex (by omega)
  push Not at hnot
  exact ⟨m, by omega, hnot, hm ▸ hkP⟩

/-- **B2a.** Le dépassement de la Tour, dans une cellule de rang arbitrairement grand (mêmes `ε`, `d` pour tous
les rangs). -/
theorem excess_in_cells (K : RHV6Fresh.OffCarrier) :
    ∃ ε : ℝ, (0 < ε / 6 ∧ ε < 1 / 100) ∧ ∃ d : Nat.Primes, InClass 1 d ∧
      ∀ m₀ : ℕ, ∃ m : ℕ, m₀ ≤ m ∧ ∃ x : ℝ, meetingScale m ≤ x ∧ x < meetingScale (m + 1) ∧
        x ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) x := by
  obtain ⟨ε, hε, d, hd, hex⟩ := excess_own K
  refine ⟨ε, hε, d, hd, fun m₀ => ?_⟩
  have h0 : 0 < meetingScale m₀ := lt_of_lt_of_le one_pos (one_le_meetingScale m₀)
  obtain ⟨u, hu, hlt⟩ := hex (Real.log (meetingScale m₀))
  have hx : meetingScale m₀ ≤ Real.exp u :=
    (Real.log_le_iff_le_exp h0).1 hu
  obtain ⟨m, hm, h1, h2⟩ := exists_cell m₀ hx
  exact ⟨m, hm, Real.exp u, h1, h2, hlt⟩

/-- **B2b.** Dans la cellule de rang `m`, un dépassement en `x` se lit à `M_m` ou à une puissance de premier
STRICTE `p ∈ ]M_m, x]` (jamais à un premier : il n'y a aucun premier dans la cellule), avec la forme exacte au dernier
point de poids. C'est le contenu de `AQ5`, localisé dans la cellule. -/
theorem cell_junction (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {m : ℕ} {x B : ℝ}
    (hcell : meetingScale m ≤ x) (hcell' : x < meetingScale (m + 1))
    (hx1 : 1 ≤ x) (hxk : Real.exp (|(logDerivMean d M 1).re| * (Nat.totient M : ℝ)) ≤ x)
    (hB : 0 ≤ B) (hexc : B < primeError d M x) :
    ((∀ ν : ℕ, meetingScale m < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) ∧
        B < primeError d M (meetingScale m) +
          (1 - meetingScale m / x) * (lambdaSum d M 1 (meetingScale m) - 1 / (Nat.totient M : ℝ))) ∨
    (∃ p : ℕ, meetingScale m < p ∧ (p : ℝ) ≤ x ∧ IsPrimePow p ∧ ¬ p.Prime ∧ (p : ZMod M) = 1 ∧
        lambdaClass d M p ≠ 0 ∧
        (∀ ν : ℕ, (p : ℝ) < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) ∧
        B < primeError d M (p : ℝ) +
          (1 - (p : ℝ) / x) * (lambdaSum d M 1 (p : ℝ) - 1 / (Nat.totient M : ℝ))) := by
  have hm0 : 0 < meetingScale m := lt_of_lt_of_le one_pos (one_le_meetingScale m)
  obtain ⟨p, hp1, hpx, hne, hvan⟩ := excess_witness_has_last_weight_point d M hx1 hxk hB hexc
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hp1)
  by_cases hle : (p : ℝ) ≤ meetingScale m
  · left
    have hvan_m : ∀ ν : ℕ, meetingScale m < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0 :=
      fun ν h1 h2 => hvan ν (lt_of_le_of_lt hle h1) h2
    exact ⟨hvan_m, excess_carried_by_junction d M hm0 hcell hvan_m hexc⟩
  · right
    have hlt : meetingScale m < (p : ℝ) := not_le.1 hle
    obtain ⟨hpp, hpmod⟩ := weight_point_shape d M hne
    refine ⟨p, hlt, hpx, hpp, ?_, hpmod, hne, hvan, excess_carried_by_junction d M hp0 hpx hvan hexc⟩
    intro hprime
    -- un premier `p > M_m` vaut au moins `M_{m+1}` : contradiction avec `p ≤ x < M_{m+1}`
    classical
    have hpn : fnPrimeAtRank (Nat.count Nat.Prime p) = p := Nat.nth_count hprime
    have hmono : StrictMono fnPrimeAtRank := by
      intro a b hab
      unfold fnPrimeAtRank
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime hab
    have hlt' : fnPrimeAtRank (m + 1) < fnPrimeAtRank (Nat.count Nat.Prime p) := by
      rw [hpn]; unfold meetingScale at hlt; exact_mod_cast hlt
    have hc : m + 1 < Nat.count Nat.Prime p := hmono.lt_iff_lt.1 hlt'
    have h3 : fnPrimeAtRank (m + 1 + 1) ≤ fnPrimeAtRank (Nat.count Nat.Prime p) :=
      hmono.monotone (by omega)
    rw [hpn] at h3
    have h4 : meetingScale (m + 1) ≤ (p : ℝ) := by
      unfold meetingScale; exact_mod_cast h3
    linarith

/-- **B2c.** Remontée à l'échelle de base : si aucun poids de classe n'est dans `]M_m, x]`, le dépassement en `x`
(`B < E(x)`) donne le dépassement à `M_m` (`C M_m^θ < E(M_m)`, avec `B = C x^θ`) dès que la partie de pente
`(1 − M_m/x) λ-somme(M_m) − log(x/M_m)/φ` est `≤ C (x^θ − M_m^θ)`. Condition exacte, non réalisée en général. -/
theorem excess_at_base_of_slope (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {p x B B₀ : ℝ}
    (hp : 0 < p) (hpx : p ≤ x)
    (hvan : ∀ ν : ℕ, p < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0)
    (hexc : B < primeError d M x)
    (hslope : (1 - p / x) * lambdaSum d M 1 p - Real.log (x / p) / (Nat.totient M : ℝ) ≤ B - B₀) :
    B₀ < primeError d M p := by
  have := primeError_exact_from_junction d M hp hpx hvan
  linarith

/-! ## B3 : la collision épinglée -/

/-- **B3.** Collision épinglée à une cassure de rang `m ≥ K.n` : le plafond (chaîne à fenêtre, `classCeiling_by_own_window`)
et le dépassement (`offCarrier_excess_own_at_exponent`, via `BZ1.excess_beyond_every_scale`) valent au même `x` de la
cellule `[M_m, M_{m+1})`. La Tour reste une hypothèse active. -/
theorem pinned_collision (K : RHV6Fresh.OffCarrier) :
    ∃ (ε : ℝ) (_ : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (m : ℕ), K.n ≤ m ∧ ∃ x : ℝ,
      meetingScale m ≤ x ∧ x < meetingScale (m + 1) ∧
      primeError d (18480 * 1) x ≤ x ^ (8 * ε + 2⁻¹ - 1) ∧
      x ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) x := by
  obtain ⟨ε, hε, d, hd, hex⟩ := excess_own K
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (classCeiling_by_own_window 1 hε d hd).2
  have h0 : 0 < meetingScale K.n := lt_of_lt_of_le one_pos (one_le_meetingScale K.n)
  obtain ⟨u, hu, hlt⟩ := hex (max (Real.log x₀) (Real.log (meetingScale K.n)))
  have hxM : meetingScale K.n ≤ Real.exp u :=
    (Real.log_le_iff_le_exp h0).1 ((le_max_right _ _).trans hu)
  have hxx : x₀ ≤ Real.exp u := by
    rcases le_or_gt x₀ 0 with h | h
    · exact h.trans (Real.exp_pos u).le
    · exact (Real.log_le_iff_le_exp h).1 ((le_max_left _ _).trans hu)
  obtain ⟨m, hm, h1, h2⟩ := exists_cell K.n hxM
  exact ⟨ε, hε, d, m, hm, Real.exp u, h1, h2, hx₀ _ hxx, hlt⟩

/-- **B3 (conséquence).** La collision épinglée est contradictoire : `False`, sans fermer la Tour par absence de porteur
(la Tour est seulement l'argument qui fournit le dépassement). -/
theorem pinned_collision_false (K : RHV6Fresh.OffCarrier) : False := by
  obtain ⟨ε, _, d, m, _, x, _, _, h1, h2⟩ := pinned_collision K
  exact absurd h1 (not_le.2 h2)


/-- **B3 (avec la chaîne).** Même collision, avec en plus, au même `x`, les données de la chaîne d'Alpöge avec Claude
(`two_scale_chain_core_own_window`) : `D.x = x`, seconde échelle dans `[t, t²]` avec `t = 10⁶ log x`, reste exact à deux
échelles, inégalité (⋆). Rien n'est retiré de leur chaîne ; ce qui s'ajoute est la cellule de `x` et la Tour. -/
theorem pinned_collision_with_chain (K : RHV6Fresh.OffCarrier) :
    ∃ (ε : ℝ) (_ : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (P : Parameters), P.d = d ∧ P.N₀ = 18480 * 1 ∧
      ∃ m : ℕ, K.n ≤ m ∧ ∃ x : ℝ, meetingScale m ≤ x ∧ x < meetingScale (m + 1) ∧
        primeError d (18480 * 1) x ≤ x ^ (8 * ε + 2⁻¹ - 1) ∧
        x ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) x ∧
        ∃ D : Data P, D.x = x ∧
          D.logX₁ ∈ Set.Icc (1e6 * Real.log x) ((1e6 * Real.log x) ^ 2) ∧
          primeError P.d P.N₀ D.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D.x₁
            ≤ Real.exp (-(1e6 * Real.log x)) ∧
          D.remainder = D.a * (#D.thick * (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁)
            + #D.tops * primeError P.d 1 D.x₁) ∧
          D.m * D.remainder ≤ D.logB ^ 2 * D.budget := by
  obtain ⟨ε, hε, d, hd, hex⟩ := excess_own K
  let P : Parameters := paramsOf 1 d hd
  have hceil := ceiling_by_own_window P hε
  have hchain := two_scale_chain_core_own_window P hε
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (hceil.and hchain)
  have h0 : 0 < meetingScale K.n := lt_of_lt_of_le one_pos (one_le_meetingScale K.n)
  obtain ⟨u, hu, hlt⟩ := hex (max (Real.log x₀) (Real.log (meetingScale K.n)))
  have hxM : meetingScale K.n ≤ Real.exp u :=
    (Real.log_le_iff_le_exp h0).1 ((le_max_right _ _).trans hu)
  have hxx : x₀ ≤ Real.exp u := by
    rcases le_or_gt x₀ 0 with h | h
    · exact h.trans (Real.exp_pos u).le
    · exact (Real.log_le_iff_le_exp h).1 ((le_max_left _ _).trans hu)
  obtain ⟨m, hm, h1, h2⟩ := exists_cell K.n hxM
  obtain ⟨hc, D, hD, hw, hwin, hrem, hstar, _⟩ := hx₀ _ hxx
  exact ⟨ε, hε, d, P, rfl, rfl, m, hm, Real.exp u, h1, h2, hc, hlt, D, hD, hw, hwin, hrem, hstar⟩

/-! ## B4 : ce qui manque pour la cellule de rang `K.n` elle-même -/

/-- Plafond valable à partir de la cassure de rang `m` (tout `x ≥ M_m`). Le plafond d'Alpöge avec Claude est
`∀ᶠ x`, seuil `x₀(ε, d)` non lié à `M_m`. -/
def CeilingFromBase (m : ℕ) (ε : ℝ) (d : Nat.Primes) : Prop :=
  ∀ x : ℝ, meetingScale m ≤ x → primeError d (18480 * 1) x ≤ x ^ (8 * ε + 2⁻¹ - 1)

/-- Dépassement dans la cellule de rang `m`. Le dépassement compilé est `∃ᶠ x` (aucune localisation bornée). -/
def ExcessInCell (m : ℕ) (ε : ℝ) (d : Nat.Primes) : Prop :=
  ∃ x : ℝ, meetingScale m ≤ x ∧ x < meetingScale (m + 1) ∧
    x ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) x

/-- **B4.** Ce qui manque pour la collision dans la cellule de rang `K.n` même : un couple `(ε, d)` de la classe pour
lequel le plafond vaut dès `M_{K.n}` ET le dépassement a lieu dans `[M_{K.n}, M_{K.n+1})`. -/
def PinnedCollisionAtOwnRank (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ (ε : ℝ) (d : Nat.Primes), (0 < ε / 6 ∧ ε < 1 / 100) ∧ InClass 1 d ∧
    CeilingFromBase K.n ε d ∧ ExcessInCell K.n ε d

/-- La collision au rang `K.n` entraîne `pinned_collision` avec `m = K.n`. -/
theorem pinned_collision_of_own_rank (K : RHV6Fresh.OffCarrier) (h : PinnedCollisionAtOwnRank K) :
    ∃ (ε : ℝ) (d : Nat.Primes) (x : ℝ), meetingScale K.n ≤ x ∧ x < meetingScale (K.n + 1) ∧
      primeError d (18480 * 1) x ≤ x ^ (8 * ε + 2⁻¹ - 1) ∧
      x ^ (8 * ε + 2⁻¹ - 1) < primeError d (18480 * 1) x := by
  obtain ⟨ε, d, _, _, hc, x, h1, h2, h3⟩ := h
  exact ⟨ε, d, x, h1, h2, hc x h1, h3⟩

/-- Le plafond seul à partir d'un rang : ce que `window_ceiling_eventually`/`classCeiling_by_own_window` donnent
(seuil `x₀` non explicite, donc rang `m` assez grand mais non nommé). -/
theorem ceilingFromBase_eventually {ε : ℝ} (hε : 0 < ε / 6 ∧ ε < 1 / 100) (d : Nat.Primes) (hd : InClass 1 d) :
    ∀ᶠ m : ℕ in atTop, CeilingFromBase m ε d := by
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.1 (classCeiling_by_own_window 1 hε d hd).2
  filter_upwards [meetings_tendsto.eventually_ge_atTop A] with m hm x hx
  exact hA x (hm.trans hx)

end RHClosure.CA2

assert_avoids RHClosure.CA2.pinned_collision : riemannHypothesis RHClosure.own_ceiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line New.grh RHClosure.classCeiling
assert_avoids RHClosure.CA2.pinned_collision_false : riemannHypothesis RHClosure.own_ceiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line New.grh RHClosure.classCeiling
assert_avoids RHClosure.CA2.pinned_collision_with_chain : riemannHypothesis RHClosure.own_ceiling RHClosure.no_off_carrier RHClosure.explicitIndex_on_line New.grh RHClosure.classCeiling

#print axioms RHClosure.CA2.first_zero_on_line
#print axioms RHClosure.CA2.mirror_term_re_neg_at_rank
#print axioms RHClosure.CA2.mirror_term_re_neg_every_rank
#print axioms RHClosure.CA2.mirror_term_re_neg_every_rank_of_rank
#print axioms RHClosure.CA2.exists_cell
#print axioms RHClosure.CA2.excess_in_cells
#print axioms RHClosure.CA2.cell_junction
#print axioms RHClosure.CA2.excess_at_base_of_slope
#print axioms RHClosure.CA2.pinned_collision
#print axioms RHClosure.CA2.pinned_collision_false
#print axioms RHClosure.CA2.pinned_collision_with_chain
#print axioms RHClosure.CA2.pinned_collision_of_own_rank
#print axioms RHClosure.CA2.ceilingFromBase_eventually
