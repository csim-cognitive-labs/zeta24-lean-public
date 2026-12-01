import Bridge.StepO

/-!
# E490 : convexité de la somme, variation entre deux rencontres, plafond à toute échelle par les écarts en puissance

La somme `primeError`, le plafond (`classCeiling`) et le critère de Landau (`not_classCeiling_of_zero`) sont de
Alpöge avec Claude (paquet externe `GRH`, Apache 2.0). Notre part :

* P1 : la somme `x·R(x) + x·log x/φ(M) + x·c` est une somme finie `Σ λ(ν)(x/ν − 1)⁺` (réécriture de leur
  `primeError_eq_sum`, `x ≤ A` entier) ;
* P2 : elle est convexe sur `]0, ∞[` (chaque terme est positif fois une partie positive d'une fonction affine) ;
* P3 : inégalité de corde pour `t·log t` (concavité de `t·log t − t²/(2a)` sur `[a, ∞[`), constante `1/8` ;
* P4 : entre deux échelles `a < b`, `R(x) ≤ max(R(a), R(b)) + (b − a)²/(8 φ(M) a²)` ;
* P5 : plafond aux rencontres + écarts de rencontres `≤ M_n^θ` avec `2θ − 1 ≤ β` donnent le plafond à toute
  échelle, avec exposant `β' − 1` pour tout `β' > β` ;
* P6 : un zéro de `entireL χ` de partie réelle `> max(1/2, 2θ − 1)` est impossible sous l'hypothèse sur les écarts.

Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- La partie positive réelle est le sup avec zéro (définition). -/
theorem posPart_real_eq (t : ℝ) : t⁺ = t ⊔ 0 := rfl

/-- La partie positive commute à la multiplication par un réel positif. -/
theorem posPart_mul_of_nonneg' {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : (c * t)⁺ = c * t⁺ := by
  rcases le_total 0 t with ht | ht
  · rw [posPart_real_eq, posPart_real_eq, sup_eq_left.2 ht, sup_eq_left.2 (mul_nonneg hc ht)]
  · have h0 : c * t ≤ 0 := by
      have := mul_nonneg hc (neg_nonneg.2 ht)
      linarith
    rw [posPart_real_eq, posPart_real_eq, sup_eq_right.2 ht, sup_eq_right.2 h0, mul_zero]

/-- Convexité de la partie positive, sous forme d'inégalité de combinaison convexe. -/
theorem posPart_convex_aux (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * u + b * v)⁺ ≤ a * u⁺ + b * v⁺ := by
  rw [posPart_real_eq (a * u + b * v)]
  exact sup_le
    (add_le_add (mul_le_mul_of_nonneg_left (le_posPart u) ha) (mul_le_mul_of_nonneg_left (le_posPart v) hb))
    (add_nonneg (mul_nonneg ha (posPart_nonneg u)) (mul_nonneg hb (posPart_nonneg v)))

/-- Chaque rencontre `M_n` est `≥ 1`. -/
theorem one_le_meetingScale (n : ℕ) : (1 : ℝ) ≤ meetingScale n := by
  unfold meetingScale fnPrimeAtRank
  exact_mod_cast (Nat.prime_nth_prime _).one_lt.le

/-- **P1.** La somme multipliée par `x`, avec ses deux termes affines-logarithmiques, est une somme finie
`Σ λ(ν)(x/ν − 1)⁺` (leur `primeError_eq_sum`, remise à l'échelle `A/x`). -/
theorem primeErrorHat_eq_sum (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ) {x : ℝ} (hx : 0 < x)
    (hxA : x ≤ A) :
    x * primeError d M x + x * Real.log x / (Nat.totient M : ℝ) + x * (logDerivMean d M 1).re =
      ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (x / ν - 1)⁺ := by
  have hA : (0 : ℝ) < A := hx.trans_le hxA
  have hAne : (A : ℝ) ≠ 0 := hA.ne'
  have hxne : x ≠ 0 := hx.ne'
  rw [primeError_eq_sum (d := d) (M := M) A hx hxA]
  have key : ∀ ν ∈ Icc 1 A, x * (lambdaClass d M ν * ((A : ℝ) / ν - A / x)⁺ / A) =
      lambdaClass d M ν * (x / ν - 1)⁺ := by
    intro ν hν'
    have hν : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Finset.mem_Icc.1 hν').1; omega)
    have h1 : (A : ℝ) / ν - A / x = (A / x) * (x / ν - 1) := by
      first | (field_simp; ring1) | field_simp
    rw [h1, posPart_mul_of_nonneg' (div_nonneg hA.le hx.le)]
    first | (field_simp; ring1) | field_simp
  have hs : x * (∑ ν ∈ Icc 1 A, lambdaClass d M ν * ((A : ℝ) / ν - A / x)⁺ / A) =
      ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (x / ν - 1)⁺ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl key
  linear_combination hs

/-- **P2.** La somme `x·R(x) + x·log x/φ(M) + x·c` est convexe sur `]0, ∞[`. -/
theorem primeErrorHat_convexOn (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ x * primeError d M x + x * Real.log x / (Nat.totient M : ℝ) +
      x * (logDerivMean d M 1).re) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  simp only [smul_eq_mul]
  have hm : 0 < min x y := lt_min hx0 hy0
  have hz0 : 0 < a * x + b * y := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_left x y) ha
    have h2 := mul_le_mul_of_nonneg_left (min_le_right x y) hb
    have h3 : a * min x y + b * min x y = min x y := by rw [← add_mul, hab, one_mul]
    linarith
  have hzmax : a * x + b * y ≤ max x y := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_left x y) ha
    have h2 := mul_le_mul_of_nonneg_left (le_max_right x y) hb
    have h3 : a * max x y + b * max x y = max x y := by rw [← add_mul, hab, one_mul]
    linarith
  have hAmax : max x y ≤ ((⌈max x y⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have e1 := primeErrorHat_eq_sum d M ⌈max x y⌉₊ hz0 (hzmax.trans hAmax)
  have e2 := primeErrorHat_eq_sum d M ⌈max x y⌉₊ hx0 ((le_max_left x y).trans hAmax)
  have e3 := primeErrorHat_eq_sum d M ⌈max x y⌉₊ hy0 ((le_max_right x y).trans hAmax)
  rw [e1, e2, e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  have hl := (lambdaClass_nonneg_and_abs_le d M ν).1
  have hid : (a * x + b * y) / ν - 1 = a * (x / ν - 1) + b * (y / ν - 1) := by
    calc (a * x + b * y) / ν - 1 = a * (x / ν) + b * (y / ν) - (a + b) := by rw [hab]; ring
      _ = a * (x / ν - 1) + b * (y / ν - 1) := by ring
  rw [hid]
  calc lambdaClass d M ν * (a * (x / ν - 1) + b * (y / ν - 1))⁺
      ≤ lambdaClass d M ν * (a * (x / ν - 1)⁺ + b * (y / ν - 1)⁺) :=
        mul_le_mul_of_nonneg_left (posPart_convex_aux a b _ _ ha hb) hl
    _ = a * (lambdaClass d M ν * (x / ν - 1)⁺) + b * (lambdaClass d M ν * (y / ν - 1)⁺) := by ring

/-- Poids de corde : pour `a ≤ x ≤ b`, `s = (b − x)/(b − a)` et `t = (x − a)/(b − a)`. -/
theorem chord_weights {a b x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ s * a + t * b = x ∧
      s * (a * a) + t * (b * b) - x * x = (b - x) * (x - a) ∧
      ∀ P Q : ℝ, ((b - x) * P + (x - a) * Q) / (b - a) = s * P + t * Q := by
  have hw : b - a ≠ 0 := (sub_pos.2 hab).ne'
  refine ⟨(b - x) / (b - a), (x - a) / (b - a), div_nonneg (by linarith) (sub_pos.2 hab).le,
    div_nonneg (by linarith) (sub_pos.2 hab).le, ?_, ?_, ?_, ?_⟩
  · rw [← add_div, show b - x + (x - a) = b - a by ring, div_self hw]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
    ring
  · have h : (b - x) / (b - a) * (a * a) + (x - a) / (b - a) * (b * b) = x * x + (b - x) * (x - a) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
      ring
    linarith
  · intro P Q
    ring

/-- **P3.** Inégalité de corde pour `t·log t` : l'écart à la corde est `≤ (b − a)²/(8a)`. -/
theorem chord_mul_log_le {a b x : ℝ} (ha : 0 < a) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    ((b - x) * (a * Real.log a) + (x - a) * (b * Real.log b)) / (b - a) - x * Real.log x ≤
      (b - a) ^ 2 / (8 * a) := by
  obtain ⟨hax, hxb⟩ := hx
  obtain ⟨s, t, hs0, ht0, hst, hxe, hv, hch⟩ := chord_weights hab hax hxb
  have hane : a ≠ 0 := ha.ne'
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 1 / (2 * a) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hka : (2 * k) * a = 1 := by rw [hk]; field_simp
  have hD : ∀ u : ℝ, 0 < u → HasDerivAt (fun y : ℝ ↦ y * Real.log y - k * (y * y))
      (Real.log u + 1 - k * (1 * u + u * 1)) u := fun u hu ↦
    (Real.hasDerivAt_mul_log hu.ne').sub (((hasDerivAt_id' u).mul (hasDerivAt_id' u)).const_mul k)
  have hconc : ConcaveOn ℝ (Set.Ici a) (fun y : ℝ ↦ y * Real.log y - k * (y * y)) := by
    apply AntitoneOn.concaveOn_of_deriv (convex_Ici a)
    · exact Continuous.continuousOn
        (Real.continuous_mul_log.sub (continuous_const.mul (continuous_id.mul continuous_id)))
    · rw [interior_Ici]
      intro u hu
      exact (hD u (ha.trans (Set.mem_Ioi.1 hu))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro u hu v hv' huv
      have hau : a < u := Set.mem_Ioi.1 hu
      have hu0 : 0 < u := ha.trans hau
      have hv0 : 0 < v := ha.trans (Set.mem_Ioi.1 hv')
      rw [(hD u hu0).deriv, (hD v hv0).deriv]
      have h1 : Real.log v - Real.log u ≤ v / u - 1 := by
        rw [← Real.log_div hv0.ne' hu0.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
      have h2 : v / u - 1 ≤ (v - u) / a := by
        have e : (v - u) / u = v / u - 1 := by rw [sub_div, div_self hu0.ne']
        rw [← e]
        exact div_le_div_of_nonneg_left (by linarith) ha hau.le
      have h3 : (v - u) / a = 2 * k * (v - u) := by
        rw [div_eq_iff hane]
        linear_combination (-(v - u)) * hka
      linarith
  have h := hconc.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hab.le) hs0 ht0 hst
  simp only [smul_eq_mul] at h
  rw [hxe] at h
  rw [hch (a * Real.log a) (b * Real.log b)]
  have hq : (b - x) * (x - a) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (a + b - 2 * x)]
  have hkq : k * ((b - x) * (x - a)) ≤ k * ((b - a) ^ 2 / 4) := mul_le_mul_of_nonneg_left hq hk0.le
  have hkv : k * (s * (a * a) + t * (b * b) - x * x) = k * ((b - x) * (x - a)) := by rw [hv]
  have hfin : k * ((b - a) ^ 2 / 4) = (b - a) ^ 2 / (8 * a) := by
    rw [hk]
    first | ring1 | (field_simp; ring1) | field_simp
  linarith

/-- **P4.** Entre deux échelles `a < b`, la somme ne dépasse pas le max des deux extrémités de plus
`(b − a)²/(8 φ(M) a²)`. -/
theorem primeError_le_max_add_sq (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {a b x : ℝ} (ha : 0 < a)
    (hab : a < b) (hx : x ∈ Set.Icc a b) :
    primeError d M x ≤ max (primeError d M a) (primeError d M b) +
      (b - a) ^ 2 / (8 * (Nat.totient M : ℝ) * a ^ 2) := by
  obtain ⟨hax, hxb⟩ := hx
  have hx0 : 0 < x := ha.trans_le hax
  have hb0 : 0 < b := ha.trans hab
  have hφ : (1 : ℝ) ≤ (Nat.totient M : ℝ) :=
    Nat.one_le_cast.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _)))
  have hφ0 : 0 < (Nat.totient M : ℝ) := lt_of_lt_of_le one_pos hφ
  have hane : a ≠ 0 := ha.ne'
  have hφne : (Nat.totient M : ℝ) ≠ 0 := hφ0.ne'
  obtain ⟨s, t, hs0, ht0, hst, hxe, hv, hch⟩ := chord_weights hab hax hxb
  have hconv := (primeErrorHat_convexOn d M).2 (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hb0) hs0 ht0 hst
  simp only [smul_eq_mul, div_eq_mul_inv] at hconv
  rw [hxe] at hconv
  have hP3 := chord_mul_log_le ha hab ⟨hax, hxb⟩
  rw [hch (a * Real.log a) (b * Real.log b)] at hP3
  have hlog : (s * (a * Real.log a) + t * (b * Real.log b) - x * Real.log x) * (Nat.totient M : ℝ)⁻¹ ≤
      ((b - a) ^ 2 / (8 * a)) * (Nat.totient M : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right hP3 (inv_nonneg.2 hφ0.le)
  set m := max (primeError d M a) (primeError d M b) with hm
  have hRa : primeError d M a ≤ m := le_max_left _ _
  have hRb : primeError d M b ≤ m := le_max_right _ _
  have h1 : s * (a * primeError d M a) ≤ s * (a * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRa ha.le) hs0
  have h2 : t * (b * primeError d M b) ≤ t * (b * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRb hb0.le) ht0
  have hmx : s * (a * m) + t * (b * m) = x * m := by rw [← hxe]; ring
  have hc : s * (a * (logDerivMean d M 1).re) + t * (b * (logDerivMean d M 1).re) =
      x * (logDerivMean d M 1).re := by rw [← hxe]; ring
  have hX : x * primeError d M x ≤ x * m + ((b - a) ^ 2 / (8 * a)) * (Nat.totient M : ℝ)⁻¹ := by
    linarith
  have hT0 : 0 ≤ (b - a) ^ 2 / (8 * (Nat.totient M : ℝ) * a ^ 2) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hEq : ((b - a) ^ 2 / (8 * a)) * (Nat.totient M : ℝ)⁻¹ =
      a * ((b - a) ^ 2 / (8 * (Nat.totient M : ℝ) * a ^ 2)) := by
    first | (field_simp; ring1) | field_simp | ring1
  have hxa := mul_le_mul_of_nonneg_right hax hT0
  have hfin : x * primeError d M x ≤ x * (m + (b - a) ^ 2 / (8 * (Nat.totient M : ℝ) * a ^ 2)) := by
    linarith
  exact le_of_mul_le_mul_left hfin hx0

/-- **P5.** Plafond aux rencontres (exposant `β − 1`) et écarts de rencontres `≤ M_n^θ`, `2θ − 1 ≤ β` :
plafond à toute échelle, d'exposant `β' − 1` pour tout `β' > β`. -/
theorem ceiling_everywhere_of_meetings_and_power_gaps (q : ℕ) [NeZero q] {β β' θ : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hββ' : β < β') (hθ : 2 * θ - 1 ≤ β) (d : Nat.Primes)
    (hc : ∀ᶠ n : ℕ in atTop, primeError d (18480 * q) (meetingScale n) ≤ meetingScale n ^ (β - 1))
    (hg : ∀ᶠ n : ℕ in atTop, meetingScale (n + 1) - meetingScale n ≤ meetingScale n ^ θ) :
    ∀ᶠ x in atTop, primeError d (18480 * q) x ≤ x ^ (β' - 1) := by
  obtain ⟨N₁, hN⟩ := eventually_atTop.1 (hc.and hg)
  have ev2 : ∀ᶠ x : ℝ in atTop, 4 ≤ x ^ (β' - β) :=
    (tendsto_rpow_atTop (sub_pos.2 hββ')).eventually_ge_atTop 4
  filter_upwards [eventually_gt_atTop (meetingScale N₁), ev2] with x hx1 hx2
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hMpos : ∀ n : ℕ, (0 : ℝ) < meetingScale n := fun n ↦ by
    unfold meetingScale fnPrimeAtRank
    exact_mod_cast (Nat.prime_nth_prime _).pos
  have hx0 : 0 < x := (hMpos N₁).trans hx1
  have hlarge : N₁ + 1 < Nat.count Nat.Prime ⌈x⌉₊ := by
    rw [Nat.lt_nth_iff_count_lt hinf]
    have : (Nat.nth Nat.Prime (N₁ + 1) : ℝ) < x := hx1
    exact Nat.lt_ceil.2 this
  obtain ⟨n, hn⟩ : ∃ n, Nat.count Nat.Prime ⌈x⌉₊ = n + 1 + 1 := ⟨Nat.count Nat.Prime ⌈x⌉₊ - 2, by omega⟩
  have hnN : N₁ ≤ n := by omega
  have h_le : ⌈x⌉₊ ≤ Nat.nth Nat.Prime (n + 1 + 1) :=
    (Nat.count_le_iff_le_nth hinf).1 (by omega)
  have h_lt : Nat.nth Nat.Prime (n + 1) < ⌈x⌉₊ :=
    (Nat.lt_nth_iff_count_lt hinf).1 (by omega)
  have hxM : meetingScale n < x := Nat.lt_ceil.1 h_lt
  have hxM' : x ≤ meetingScale (n + 1) :=
    (Nat.le_ceil x).trans (by unfold meetingScale fnPrimeAtRank; exact_mod_cast h_le)
  obtain ⟨hcn, hgn⟩ := hN n hnN
  obtain ⟨hcn1, -⟩ := hN (n + 1) (by omega)
  have ha1 : 1 ≤ meetingScale n := one_le_meetingScale n
  have ha0 : 0 < meetingScale n := hMpos n
  have hab : meetingScale n < meetingScale (n + 1) := hxM.trans_le hxM'
  have hP4 := primeError_le_max_add_sq (d : ℕ) (18480 * q) ha0 hab ⟨hxM.le, hxM'⟩
  have hφ : (1 : ℝ) ≤ (Nat.totient (18480 * q) : ℝ) :=
    Nat.one_le_cast.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _)))
  have hθ1 : θ ≤ 1 := by linarith
  have hpow : meetingScale (n + 1) ^ (β - 1) ≤ meetingScale n ^ (β - 1) :=
    Real.rpow_le_rpow_of_nonpos ha0 hab.le (by linarith)
  have hmax : max (primeError d (18480 * q) (meetingScale n))
      (primeError d (18480 * q) (meetingScale (n + 1))) ≤ meetingScale n ^ (β - 1) :=
    max_le hcn (hcn1.trans hpow)
  have hd0 : 0 ≤ meetingScale (n + 1) - meetingScale n := by linarith
  have hsq : (meetingScale (n + 1) - meetingScale n) ^ 2 ≤ meetingScale n ^ (β + 1) := by
    calc (meetingScale (n + 1) - meetingScale n) ^ 2 ≤ (meetingScale n ^ θ) ^ 2 :=
          pow_le_pow_left₀ hd0 hgn 2
      _ = meetingScale n ^ (2 * θ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
          congr 1
          push_cast
          ring
      _ ≤ meetingScale n ^ (β + 1) := Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
  have hmul : meetingScale n ^ (β - 1) * meetingScale n ^ 2 = meetingScale n ^ (β + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha0]
    congr 1
    push_cast
    ring
  have hpos0 : 0 ≤ meetingScale n ^ (β - 1) * meetingScale n ^ 2 :=
    mul_nonneg (Real.rpow_nonneg ha0.le _) (sq_nonneg _)
  have h8φ : 1 ≤ 8 * (Nat.totient (18480 * q) : ℝ) := by linarith
  have hden : 0 < 8 * (Nat.totient (18480 * q) : ℝ) * meetingScale n ^ 2 :=
    mul_pos (by linarith) (pow_pos ha0 2)
  have hgap : (meetingScale (n + 1) - meetingScale n) ^ 2 /
      (8 * (Nat.totient (18480 * q) : ℝ) * meetingScale n ^ 2) ≤ meetingScale n ^ (β - 1) := by
    rw [div_le_iff₀ hden]
    calc (meetingScale (n + 1) - meetingScale n) ^ 2 ≤ meetingScale n ^ (β + 1) := hsq
      _ = meetingScale n ^ (β - 1) * meetingScale n ^ 2 := hmul.symm
      _ ≤ (8 * (Nat.totient (18480 * q) : ℝ)) * (meetingScale n ^ (β - 1) * meetingScale n ^ 2) :=
          le_mul_of_one_le_left hpos0 h8φ
      _ = meetingScale n ^ (β - 1) * (8 * (Nat.totient (18480 * q) : ℝ) * meetingScale n ^ 2) := by ring
  have hga : meetingScale (n + 1) - meetingScale n ≤ meetingScale n := by
    refine hgn.trans ?_
    calc meetingScale n ^ θ ≤ meetingScale n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 hθ1
      _ = meetingScale n := Real.rpow_one _
  have hhalf : 0 < x / 2 := by linarith
  have h5 : meetingScale n ^ (β - 1) ≤ (x / 2) ^ (β - 1) :=
    Real.rpow_le_rpow_of_nonpos hhalf (by linarith) (by linarith)
  have h6 : (x / 2) ^ (β - 1) = x ^ (β - 1) / 2 ^ (β - 1) := Real.div_rpow hx0.le (by norm_num) _
  have h7 : (2 : ℝ)⁻¹ ≤ 2 ^ (β - 1) := by
    have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
      (show (-1 : ℝ) ≤ β - 1 by linarith)
    rwa [Real.rpow_neg_one] at this
  have hpos : 0 < x ^ (β - 1) := Real.rpow_pos_of_pos hx0 _
  have h8 : x ^ (β - 1) / 2 ^ (β - 1) ≤ 2 * x ^ (β - 1) := by
    have h2pos : (0 : ℝ) < 2 ^ (β - 1) := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_iff₀ h2pos]
    have := mul_le_mul_of_nonneg_left h7 hpos.le
    linarith
  have hR : primeError d (18480 * q) x ≤ 4 * x ^ (β - 1) := by
    linarith
  have hsplit : x ^ (β' - 1) = x ^ (β - 1) * x ^ (β' - β) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [hsplit]
  have hm := mul_le_mul_of_nonneg_left hx2 hpos.le
  linarith

/-- **P6.** Critère : sous l'hypothèse sur les écarts de rencontres `≤ M_n^θ` (`θ ≤ 1`), aucun zéro de
`entireL χ` n'a de partie réelle `> max(1/2, 2θ − 1)`. Le plafond à toute échelle vient de P5 (rencontres et
écarts), non de `classCeiling … .2`. -/
theorem no_zero_of_meeting_power_gaps (q : ℕ) [NeZero q] {θ : ℝ} (hθ : θ ≤ 1)
    (hg : ∀ᶠ n : ℕ in atTop, meetingScale (n + 1) - meetingScale n ≤ meetingScale n ^ θ)
    (χ : DirichletCharacter ℂ (18480 * q)) (ρ : ℂ) (hρ : max (1 / 2) (2 * θ - 1) < ρ.re) :
    entireL χ ρ ≠ 0 := by
  intro hz
  obtain ⟨β', hβ'1, hβ'2⟩ : ∃ β' : ℝ, max (1 / 2) (2 * θ - 1) < β' ∧ β' < ρ.re :=
    ⟨(max (1 / 2) (2 * θ - 1) + ρ.re) / 2, by linarith, by linarith⟩
  obtain ⟨hβ'a, hβ'b⟩ := max_lt_iff.1 hβ'1
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 200 ∧ 8 * ε + 2⁻¹ < β' := by
    refine ⟨min (1 / 200) ((β' - 1 / 2) / 16), lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
    have := min_le_right (1 / 200 : ℝ) ((β' - 1 / 2) / 16)
    linarith
  have hε : 0 < ε / 6 ∧ ε < 1 / 100 := ⟨div_pos hε0 (by norm_num), by linarith⟩
  obtain ⟨β, hβa, hβb, hβlt, hβ1⟩ : ∃ β : ℝ, 8 * ε + 2⁻¹ ≤ β ∧ 2 * θ - 1 ≤ β ∧ β < β' ∧ β ≤ 1 :=
    ⟨max (8 * ε + 2⁻¹) (2 * θ - 1), le_max_left _ _, le_max_right _ _, max_lt hε2 hβ'b,
      max_le (by linarith) (by linarith)⟩
  have hβ0 : 0 ≤ β := by linarith
  have hcd : ∀ d : Nat.Primes, InClass q d →
      ∀ᶠ n : ℕ in atTop, primeError d (18480 * q) (meetingScale n) ≤ meetingScale n ^ (β - 1) :=
    fun d hd ↦ by
      filter_upwards [classCeiling_at_meetings q hε d hd] with n hn
      have hn' : primeError d (18480 * q) (meetingScale n) ≤ meetingScale n ^ (8 * ε + 2⁻¹ - 1) := hn
      exact hn'.trans (Real.rpow_le_rpow_of_exponent_le (one_le_meetingScale n) (by linarith))
  exact not_classCeiling_of_zero q hβ'a χ ρ hβ'2 hz fun d hd ↦
    ⟨(classCeiling q (ε := 1 / 200) ⟨by norm_num, by norm_num⟩ d hd).1,
      ceiling_everywhere_of_meetings_and_power_gaps q hβ0 hβ1 hβlt hβb d (hcd d hd) hg⟩

end RHClosure

assert_avoids RHClosure.primeErrorHat_eq_sum : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.primeErrorHat_convexOn : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_mul_log_le : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.primeError_le_max_add_sq : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.ceiling_everywhere_of_meetings_and_power_gaps : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.no_zero_of_meeting_power_gaps : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.primeErrorHat_eq_sum
#print axioms RHClosure.primeErrorHat_convexOn
#print axioms RHClosure.chord_mul_log_le
#print axioms RHClosure.primeError_le_max_add_sq
#print axioms RHClosure.ceiling_everywhere_of_meetings_and_power_gaps
#print axioms RHClosure.no_zero_of_meeting_power_gaps
