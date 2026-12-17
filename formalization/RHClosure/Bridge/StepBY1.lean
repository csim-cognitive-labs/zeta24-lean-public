import Bridge.StepBX2

/-!
# E525 BY1 : la borne locale au premier partagé, plafond autorisé, transport global interdit

La Tour `K : RHV6Fresh.OffCarrier` reste une hypothèse active dans tout le module.
`own_ceiling` (théorème d'Alpöge avec Claude) n'est appelé qu'en section E.
Aucune preuve ne passe par `radial_le_of_remainder_growth`, `riemannHypothesis`, `RiemannHypothesis`,
`zeta_zeros_in_strip_on_line`, `explicitIndex_on_line`, `no_off_carrier*`, ni par `BX1.reference_test` / `BX2.q475`.
Nous ne démontrons pas l'hypothèse de Riemann.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure.BY1

/-! ## A. Réécriture de la borne figée -/

/-- (a) La borne figée est une précision d'annulation entre `S(p)` et `O(p)`. -/
theorem towerLimit_iff_cancellation (K : RHV6Fresh.OffCarrier) :
    TowerLimitAtJunction K ↔ ∃ θ : ℝ, θ < 1 / 2 + K.radialShift ∧
      ‖RHV6Fresh.smoothedRemainder (sharedPrime K) -
          RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ ≤
        mirrorWeight K * sharedPrime K ^ θ := by
  have h : nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K) =
      RHV6Fresh.smoothedRemainder (sharedPrime K) -
        RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K) :=
    RHV6Fresh.imposed_contribution_eq (RHV6Fresh.mirrorMember K.zero) (one_lt_sharedPrime K)
  unfold TowerLimitAtJunction
  rw [h]

/-! ## B. Essais de preuve directe de `localBound` -/

/-- Essai 1 (inégalité triangulaire sur `t = S − O`) : elle donne une MINORATION de `‖S‖ + ‖O‖`, pas une majoration. -/
theorem triangle_lower (K : RHV6Fresh.OffCarrier) :
    mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) ≤
      ‖RHV6Fresh.smoothedRemainder (sharedPrime K)‖ +
        ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ := by
  have h : nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K) =
      RHV6Fresh.smoothedRemainder (sharedPrime K) -
        RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K) :=
    RHV6Fresh.imposed_contribution_eq (RHV6Fresh.mirrorMember K.zero) (one_lt_sharedPrime K)
  have h2 := norm_sub_le (RHV6Fresh.smoothedRemainder (sharedPrime K))
    (RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K))
  rw [← h, mirror_term_norm_at_sharedPrime] at h2
  exact h2

/-- L'inégalité qui manque pour fermer `localBound` par l'inégalité triangulaire : un exposant `θ < β` pour la somme
`‖S(p)‖ + ‖O(p)‖` (contrôle de `O(p)` en plus du plafond de `S(p)`). -/
def MissingOthersControlAtJunction (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ θ : ℝ, θ < 1 / 2 + K.radialShift ∧
    ‖RHV6Fresh.smoothedRemainder (sharedPrime K)‖ +
        ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ ≤
      mirrorWeight K * sharedPrime K ^ θ

/-- Ce contrôle suffit (inégalité triangulaire seule). -/
theorem localBound_of_missing (K : RHV6Fresh.OffCarrier) :
    MissingOthersControlAtJunction K → TowerLimitAtJunction K := by
  rintro ⟨θ, hθ, h⟩
  refine ⟨θ, hθ, ?_⟩
  have h1 : nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K) =
      RHV6Fresh.smoothedRemainder (sharedPrime K) -
        RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K) :=
    RHV6Fresh.imposed_contribution_eq (RHV6Fresh.mirrorMember K.zero) (one_lt_sharedPrime K)
  have h2 := norm_sub_le (RHV6Fresh.smoothedRemainder (sharedPrime K))
    (RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K))
  rw [← h1] at h2
  exact h2.trans h

/-- Réciproque : un sens trivial (la borne figée est déjà contradictoire avec la lecture exacte
`mirror_term_norm_at_sharedPrime`, donc l'hypothèse suffit à tout conclure). Voir `not_missing`. -/
theorem missing_of_localBound (K : RHV6Fresh.OffCarrier) :
    TowerLimitAtJunction K → MissingOthersControlAtJunction K :=
  fun h => (junction_contradiction_tower K h).elim

/-- Le contrôle manquant est localement contradictoire avec la Tour active (triangle + lecture exacte) :
il n'est donc pas un énoncé à découvrir au point `p`, il équivaut à `False`. -/
theorem not_missing (K : RHV6Fresh.OffCarrier) : ¬ MissingOthersControlAtJunction K := by
  rintro ⟨θ, hθ, h⟩
  have h1 := triangle_lower K
  have hw := mirrorWeight_pos K
  have hlt : sharedPrime K ^ θ < sharedPrime K ^ (1 / 2 + K.radialShift) :=
    Real.rpow_lt_rpow_of_exponent_lt (one_lt_sharedPrime K) hθ
  nlinarith [norm_nonneg (RHV6Fresh.smoothedRemainder (sharedPrime K)),
    norm_nonneg (RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K))]

/-- `localBound` est équivalente à `False` pour la Tour active : tout essai de preuve est un essai de `False`
à partir de `K`, hors absence de porteur. -/
theorem localBound_iff_false (K : RHV6Fresh.OffCarrier) : TowerLimitAtJunction K ↔ False :=
  ⟨junction_contradiction_tower K, False.elim⟩

/-! ## C. La même quantité lue par trois outils : forme close de `|Re t(p)|` -/

/-- Forme angulaire : `b cos x + T sin x = N cos (x − arctan (T/b))`, `N² = b² + T²`. -/
theorem angle_form {b T N x : ℝ} (hb : 0 < b) (hN : 0 < N) (hN2 : N ^ 2 = b ^ 2 + T ^ 2) :
    b * Real.cos x + T * Real.sin x = N * Real.cos (x - Real.arctan (T / b)) := by
  rw [Real.cos_sub, Real.cos_arctan, Real.sin_arctan]
  have h1 : 1 + (T / b) ^ 2 = (N / b) ^ 2 := by
    field_simp
    linarith
  rw [h1, Real.sqrt_sq (by positivity)]
  field_simp

/-- Hauteur du miroir et fraction de cellule au premier partagé. -/
noncomputable abbrev mirrorT (K : RHV6Fresh.OffCarrier) : ℝ := ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im

noncomputable abbrev mirrorFraction (K : RHV6Fresh.OffCarrier) : ℝ :=
  RHV6Fresh.cellFraction (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K)

theorem normSq_shift (β T : ℝ) :
    Complex.normSq ((⟨β, T⟩ : ℂ) + 1) = (β + 1) ^ 2 + T ^ 2 := by
  rw [Complex.normSq_apply]
  simp
  ring

theorem norm_shift_sq (β T : ℝ) : ‖(⟨β, T⟩ : ℂ) + 1‖ ^ 2 = (β + 1) ^ 2 + T ^ 2 := by
  rw [Complex.sq_norm, normSq_shift]

theorem mirror_index_eq (K : RHV6Fresh.OffCarrier) :
    ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) = ⟨1 / 2 + K.radialShift, mirrorT K⟩ :=
  Complex.ext (mirrorIndex_re K) rfl

/-- (c1) Forme close, par la substitution de `last_reading_exact` dans `pair_at_sharedPrime_from_lastContact` :
la croissance `(p/contact)^β = exp(β π f / T)` se simplifie avec l'exponentielle de la lecture. -/
theorem pair_re_abs_closed (K : RHV6Fresh.OffCarrier) :
    |(nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)).re| =
      (zetaZeroMultiplicity ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) : ℝ) *
        sharedPrime K ^ (1 / 2 + K.radialShift) *
        |(1 / 2 + K.radialShift + 1) * Real.cos (Real.pi * mirrorFraction K) +
            mirrorT K * Real.sin (Real.pi * mirrorFraction K)| /
        (‖(⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ)‖ *
          Complex.normSq ((⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ) + 1)) := by
  have hβ : 0 < 1 / 2 + K.radialShift := by linarith [K.radialShift_pos]
  have hT : 0 < mirrorT K := BW2.mirror_im_pos K
  have hp : 0 < sharedPrime K := lt_trans zero_lt_one (one_lt_sharedPrime K)
  have hc := RHV6Fresh.contact_of_fraction (β := 1 / 2 + K.radialShift) hT hp
  have hread := last_reading_exact K
  have hn := RHV6Fresh.norm_mk_pos (β := 1 / 2 + K.radialShift) (T := mirrorT K) hβ
  have hNs : 0 < Complex.normSq ((⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ) + 1) := by
    rw [normSq_shift]; positivity
  have hm : 0 ≤ (zetaZeroMultiplicity ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) : ℝ) :=
    Nat.cast_nonneg _
  have hpc : sharedPrime K / RHV6Fresh.contactAt (1 / 2 + K.radialShift) (mirrorT K)
      (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K)) =
        Real.exp (Real.pi * mirrorFraction K / mirrorT K) := by
    unfold mirrorFraction
    rw [hc, Real.exp_neg]
    field_simp
  have hg : (sharedPrime K / RHV6Fresh.contactAt (1 / 2 + K.radialShift) (mirrorT K)
      (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K))) ^
        (1 / 2 + K.radialShift) =
      Real.exp ((1 / 2 + K.radialShift) * Real.pi * mirrorFraction K / mirrorT K) := by
    rw [hpc, ← Real.exp_mul]
    congr 1
    ring
  have hG := Real.exp_pos ((1 / 2 + K.radialShift) * Real.pi * mirrorFraction K / mirrorT K)
  have hGpos : 0 < (sharedPrime K / RHV6Fresh.contactAt (1 / 2 + K.radialShift) (mirrorT K)
      (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K))) ^
        (1 / 2 + K.radialShift) := by rw [hg]; exact hG
  rw [BW2.pair_at_sharedPrime_from_lastContact K]
  set A := (1 / 2 + K.radialShift + 1) * Real.cos (Real.pi * mirrorFraction K) +
            mirrorT K * Real.sin (Real.pi * mirrorFraction K) with hA
  have hrd : |-(zetaZeroMultiplicity ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) : ℝ) *
      (RHV6Fresh.contactRealValue (1 / 2 + K.radialShift) (mirrorT K)
          (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K)) *
        (sharedPrime K / RHV6Fresh.contactAt (1 / 2 + K.radialShift) (mirrorT K)
          (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K))) ^
            (1 / 2 + K.radialShift) * A /
        Complex.normSq ((⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ) + 1))| =
      (zetaZeroMultiplicity ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) : ℝ) *
        (|RHV6Fresh.contactRealValue (1 / 2 + K.radialShift) (mirrorT K)
          (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K))| *
        (sharedPrime K / RHV6Fresh.contactAt (1 / 2 + K.radialShift) (mirrorT K)
          (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K))) ^
            (1 / 2 + K.radialShift) * |A| /
        Complex.normSq ((⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ) + 1)) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hm, abs_div, abs_mul, abs_mul,
      abs_of_pos hGpos, abs_of_pos hNs]
  rw [hrd]
  have hread' : |RHV6Fresh.contactRealValue (1 / 2 + K.radialShift) (mirrorT K)
      (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K))| =
      sharedPrime K ^ (1 / 2 + K.radialShift) *
        Real.exp (-((1 / 2 + K.radialShift) * Real.pi * mirrorFraction K / mirrorT K)) /
          ‖(⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ)‖ := hread
  rw [hread', hg]
  have e : Real.exp (-((1 / 2 + K.radialShift) * Real.pi * mirrorFraction K / mirrorT K)) *
      Real.exp ((1 / 2 + K.radialShift) * Real.pi * mirrorFraction K / mirrorT K) = 1 := by
    rw [← Real.exp_add]; simp
  calc _ = ((zetaZeroMultiplicity ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) : ℝ) *
        sharedPrime K ^ (1 / 2 + K.radialShift) * |A| /
        (‖(⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ)‖ *
          Complex.normSq ((⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ) + 1))) *
        (Real.exp (-((1 / 2 + K.radialShift) * Real.pi * mirrorFraction K / mirrorT K)) *
          Real.exp ((1 / 2 + K.radialShift) * Real.pi * mirrorFraction K / mirrorT K)) := by ring
    _ = _ := by rw [e, mul_one]

theorem mirrorWeight_eq (K : RHV6Fresh.OffCarrier) :
    mirrorWeight K =
      (zetaZeroMultiplicity ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) : ℝ) /
        (‖(⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ)‖ *
          ‖(⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ) + 1‖) := by
  have h := mirror_index_eq K
  unfold mirrorWeight RHV6Fresh.indexWeight
  rw [h]

/-- (c2) Forme close en poids et en retard d'angle `a = arctan (T/(β+1))` :
`|Re t(p)| = w · p^β · |cos (π f − a)|`, `f` fraction de cellule en `p`. -/
theorem pair_re_abs_closed_cos (K : RHV6Fresh.OffCarrier) :
    |(nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)).re| =
      mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) *
        |Real.cos (Real.pi * mirrorFraction K - Real.arctan (mirrorT K / (1 / 2 + K.radialShift + 1)))| := by
  have hβ : 0 < 1 / 2 + K.radialShift := by linarith [K.radialShift_pos]
  set N := ‖(⟨1 / 2 + K.radialShift, mirrorT K⟩ : ℂ) + 1‖ with hNdef
  have hN2 : N ^ 2 = (1 / 2 + K.radialShift + 1) ^ 2 + mirrorT K ^ 2 := norm_shift_sq _ _
  have hNpos : 0 < N := by
    by_contra hc
    have h0 : N = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
    rw [h0] at hN2
    nlinarith [sq_nonneg (mirrorT K), sq_nonneg (1 / 2 + K.radialShift + 1)]
  have hn := RHV6Fresh.norm_mk_pos (β := 1 / 2 + K.radialShift) (T := mirrorT K) hβ
  rw [pair_re_abs_closed K, angle_form (by linarith) hNpos hN2, mirrorWeight_eq K, abs_mul,
    abs_of_pos hNpos, normSq_shift, ← hN2, ← hNdef]
  field_simp

/-- (c3) Cohérence avec `BW2.residueTerm_re_eq_cos` : les deux phases ont même cosinus en valeur absolue
(elles diffèrent de `k π`, `k` = dernier contact). -/
theorem phase_abs_cos_consistency (K : RHV6Fresh.OffCarrier) :
    |Real.cos (mirrorT K * Real.log (sharedPrime K) -
        RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ))| =
      |Real.cos (Real.pi * mirrorFraction K - Real.arctan (mirrorT K / (1 / 2 + K.radialShift + 1)))| := by
  have hh := RHV6Fresh.height_mul_log_eq (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K)
  have hsp : RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) =
      Real.arctan (mirrorT K / (1 / 2 + K.radialShift)) +
        Real.arctan (mirrorT K / (1 / 2 + K.radialShift + 1)) := by
    unfold RHV6Fresh.smoothingPhase
    rw [mirror_index_eq K]
  have htp : RHV6Fresh.towerPhase (1 / 2 + K.radialShift) (mirrorT K) =
      Real.arctan (mirrorT K / (1 / 2 + K.radialShift)) := rfl
  rw [htp] at hh
  have key : mirrorT K * Real.log (sharedPrime K) -
      RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) =
      (Real.pi * mirrorFraction K - Real.arctan (mirrorT K / (1 / 2 + K.radialShift + 1))) +
        (RHV6Fresh.lastContactBefore (1 / 2 + K.radialShift) (mirrorT K) (sharedPrime K) : ℤ) * Real.pi := by
    rw [hsp]
    unfold mirrorFraction
    linarith
  rw [key, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- (c4) Lecture par `BW2.residueTerm_re_eq_cos` : `|Re t(p)| = w p^β |cos(T log p − θ)|`, identique à (c2). -/
theorem pair_re_abs_via_phase (K : RHV6Fresh.OffCarrier) :
    |(nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)).re| =
      mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) *
        |Real.cos (mirrorT K * Real.log (sharedPrime K) -
          RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ))| := by
  rw [phase_abs_cos_consistency K, ← pair_re_abs_closed_cos K]

/-! ## D. Énoncé paramétrique (sans zéro ni porteur) et annulation du facteur d'angle -/

/-- La fraction de cellule où le facteur d'angle s'annule : `1/2 + arctan (T/(β+1))/π`. -/
noncomputable def vanishingFraction (β T : ℝ) : ℝ := 1 / 2 + Real.arctan (T / (β + 1)) / Real.pi

theorem vanishingFraction_mem {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    1 / 2 < vanishingFraction β T ∧ vanishingFraction β T < 1 := by
  have ha : 0 < Real.arctan (T / (β + 1)) := Real.arctan_pos.mpr (by positivity)
  have hb := Real.arctan_lt_pi_div_two (T / (β + 1))
  have hpi := Real.pi_pos
  unfold vanishingFraction
  constructor
  · have : 0 < Real.arctan (T / (β + 1)) / Real.pi := div_pos ha hpi
    linarith
  · have : Real.arctan (T / (β + 1)) / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hpi]; linarith
    linarith

/-- (d1) Pour `β > 0`, `T > 0` : le facteur d'angle `(β+1) cos(π f) + T sin(π f)` s'annule en `f₀ ∈ (1/2, 1) ⊂ (0,1)`. -/
theorem angle_factor_vanishes {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    ∃ f₀ : ℝ, 0 < f₀ ∧ f₀ < 1 ∧
      (β + 1) * Real.cos (Real.pi * f₀) + T * Real.sin (Real.pi * f₀) = 0 := by
  obtain ⟨h1, h2⟩ := vanishingFraction_mem hβ hT
  refine ⟨vanishingFraction β T, by linarith, h2, ?_⟩
  set N := Real.sqrt ((β + 1) ^ 2 + T ^ 2) with hN
  have hN2 : N ^ 2 = (β + 1) ^ 2 + T ^ 2 := Real.sq_sqrt (by positivity)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  rw [angle_form (by linarith) hNpos hN2]
  have : Real.pi * vanishingFraction β T - Real.arctan (T / (β + 1)) = Real.pi / 2 := by
    unfold vanishingFraction
    field_simp
    ring
  rw [this, Real.cos_pi_div_two, mul_zero]

/-- (d2) Si la fraction de cellule en `p` vaut `f₀`, la valeur réelle de la paire en `p` est nulle. -/
theorem pair_re_zero_of_fraction (K : RHV6Fresh.OffCarrier)
    (h : mirrorFraction K = vanishingFraction (1 / 2 + K.radialShift) (mirrorT K)) :
    (nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)).re = 0 := by
  have hc := pair_re_abs_closed_cos K
  have : Real.pi * mirrorFraction K - Real.arctan (mirrorT K / (1 / 2 + K.radialShift + 1)) = Real.pi / 2 := by
    rw [h]
    unfold vanishingFraction
    field_simp
    ring
  rw [this, Real.cos_pi_div_two, abs_zero, mul_zero] at hc
  exact abs_eq_zero.mp hc

/-- (d3) Dans ce cas la norme du terme reste `w p^β > 0` : la valeur réelle de la paire ne borne pas le terme. -/
theorem re_zero_but_norm_pos (K : RHV6Fresh.OffCarrier)
    (h : mirrorFraction K = vanishingFraction (1 / 2 + K.radialShift) (mirrorT K)) :
    (nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)).re = 0 ∧
      0 < ‖nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)‖ := by
  refine ⟨pair_re_zero_of_fraction K h, ?_⟩
  rw [mirror_term_norm_at_sharedPrime]
  exact mul_pos (mirrorWeight_pos K) (Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_sharedPrime K)) _)

/-- (d4) `|Re t(p)| ≤ ‖t(p)‖ = w p^β`. -/
theorem pair_re_abs_le_amplitude (K : RHV6Fresh.OffCarrier) :
    |(nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)).re| ≤
      mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) := by
  rw [← mirror_term_norm_at_sharedPrime]
  exact Complex.abs_re_le_norm _

/-- (d5) Égalité `|Re t(p)| = w p^β` si et seulement si le sinus de phase est nul. -/
theorem pair_re_abs_eq_amplitude_iff (K : RHV6Fresh.OffCarrier) :
    |(nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)).re| =
        mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) ↔
      Real.sin (mirrorT K * Real.log (sharedPrime K) -
        RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ)) = 0 := by
  set y := mirrorT K * Real.log (sharedPrime K) -
    RHV6Fresh.smoothingPhase ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ) with hy
  have hA : 0 < mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) :=
    mul_pos (mirrorWeight_pos K) (Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_sharedPrime K)) _)
  rw [pair_re_abs_via_phase K]
  have hsc := Real.sin_sq_add_cos_sq y
  constructor
  · intro h
    have h1 : |Real.cos y| = 1 := by
      exact mul_left_cancel₀ hA.ne' (h.trans (mul_one _).symm)
    have h2 : Real.cos y ^ 2 = 1 := by rw [← sq_abs, h1]; norm_num
    have : Real.sin y ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  · intro h
    have h2 : Real.cos y ^ 2 = 1 := by rw [h] at hsc; linarith
    have h1 : |Real.cos y| = 1 := by
      have h3 : |Real.cos y| ^ 2 = 1 := by rw [sq_abs]; exact h2
      exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h3
    rw [h1, mul_one]

/-! ## E. Ce que `own_ceiling` donne en `p` : une minoration (pas une majoration) -/

/-- (e) Plafond uniforme (la constante ne dépend pas de la Tour) : minoration de `‖O(p)‖`.
Énoncé universel en `K` : vide de contenu (porteur) sous la contrainte, mais la constante `C` est indépendante de `K`.
Voir aussi `RHClosure.others_at_sharedPrime_under_ceiling` et `RHClosure.others_ge_half_amplitude` (StepN). -/
theorem others_lower_uniform : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ K : RHV6Fresh.OffCarrier,
    mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) - C * sharedPrime K ^ (1 / 2 + ε) ≤
      ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ := by
  intro ε hε
  obtain ⟨C, hC⟩ := own_ceiling ε hε
  exact ⟨C, fun K => others_ge_amplitude_sub_ceiling K (one_lt_sharedPrime K)
    (hC _ (one_lt_sharedPrime K))⟩

/-- Essai 3 : la forme de contact est aussi équivalente à `False` pour la Tour active (lecture exacte BX2). -/
theorem contactLimit_iff_false (K : RHV6Fresh.OffCarrier) : ContactLimitAtJunction K ↔ False :=
  ⟨contact_contradiction K, False.elim⟩

end RHClosure.BY1

assert_avoids RHClosure.BY1.towerLimit_iff_cancellation : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.triangle_lower : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.localBound_of_missing : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.missing_of_localBound : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.not_missing : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.localBound_iff_false : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.contactLimit_iff_false : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.pair_re_abs_closed : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.pair_re_abs_closed_cos : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.pair_re_abs_via_phase : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.angle_factor_vanishes : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.pair_re_zero_of_fraction : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.re_zero_but_norm_pos : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.pair_re_abs_le_amplitude : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
assert_avoids RHClosure.BY1.pair_re_abs_eq_amplitude_iff : RHV6Fresh.radial_le_of_remainder_growth riemannHypothesis RiemannHypothesis RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475
-- (e) appelle own_ceiling, dont la fermeture contient riemannHypothesis et radial_le_of_remainder_growth (StepF) : retirés ici seulement (RiemannHypothesis, la définition Prop, aussi)
assert_avoids RHClosure.BY1.others_lower_uniform : RHClosure.zeta_zeros_in_strip_on_line RHClosure.no_off_carrier RHClosure.explicitIndex_on_line RHClosure.reference_test RHClosure.q475

#print axioms RHClosure.BY1.towerLimit_iff_cancellation
#print axioms RHClosure.BY1.localBound_of_missing
#print axioms RHClosure.BY1.not_missing
#print axioms RHClosure.BY1.localBound_iff_false
#print axioms RHClosure.BY1.pair_re_abs_closed
#print axioms RHClosure.BY1.pair_re_abs_closed_cos
#print axioms RHClosure.BY1.pair_re_abs_via_phase
#print axioms RHClosure.BY1.angle_factor_vanishes
#print axioms RHClosure.BY1.pair_re_zero_of_fraction
#print axioms RHClosure.BY1.re_zero_but_norm_pos
#print axioms RHClosure.BY1.pair_re_abs_eq_amplitude_iff
#print axioms RHClosure.BY1.others_lower_uniform
