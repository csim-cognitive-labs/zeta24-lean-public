/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.GrammarWordLoad
import RHV6Fresh.Terminal.PairCurvature

/-!
# E341 — module expérimental : fenêtre fermée et identifiabilité à coefficient canonique

Module SÉPARÉ, hors du graphe de `lake build RHV6Fresh` (compilé par `lake env lean`). Aucune
définition canonique du dépôt n'est modifiée. Contenu :

1. **Fenêtre fermée** (définition PROPOSÉE par E341, non canonique) : retour d'état aux
   extrémités. Elle équivaut à l'équilibre des canaux AB/BA, par le verrou compilé
   `ab_ba_channel_lock`.
2. **Coefficient canonique et position radiale.** À coefficient fixé, la valeur
   `∫ w(u) e^{du} du` d'un mode sur une fenêtre `[a, b] ⊂ (0, ∞)` est strictement croissante
   en `d`, donc elle identifie `d`. À coefficient libre, une seule valeur n'identifie rien :
   c'est le défaut d'E338.
3. **Quantum d'amplitude.** Une paire miroir `d, −d` pèse au moins le double d'un zéro simple
   en ligne, et l'écart à un double en ligne est d'ordre `d²`.

Portée : ce sont des énoncés sur un MODÈLE (famille paramétrique). Aucun n'affirme qu'un zéro de
ζ est en ligne, et aucun n'est une loi `β = 1/2`.
-/

namespace RHV6Fresh.E341

open Finset intervalIntegral RHV3Lean

/-! ## 1. Fenêtre fermée -/

/-- Fenêtre fermée (définition E341) : l'état de sortie est l'état d'entrée. -/
def WindowClosed (s : ℕ → Bool) (m : ℕ) : Prop := s m = s 0

/-- **Fermeture ⟺ canaux équilibrés.** Sur toute fenêtre de `m` transitions, le retour d'état équivaut
à `#(A→B) = #(B→A)`. Ce n'est qu'une réécriture du verrou compilé. -/
theorem windowClosed_iff_balanced (s : ℕ → Bool) (m : ℕ) :
    WindowClosed s m ↔ ∑ i ∈ range m, abMinusBa (s i) (s (i + 1)) = 0 := by
  rw [ab_ba_channel_lock, WindowClosed, sub_eq_zero]
  unfold stateIndicator
  constructor
  · intro h; rw [h]
  · intro h
    cases hm : s m <;> cases h0 : s 0 <;> simp_all

/-- Sur la suite des premiers (`fnPrimeAtRank`), la fermeture d'une fenêtre est l'équilibre des canaux. -/
theorem prime_windowClosed_iff_balanced (n₀ m : ℕ) :
    WindowClosed (fun i => state6 (fnPrimeAtRank (n₀ + i))) m ↔
      ∑ i ∈ range m, abMinusBa (state6 (fnPrimeAtRank (n₀ + i))) (state6 (fnPrimeAtRank (n₀ + (i + 1)))) = 0 :=
  windowClosed_iff_balanced (fun i => state6 (fnPrimeAtRank (n₀ + i))) m

/-! ## 2. Coefficient canonique : la valeur d'un mode identifie sa position radiale -/

/-- Valeur d'un mode de position radiale relative `d` sur la fenêtre `[a, b]`, pondérée par `w`. -/
noncomputable def modeValue (w : ℝ → ℝ) (a b d : ℝ) : ℝ := ∫ u in a..b, w u * Real.exp (d * u)

/-- **Monotonie stricte** : sur une fenêtre `0 < a < b`, avec `w` continue, positive, non nulle en un
point, la valeur du mode croît strictement avec `d`. -/
theorem modeValue_strictMono {w : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hw0 : ∀ u ∈ Set.Icc a b, 0 ≤ w u)
    (hpos : ∃ c ∈ Set.Icc a b, 0 < w c) : StrictMono (modeValue w a b) := by
  intro d₁ d₂ hd
  unfold modeValue
  have hcont : ∀ d : ℝ, ContinuousOn (fun u => w u * Real.exp (d * u)) (Set.Icc a b) := fun d =>
    hw.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hexp : ∀ u ∈ Set.Icc a b, Real.exp (d₁ * u) < Real.exp (d₂ * u) := by
    intro u hu
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hd (lt_of_lt_of_le ha hu.1))
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab (hcont d₁) (hcont d₂)
    (fun u hu => mul_le_mul_of_nonneg_left (hexp u (Set.Ioc_subset_Icc_self hu)).le
      (hw0 u (Set.Ioc_subset_Icc_self hu))) ?_
  obtain ⟨c, hc, hwc⟩ := hpos
  exact ⟨c, hc, mul_lt_mul_of_pos_left (hexp c hc) hwc⟩

/-- **Identification** : à coefficient canonique, deux positions radiales donnant la même valeur sont
égales. -/
theorem modeValue_identifies_radial {w : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hw0 : ∀ u ∈ Set.Icc a b, 0 ≤ w u)
    (hpos : ∃ c ∈ Set.Icc a b, 0 < w c) {d₁ d₂ : ℝ}
    (h : modeValue w a b d₁ = modeValue w a b d₂) : d₁ = d₂ :=
  (modeValue_strictMono ha hab hw hw0 hpos).injective h

/-- La valeur d'un mode est strictement positive. -/
theorem modeValue_pos {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hw0 : ∀ u ∈ Set.Icc a b, 0 ≤ w u)
    (hpos : ∃ c ∈ Set.Icc a b, 0 < w c) (d : ℝ) : 0 < modeValue w a b d := by
  unfold modeValue
  have h0 : (∫ u in a..b, (0 : ℝ)) = 0 := by simp
  rw [← h0]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab continuousOn_const
    (hw.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    (fun u hu => mul_nonneg (hw0 u (Set.Ioc_subset_Icc_self hu)) (Real.exp_pos _).le) ?_
  obtain ⟨c, hc, hwc⟩ := hpos
  exact ⟨c, hc, mul_pos hwc (Real.exp_pos _)⟩

/-- **Contre-modèle à coefficient libre (défaut d'E338)** : pour toutes positions `d₁, d₂`, un
coefficient positif fait coïncider les deux valeurs. Une valeur seule n'identifie donc pas `d`
quand le coefficient est libre. -/
theorem free_coefficient_not_identified {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hw0 : ∀ u ∈ Set.Icc a b, 0 ≤ w u)
    (hpos : ∃ c ∈ Set.Icc a b, 0 < w c) (d₁ d₂ : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ * modeValue w a b d₂ = modeValue w a b d₁ := by
  have h1 := modeValue_pos hab hw hw0 hpos d₁
  have h2 := modeValue_pos hab hw hw0 hpos d₂
  exact ⟨modeValue w a b d₁ / modeValue w a b d₂, div_pos h1 h2, by field_simp⟩

/-! ## 3. Quantum d'amplitude : simple, double, paire -/

/-- Une paire miroir `(d, −d)` pèse au moins le double d'un zéro simple en ligne, en tout point. -/
theorem pair_ge_two_units (d u : ℝ) : 2 ≤ Real.exp (d * u) + Real.exp (-d * u) := by
  have h := Real.add_one_le_exp (d * u)
  have h' := Real.add_one_le_exp (-d * u)
  nlinarith [Real.exp_pos (d * u), Real.exp_pos (-d * u),
    Real.exp_add (d * u) (-d * u), show d * u + -d * u = 0 by ring, Real.exp_zero,
    sq_nonneg (Real.exp (d * u) - Real.exp (-d * u))]

/-- **Quantum intégré** : sur toute fenêtre à poids positif, la valeur d'une paire est au moins deux
quanta, `modeValue d + modeValue (−d) ≥ 2 · modeValue 0`. -/
theorem pair_value_ge_two_quanta {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hw0 : ∀ u ∈ Set.Icc a b, 0 ≤ w u) (d : ℝ) :
    2 * modeValue w a b 0 ≤ modeValue w a b d + modeValue w a b (-d) := by
  unfold modeValue
  have hc : ∀ e : ℝ, IntervalIntegrable (fun u => w u * Real.exp (e * u)) MeasureTheory.volume a b := fun e =>
    (hw.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc
      hab.le
  rw [← intervalIntegral.integral_add (hc d) (hc (-d)), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab.le ((hc 0).const_mul 2) ((hc d).add (hc (-d))) ?_
  intro u hu
  have := pair_ge_two_units d u
  have hwu := hw0 u hu
  simp only [zero_mul, Real.exp_zero, mul_one]
  nlinarith

/-- **Paire contre double en ligne : ordre `d²`.** `e^{du} + e^{−du} − 2 ≥ (du)²`, par le théorème
compilé `radialCurvature_ge_sq` (`Terminal/PairCurvature.lean`) au point `q = e^u`. L'écart entre une
paire et un double en ligne est d'ordre deux en `d` : la séparation est plus difficile qu'entre une
paire et un zéro simple. -/
theorem pair_minus_double_ge_sq (d u : ℝ) : (d * u) ^ 2 ≤ Real.exp (d * u) + Real.exp (-d * u) - 2 := by
  have h := radialCurvature_ge_sq (Real.exp u) d
  unfold radialCurvature at h
  rw [Real.log_exp, Real.cosh_eq] at h
  have : -(d * u) = -d * u := by ring
  rw [this] at h
  linarith

end RHV6Fresh.E341

#print axioms RHV6Fresh.E341.windowClosed_iff_balanced
#print axioms RHV6Fresh.E341.prime_windowClosed_iff_balanced
#print axioms RHV6Fresh.E341.modeValue_strictMono
#print axioms RHV6Fresh.E341.modeValue_identifies_radial
#print axioms RHV6Fresh.E341.modeValue_pos
#print axioms RHV6Fresh.E341.free_coefficient_not_identified
#print axioms RHV6Fresh.E341.pair_ge_two_units
#print axioms RHV6Fresh.E341.pair_value_ge_two_quanta
#print axioms RHV6Fresh.E341.pair_minus_double_ge_sq

