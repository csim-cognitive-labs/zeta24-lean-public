/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26M58ScaleFourEquivalence

/-!
# Tour 10Y — évaluation EXACTE, à signe conservé, de l'énergie de Mellin par écart premier

## Objet

Attaque 1 de la mission 10Y : *ne pas prendre `abs` trop tôt*.

Le dépôt majorait déjà chaque contribution d'écart premier par
`thetaLocalEnergy_prime_gap_le`, qui applique `(a+b)² ≤ 2a² + 2b²` : cette étape
DÉTRUIT le signe et rend toute annulation invisible. Or, entre deux premiers
consécutifs, `Chebyshev.theta` est CONSTANTE, donc l'intégrande de Mellin est une
fraction rationnelle explicite et l'intégrale se calcule EXACTEMENT.

Ce fichier remplace la majoration par l'identité :

```text
∫_{p m}^{p (m+1)} (θerr t)² dt/t²
  = (p(m+1) − p m)
    − 2·θ(p m)·log( p(m+1) / p m )
    + θ(p m)²·( 1/p m − 1/p(m+1) )
```

Aucune valeur absolue, aucune inégalité, aucune hypothèse de taille d'écart : tous les
signes de l'histoire première sont conservés. La quantité de droite ne fait intervenir
QUE la suite des premiers `p` et la fonction `chebyshevθ` — aucun zéro, aucun objet
spectral, aucune continuation analytique.

## Résultats

* `thetaLocalEnergy_prime_gap_exact` — l'identité ci-dessus.
* `primeGapExactMellinTerm_nonneg` — chaque terme signé est en fait `≥ 0`
  (conséquence exacte, pas une majoration : c'est une intégrale de carré).
* `theta_mellin_prime_bracket_exact` — recomposition de Chasles EXACTE sur toute
  plage `[p m₀, p m₁]`.
* `thetaMellinLocalEnergy_le_primeGapExactMellinEnergy` — la fenêtre dyadique
  `[e^U, 2e^U]` est dominée par la somme exacte, pour `U ≥ log 3`.
* `riemann_hypothesis_from_prime_gap_exact_mellin_subexponential` — composition
  terminale : la sous-exponentialité de cette somme PUREMENT ÉLÉMENTAIRE suffit pour
  `RiemannHypothesis`.

## PORTÉE — À NE PAS SUR-LIRE

`PrimeGapExactMellinSubexponential` n'est PROUVÉE nulle part, ni ici ni ailleurs dans ce
dépôt. Elle est de force RH. Ce fichier ne ferme RIEN : il donne au verrou sa forme la
plus élémentaire et la plus explicite possible — une somme finie sur les écarts premiers,
sans aucune perte de signe — de sorte qu'aucun tour ultérieur ne puisse chercher
l'annulation dans une couche déjà démontrée inerte.

`0 sorry`, `0 admit`, aucun nouvel axiome.
-/

noncomputable section

namespace RhGap

open MeasureTheory

/-! ## 1. La forme exacte de `thetaErrorReal` sur un écart premier -/

/-- Entre deux premiers consécutifs, `θ` est constante, donc le signal d'erreur continu
est EXACTEMENT la fonction affine `t ↦ t − θ(p m)`. Version « θ constante » de
`thetaErrorReal_between_primes` : aucune valeur absolue, aucune majoration. -/
theorem thetaErrorReal_eq_sub_chebyshev_on_gap {m : ℕ} {t : ℝ}
    (ht1 : (p m : ℝ) ≤ t) (ht2 : t < (p (m + 1) : ℝ)) :
    thetaErrorReal t = t - chebyshevθ (p m) := by
  have ht0 : (0 : ℝ) ≤ t := le_trans (by exact_mod_cast Nat.zero_le (p m)) ht1
  have hfloor_ge : p m ≤ ⌊t⌋₊ := Nat.le_floor ht1
  have hfloor_lt : ⌊t⌋₊ < p (m + 1) := (Nat.floor_lt ht0).mpr ht2
  unfold thetaErrorReal
  rw [theta_locally_const hfloor_ge hfloor_lt]

/-! ## 2. Le terme exact d'écart premier -/

/-- **Terme exact de Mellin d'un écart premier.** Construit UNIQUEMENT depuis la suite
des premiers `p` et `chebyshevθ`. Tous les signes sont conservés : le terme croisé
`− 2·θ(p m)·log(p(m+1)/p m)` apparaît explicitement. -/
def primeGapExactMellinTerm (m : ℕ) : ℝ :=
  ((p (m + 1) : ℝ) - (p m : ℝ))
    - 2 * chebyshevθ (p m) * Real.log ((p (m + 1) : ℝ) / (p m : ℝ))
    + (chebyshevθ (p m)) ^ 2 * (1 / (p m : ℝ) - 1 / (p (m + 1) : ℝ))

/-- Positivité des deux bornes de l'écart. -/
theorem p_pos_real (m : ℕ) : (0 : ℝ) < (p m : ℝ) := by
  have := two_le_p_real m; linarith

theorem p_lt_p_succ_real (m : ℕ) : (p m : ℝ) < (p (m + 1) : ℝ) := by
  exact_mod_cast p_strictMono (Nat.lt_succ_self m)

/-- Intégrabilité sur l'écart de l'intégrande exact `t ↦ (t − c)²/t²` (continuité,
`0 < p m`). -/
theorem exact_gap_integrand_intervalIntegrable (m : ℕ) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => (t - c) ^ 2 / t ^ 2) volume
      (p m : ℝ) (p (m + 1) : ℝ) := by
  refine ContinuousOn.intervalIntegrable ?_
  have hsub : Set.uIcc ((p m : ℝ)) ((p (m + 1) : ℝ)) ⊆ {x : ℝ | x ≠ 0} := by
    intro x hx
    rw [Set.uIcc_of_le (p_lt_p_succ_real m).le] at hx
    have : (0 : ℝ) < x := lt_of_lt_of_le (p_pos_real m) hx.1
    exact ne_of_gt this
  refine ContinuousOn.div ?_ ?_ ?_
  · exact ((continuous_id.sub continuous_const).pow 2).continuousOn
  · exact (continuous_id.pow 2).continuousOn
  · intro x hx
    exact pow_ne_zero 2 (hsub hx)

/-- Forme exacte de l'intégrande sur l'écart : `θ` y est constante, donc
`θerr t = t − θ(p m)` (égalité sur l'intérieur de l'écart, donc a.e.). -/
theorem thetaLocalEnergy_prime_gap_integrand_eq (m : ℕ) :
    (∫ t in (p m : ℝ)..(p (m + 1) : ℝ), (thetaErrorReal t) ^ 2 / t ^ 2)
      = ∫ t in (p m : ℝ)..(p (m + 1) : ℝ), (t - chebyshevθ (p m)) ^ 2 / t ^ 2 := by
  refine intervalIntegral.integral_congr_uIoo ?_
  intro t ht
  rw [Set.uIoo_of_le (p_lt_p_succ_real m).le] at ht
  change (thetaErrorReal t) ^ 2 / t ^ 2 = (t - chebyshevθ (p m)) ^ 2 / t ^ 2
  rw [thetaErrorReal_eq_sub_chebyshev_on_gap ht.1.le ht.2]

/-- **ATTAQUE 1 — L'IDENTITÉ EXACTE, SANS PERTE DE SIGNE.** -/
theorem thetaLocalEnergy_prime_gap_exact (m : ℕ) :
    (∫ t in (p m : ℝ)..(p (m + 1) : ℝ), (thetaErrorReal t) ^ 2 / t ^ 2)
      = primeGapExactMellinTerm m := by
  have hstep1' := thetaLocalEnergy_prime_gap_integrand_eq m
  set a : ℝ := (p m : ℝ) with ha
  set b : ℝ := (p (m + 1) : ℝ) with hb
  set c : ℝ := chebyshevθ (p m) with hc
  have hapos : (0 : ℝ) < a := p_pos_real m
  have hab : a < b := p_lt_p_succ_real m
  have hbpos : (0 : ℝ) < b := lt_trans hapos hab
  have hstep1 : (∫ t in a..b, (thetaErrorReal t) ^ 2 / t ^ 2)
      = ∫ t in a..b, (t - c) ^ 2 / t ^ 2 := hstep1'
  -- Étape 2 : développer la fraction rationnelle, EXACTEMENT.
  have hexpand : ∀ t ∈ Set.uIcc a b,
      (t - c) ^ 2 / t ^ 2 = 1 - 2 * c * t⁻¹ + c ^ 2 * t ^ (-2 : ℤ) := by
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    have htpos : (0 : ℝ) < t := lt_of_lt_of_le hapos ht.1
    have htne : t ≠ 0 := ne_of_gt htpos
    field_simp
    ring
  have hstep2 : (∫ t in a..b, (t - c) ^ 2 / t ^ 2)
      = ∫ t in a..b, (1 - 2 * c * t⁻¹ + c ^ 2 * t ^ (-2 : ℤ)) :=
    intervalIntegral.integral_congr hexpand
  -- Étape 3 : intégrabilité des trois morceaux.
  have hzero_notmem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab.le]
    intro h
    exact absurd h.1 (not_le.mpr hapos)
  have hxne : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    exact ne_of_gt (lt_of_lt_of_le hapos hx.1)
  have hIinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_inv₀.mono (fun x hx => hxne x hx)
  have hIzpow : IntervalIntegrable (fun t : ℝ => t ^ (-2 : ℤ)) volume a b := by
    have hcongr : (fun t : ℝ => t ^ (-2 : ℤ)) = fun t : ℝ => (t ^ 2)⁻¹ := by
      funext t; rw [zpow_neg, zpow_two]; ring_nf
    rw [hcongr]
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ ((continuous_id.pow 2).continuousOn) ?_
    intro x hx
    exact pow_ne_zero 2 (hxne x hx)
  have hI1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b := intervalIntegrable_const
  -- Étape 4 : calcul explicite des trois intégrales.
  have hsplit : (∫ t in a..b, (1 - 2 * c * t⁻¹ + c ^ 2 * t ^ (-2 : ℤ)))
      = (∫ _t in a..b, (1 : ℝ)) - 2 * c * (∫ t in a..b, t⁻¹)
        + c ^ 2 * ∫ t in a..b, t ^ (-2 : ℤ) := by
    rw [intervalIntegral.integral_add (hI1.sub (hIinv.const_mul (2 * c)))
        (hIzpow.const_mul (c ^ 2)),
      intervalIntegral.integral_sub hI1 (hIinv.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hone : (∫ _t in a..b, (1 : ℝ)) = b - a := integral_one
  have hinv : (∫ t in a..b, t⁻¹) = Real.log (b / a) := integral_inv_of_pos hapos hbpos
  have hzpow : (∫ t in a..b, t ^ (-2 : ℤ)) = 1 / a - 1 / b := by
    rw [integral_zpow (Or.inr ⟨by norm_num, hzero_notmem⟩)]
    have h1 : ((-2 : ℤ) + 1) = (-1 : ℤ) := by norm_num
    rw [h1, zpow_neg_one, zpow_neg_one]
    have hane : a ≠ 0 := ne_of_gt hapos
    have hbne : b ≠ 0 := ne_of_gt hbpos
    push_cast
    field_simp
    ring
  rw [hstep1, hstep2, hsplit, hone, hinv, hzpow]
  unfold primeGapExactMellinTerm
  rw [← ha, ← hb, ← hc]

/-- Chaque terme exact est en fait `≥ 0` : conséquence de l'identité (c'est une intégrale
de carré), et non d'une majoration. Aucune annulation ne peut donc provenir d'un
changement de signe ENTRE écarts premiers. -/
theorem primeGapExactMellinTerm_nonneg (m : ℕ) : 0 ≤ primeGapExactMellinTerm m := by
  rw [← thetaLocalEnergy_prime_gap_exact m]
  refine intervalIntegral.integral_nonneg (p_lt_p_succ_real m).le ?_
  intro t _
  positivity

/-! ## 2 bis. Le contenu arithmétique exact du terme : l'erreur au point milieu -/

/-- **Erreur de `θ` au point milieu de l'écart premier.** Quantité PUREMENT élémentaire :
`(p m + p (m+1))/2 − θ(p m)`. -/
def primeGapMidpointError (m : ℕ) : ℝ :=
  ((p m : ℝ) + (p (m + 1) : ℝ)) / 2 - chebyshevθ (p m)

/-- Identité algébrique de recentrage : la primitive du carré sur l'écart se décompose
EXACTEMENT en (longueur)·(erreur au milieu)² + (longueur)³/12. -/
theorem cube_difference_midpoint_identity (a b c : ℝ) :
    ((b - c) ^ 3 - (a - c) ^ 3) / 3
      = (b - a) * ((a + b) / 2 - c) ^ 2 + (b - a) ^ 3 / 12 := by
  ring

/-- **MINORATION EXACTE — le contenu arithmétique du verrou.** Le terme d'écart premier
domine `g_m · (erreur au milieu)² / p(m+1)²`. C'est la quantité PRÉCISE que l'histoire
des nombres premiers devrait contrôler : la déviation de `θ(p m)` par rapport au milieu
de l'écart, pondérée par `g_m / p(m+1)²`. Aucune valeur absolue prématurée, aucune
hypothèse. -/
theorem primeGapExactMellinTerm_lower_bound (m : ℕ) :
    ((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2 / (p (m + 1) : ℝ) ^ 2
      ≤ primeGapExactMellinTerm m := by
  set a : ℝ := (p m : ℝ) with ha
  set b : ℝ := (p (m + 1) : ℝ) with hb
  set c : ℝ := chebyshevθ (p m) with hc
  have hapos : (0 : ℝ) < a := p_pos_real m
  have hab : a < b := p_lt_p_succ_real m
  have hbpos : (0 : ℝ) < b := lt_trans hapos hab
  have hb2 : (0 : ℝ) < b ^ 2 := by positivity
  -- majorer l'intégrande par le bas en remplaçant `t²` par `b²`
  have hmono : (∫ t in a..b, (t - c) ^ 2 / b ^ 2)
      ≤ ∫ t in a..b, (t - c) ^ 2 / t ^ 2 := by
    refine intervalIntegral.integral_mono_on hab.le ?_
      (exact_gap_integrand_intervalIntegrable m c) ?_
    · exact (((continuous_id.sub continuous_const).pow 2).div_const _).intervalIntegrable _ _
    · intro t ht
      have htpos : (0 : ℝ) < t := lt_of_lt_of_le hapos ht.1
      have ht2 : t ^ 2 ≤ b ^ 2 := by nlinarith [ht.2, htpos.le]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) ht2
  -- calcul exact de l'intégrale minorante
  have hconst : (∫ t in a..b, (t - c) ^ 2 / b ^ 2)
      = ((b - c) ^ 3 - (a - c) ^ 3) / 3 / b ^ 2 := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2) c]
    rw [integral_pow]
    ring
  rw [hconst, cube_difference_midpoint_identity] at hmono
  have hbridge : (∫ t in a..b, (thetaErrorReal t) ^ 2 / t ^ 2)
      = ∫ t in a..b, (t - c) ^ 2 / t ^ 2 := thetaLocalEnergy_prime_gap_integrand_eq m
  rw [← thetaLocalEnergy_prime_gap_exact m, ← ha, ← hb, hbridge]
  refine le_trans ?_ hmono
  have hcube : (0 : ℝ) ≤ (b - a) ^ 3 / 12 := by
    have : (0 : ℝ) ≤ b - a := by linarith
    positivity
  have hmid : ((a + b) / 2 - c) = primeGapMidpointError m := by
    unfold primeGapMidpointError
    rw [← ha, ← hb, ← hc]
  rw [hmid]
  rw [div_le_div_iff_of_pos_right hb2]
  linarith [hcube]

/-- **MAJORATION EXACTE — miroir strict de `primeGapExactMellinTerm_lower_bound`.**
Même identité de recentrage, mais en remplaçant `t²` par la borne INFÉRIEURE `p m ²`
de l'intervalle au lieu de la borne supérieure. Le terme d'écart premier est donc
ENCADRÉ par la même quantité arithmétique élémentaire — l'erreur de `θ` au point milieu
de l'écart, pondérée par la longueur de l'écart — à un facteur `(p(m+1)/p m)²` près.

Aucune hypothèse, aucune valeur absolue, aucun objet nouveau : l'énoncé n'utilise que
`p`, `chebyshevθ` (via `primeGapMidpointError`) et `cube_difference_midpoint_identity`.

C'est la borne SUPÉRIEURE que la chaîne terminale du FRONT A réclamait. -/
theorem primeGapExactMellinTerm_upper_bound (m : ℕ) :
    primeGapExactMellinTerm m
      ≤ (((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2
          + ((p (m + 1) : ℝ) - (p m : ℝ)) ^ 3 / 12) / (p m : ℝ) ^ 2 := by
  set a : ℝ := (p m : ℝ) with ha
  set b : ℝ := (p (m + 1) : ℝ) with hb
  set c : ℝ := chebyshevθ (p m) with hc
  have hapos : (0 : ℝ) < a := p_pos_real m
  have hab : a < b := p_lt_p_succ_real m
  have ha2 : (0 : ℝ) < a ^ 2 := by positivity
  -- majorer l'intégrande en remplaçant `t²` par `a²` (borne inférieure de l'intervalle)
  have hmono : (∫ t in a..b, (t - c) ^ 2 / t ^ 2)
      ≤ ∫ t in a..b, (t - c) ^ 2 / a ^ 2 := by
    refine intervalIntegral.integral_mono_on hab.le
      (exact_gap_integrand_intervalIntegrable m c) ?_ ?_
    · exact (((continuous_id.sub continuous_const).pow 2).div_const _).intervalIntegrable _ _
    · intro t ht
      have htpos : (0 : ℝ) < t := lt_of_lt_of_le hapos ht.1
      have ht2 : a ^ 2 ≤ t ^ 2 := by nlinarith [ht.1, hapos.le]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) ht2
  -- calcul exact de l'intégrale majorante
  have hconst : (∫ t in a..b, (t - c) ^ 2 / a ^ 2)
      = ((b - c) ^ 3 - (a - c) ^ 3) / 3 / a ^ 2 := by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2) c]
    rw [integral_pow]
    ring
  rw [hconst, cube_difference_midpoint_identity] at hmono
  have hmid : ((a + b) / 2 - c) = primeGapMidpointError m := by
    unfold primeGapMidpointError
    rw [← ha, ← hb, ← hc]
  rw [hmid] at hmono
  have hbridge : (∫ t in a..b, (thetaErrorReal t) ^ 2 / t ^ 2)
      = ∫ t in a..b, (t - c) ^ 2 / t ^ 2 := thetaLocalEnergy_prime_gap_integrand_eq m
  rw [← thetaLocalEnergy_prime_gap_exact m, ← ha, ← hb, hbridge]
  exact hmono

/-- **ENCADREMENT EXACT DU TERME D'ÉCART PREMIER.** Réunion des deux bornes déjà
compilées : la même quantité arithmétique élémentaire encadre le terme, à un facteur
`(p (m+1) / p m)²` près. -/
theorem primeGapExactMellinTerm_sandwich (m : ℕ) :
    ((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2 / (p (m + 1) : ℝ) ^ 2
        ≤ primeGapExactMellinTerm m
      ∧ primeGapExactMellinTerm m
        ≤ (((p (m + 1) : ℝ) - (p m : ℝ)) * (primeGapMidpointError m) ^ 2
            + ((p (m + 1) : ℝ) - (p m : ℝ)) ^ 3 / 12) / (p m : ℝ) ^ 2 :=
  ⟨primeGapExactMellinTerm_lower_bound m, primeGapExactMellinTerm_upper_bound m⟩

/-! ## 3. Recomposition exacte de Chasles sur une plage de premiers -/

/-- **Énergie exacte de Mellin sur la plage de premiers `[p m₀, p m₁]`.** Somme finie,
purement élémentaire, à signe conservé. -/
def primeGapExactMellinEnergy (m₀ m₁ : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico m₀ m₁, primeGapExactMellinTerm k

theorem primeGapExactMellinEnergy_nonneg (m₀ m₁ : ℕ) :
    0 ≤ primeGapExactMellinEnergy m₀ m₁ :=
  Finset.sum_nonneg fun k _ => primeGapExactMellinTerm_nonneg k

/-- **Recomposition EXACTE (Chasles).** L'énergie de Mellin continue sur `[p m₀, p m₁]`
est EXACTEMENT la somme finie des termes d'écart premier. Égalité, pas majoration. -/
theorem theta_mellin_prime_bracket_exact {m₀ m₁ : ℕ} (h : m₀ ≤ m₁) :
    (∫ t in (p m₀ : ℝ)..(p m₁ : ℝ), (thetaErrorReal t) ^ 2 / t ^ 2)
      = primeGapExactMellinEnergy m₀ m₁ := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := fun t => (thetaErrorReal t) ^ 2 / t ^ 2) (a := fun k => (p k : ℝ)) h
    (fun k _ => by
      refine ((exact_gap_integrand_intervalIntegrable k (chebyshevθ (p k))).congr_ae ?_)
      have hb := (p_lt_p_succ_real k)
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (p (k + 1) : ℝ) := by
        rw [MeasureTheory.ae_iff]
        simpa using (MeasureTheory.measure_singleton (μ := volume) ((p (k + 1) : ℝ)))
      filter_upwards [MeasureTheory.ae_restrict_of_ae hne,
        MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t htne htmem
      rw [Set.uIoc_of_le hb.le] at htmem
      rw [thetaErrorReal_eq_sub_chebyshev_on_gap htmem.1.le
        (lt_of_le_of_ne htmem.2 htne)])
  rw [← hsum]
  unfold primeGapExactMellinEnergy
  exact Finset.sum_congr rfl fun k _ => thetaLocalEnergy_prime_gap_exact k

/-! ## 4. Domination de la fenêtre dyadique -/

/-- La fenêtre dyadique `[e^U, 2e^U]` est dominée par la somme exacte sur les premiers
`[p 1, p ⌈2e^U⌉₊]`, pour `U ≥ log 3`. Même extension d'intervalle que
`thetaMellinLocalEnergy_le_canonical_discrete_energy`, mais la borne d'arrivée est
maintenant la somme EXACTE, pas la majoration `2a²+2b²`. -/
theorem thetaMellinLocalEnergy_le_primeGapExactMellinEnergy
    {U : ℝ} (hU : Real.log 3 ≤ U) :
    thetaMellinLocalEnergy U ≤ primeGapExactMellinEnergy 1 ⌈2 * Real.exp U⌉₊ := by
  set m1 : ℕ := ⌈2 * Real.exp U⌉₊ with hm1def
  have heU3 : (3 : ℝ) ≤ Real.exp U := by
    have hmono := Real.exp_le_exp.mpr hU
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hmono
  have hp1 : (p 1 : ℝ) = 3 := by exact_mod_cast p_one
  have hca : (p 1 : ℝ) ≤ Real.exp U := by rw [hp1]; exact heU3
  have hab : Real.exp U ≤ 2 * Real.exp U := by linarith [Real.exp_pos U]
  have hm1_ge : (2 : ℝ) * Real.exp U ≤ (m1 : ℝ) := by rw [hm1def]; exact Nat.le_ceil _
  have hp_ge_index : ∀ k : ℕ, (k : ℝ) ≤ (p k : ℝ) := fun k => by exact_mod_cast le_p k
  have hbd : 2 * Real.exp U ≤ (p m1 : ℝ) := le_trans hm1_ge (hp_ge_index m1)
  have hm1_ge1 : 1 ≤ m1 := by
    have h6 : (6 : ℝ) ≤ (m1 : ℝ) := by nlinarith [hm1_ge, heU3]
    have : (1 : ℝ) ≤ (m1 : ℝ) := by linarith
    exact_mod_cast this
  have hIf : IntervalIntegrable (fun t => (thetaErrorReal t) ^ 2 / t ^ 2)
      volume (p 1 : ℝ) (p m1 : ℝ) :=
    IntervalIntegrable.trans_iterate_Ico (a := fun k => (p k : ℝ)) (m := 1) (n := m1) hm1_ge1
      (fun k hk => thetaLocalEnergy_prime_gap_intervalIntegrable
        (by rw [Set.mem_Ico] at hk; omega))
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (p 1 : ℝ) (p m1 : ℝ))]
      (fun t => (thetaErrorReal t) ^ 2 / t ^ 2) :=
    Filter.Eventually.of_forall (fun t => by positivity)
  have hext := intervalIntegral.integral_mono_interval hca hab hbd hf_nonneg hIf
  calc thetaMellinLocalEnergy U
      = ∫ t in Real.exp U..(2 * Real.exp U), (thetaErrorReal t) ^ 2 / t ^ 2 := rfl
    _ ≤ ∫ t in (p 1 : ℝ)..(p m1 : ℝ), (thetaErrorReal t) ^ 2 / t ^ 2 := hext
    _ = primeGapExactMellinEnergy 1 m1 := theta_mellin_prime_bracket_exact hm1_ge1

/-! ## 5. Le verrou prime-side, sous sa forme la plus élémentaire -/

/-- **LE VERROU EXACT CÔTÉ PREMIERS.** Sous-exponentialité de la somme finie, purement
élémentaire, construite depuis `p` et `chebyshevθ` seuls. Aucun zéro, aucun objet
spectral, aucune ligne critique n'entre dans cet énoncé.

NON PROUVÉ — ni ici, ni ailleurs dans ce dépôt. De force RH. -/
def PrimeGapExactMellinSubexponential : Prop :=
  ∀ ε > 0, ∃ C > 0, ∀ U ≥ 0,
    primeGapExactMellinEnergy 1 ⌈2 * Real.exp U⌉₊ ≤ C * Real.exp (ε * U)

/-- **MAJORATION COLLECTIVE DE L'ÉNERGIE.** L'énergie exacte de Mellin sur toute la
plage `[p m₀, p m₁]` est majorée par la somme finie, purement élémentaire, des
majorants d'écart. Porteur : la plage ENTIÈRE, pas un écart isolé. -/
theorem primeGapExactMellinEnergy_le_midpoint_majorant (m₀ m₁ : ℕ) :
    primeGapExactMellinEnergy m₀ m₁
      ≤ ∑ k ∈ Finset.Ico m₀ m₁,
          ((((p (k + 1) : ℝ) - (p k : ℝ)) * (primeGapMidpointError k) ^ 2
            + ((p (k + 1) : ℝ) - (p k : ℝ)) ^ 3 / 12) / (p k : ℝ) ^ 2) :=
  Finset.sum_le_sum fun k _ => primeGapExactMellinTerm_upper_bound k

/-- **RÉDUCTION DU VERROU FRONT A.** `PrimeGapExactMellinSubexponential` est impliquée
par la sous-exponentialité du majorant élémentaire ci-dessus, qui ne fait plus intervenir
aucune intégrale : uniquement les écarts premiers `p (k+1) − p k` et l'erreur de `θ`
au point milieu de chaque écart.

ATTENTION (garde logique §14.5) : ce théorème est une RÉDUCTION conditionnelle. Il ne
prouve pas que son hypothèse est réalisable, et l'accepter dans un contexte ne démontre
l'existence d'aucun témoin. -/
theorem primeGapExactMellinSubexponential_of_midpoint_majorant
    (h : ∀ ε > 0, ∃ C > 0, ∀ U ≥ 0,
      ∑ k ∈ Finset.Ico 1 ⌈2 * Real.exp U⌉₊,
          ((((p (k + 1) : ℝ) - (p k : ℝ)) * (primeGapMidpointError k) ^ 2
            + ((p (k + 1) : ℝ) - (p k : ℝ)) ^ 3 / 12) / (p k : ℝ) ^ 2)
        ≤ C * Real.exp (ε * U)) :
    PrimeGapExactMellinSubexponential := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨C, hC, fun U hU => ?_⟩
  exact le_trans (primeGapExactMellinEnergy_le_midpoint_majorant 1 ⌈2 * Real.exp U⌉₊) (hb U hU)

theorem subexponential_thetaMellin_of_primeGapExact
    (h : PrimeGapExactMellinSubexponential) :
    Subexponential thetaMellinLocalEnergy := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := h ε hε
  refine ⟨C + 12 * (Real.log 4) ^ 2 + 1, by positivity, ?_⟩
  intro U hU0
  have hexp1 : (1 : ℝ) ≤ Real.exp (ε * U) :=
    Real.one_le_exp (by positivity)
  have hEnonneg : 0 ≤ thetaMellinLocalEnergy U := thetaMellinLocalEnergy_nonneg hU0
  by_cases hcase : Real.log 3 ≤ U
  · have h1 := thetaMellinLocalEnergy_le_primeGapExactMellinEnergy hcase
    have h2 := hb U hU0
    nlinarith [Real.exp_pos (ε * U), sq_nonneg (Real.log 4)]
  · push_neg at hcase
    have hcrude := thetaMellinLocalEnergy_le_exp_bound hU0
    have hlt3 : Real.exp U < 3 := by
      have := Real.exp_lt_exp.mpr hcase
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] at this
    have hchain : thetaMellinLocalEnergy U ≤ 12 * (Real.log 4) ^ 2 := by
      nlinarith [hcrude, sq_nonneg (Real.log 4), hlt3]
    nlinarith [hchain, hexp1, sq_nonneg (Real.log 4),
      primeGapExactMellinEnergy_nonneg 1 ⌈2 * Real.exp U⌉₊]

/-- **COMPOSITION TERMINALE.** La sous-exponentialité de la somme finie exacte sur les
écarts premiers suffit pour l'hypothèse de Riemann.

Théorème CONDITIONNEL. `PrimeGapExactMellinSubexponential` n'est pas prouvée. -/
theorem riemann_hypothesis_from_prime_gap_exact_mellin_subexponential
    (h : PrimeGapExactMellinSubexponential) : RiemannHypothesis :=
  riemann_hypothesis_from_thetaMellin_subexponential
    (subexponential_thetaMellin_of_primeGapExact h)

end RhGap

/-!
## Audit d'axiomes — Tour 10Y
-/

#print axioms RhGap.thetaErrorReal_eq_sub_chebyshev_on_gap
#print axioms RhGap.thetaLocalEnergy_prime_gap_exact
#print axioms RhGap.primeGapExactMellinTerm_nonneg
#print axioms RhGap.cube_difference_midpoint_identity
#print axioms RhGap.primeGapExactMellinTerm_lower_bound
#print axioms RhGap.primeGapExactMellinTerm_upper_bound
#print axioms RhGap.primeGapExactMellinTerm_sandwich
#print axioms RhGap.primeGapExactMellinEnergy_le_midpoint_majorant
#print axioms RhGap.primeGapExactMellinSubexponential_of_midpoint_majorant
#print axioms RhGap.theta_mellin_prime_bracket_exact
#print axioms RhGap.thetaMellinLocalEnergy_le_primeGapExactMellinEnergy
#print axioms RhGap.subexponential_thetaMellin_of_primeGapExact
#print axioms RhGap.riemann_hypothesis_from_prime_gap_exact_mellin_subexponential
