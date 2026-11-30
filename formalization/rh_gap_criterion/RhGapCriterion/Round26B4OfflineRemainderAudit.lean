/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.OfflineZeroIncompatibility
import RhGapCriterion.OfflineZeroOrbitDecomposition
import RhGapCriterion.ZetaConjugationOrbit

/-!
# Audit du coût exact de `WindowRemainderNonCancellation` sur la route « zéro hors
ligne » (`zeroChannelRemainder`)

Ce fichier n'ouvre AUCUNE nouvelle route de preuve et ne remplace RIEN de ce qui est
déjà compilé dans `OfflineZeroIncompatibility.lean` / `OfflineZeroOrbitDecomposition.lean`.
Il audite formellement la seule hypothèse ouverte, RH-forte, déjà nommée
`WindowRemainderNonCancellation`, en calculant EXACTEMENT ce qu'elle coûte une fois
appliquée au reste concret `zeroChannelRemainder ρ` produit par la décomposition
orbite/reste de M.37 item 5
(`offline_zero_channel_orbit_rest_expansion_of_im_ne_zero`).

**Constat mathématique exact (déjà contenu, sans reformulation, dans le docstring de
`offline_zero_channel_orbit_rest_expansion_of_im_ne_zero`) :** pour un zéro non trivial
`ρ` hors ligne (`1/2 < ρ.re`) avec `ρ.im ≠ 0`, le conjugué `conj ρ` est lui aussi un
zéro non trivial (`isNontrivialZetaZero_conj_iff`), de MÊME multiplicité exacte
(`zetaZeroMultiplicity_conj`), donc son amplitude `offlineZeroAmplitude (conj ρ)` est
NON NULLE et son mode croît EXACTEMENT au même taux `exp((ρ.re - 1/2)·U)` que celui de
`ρ`. Or `zeroChannelRemainder ρ U` se décompose EXACTEMENT (théorème déjà compilé,
cas générique `ρ.im ≠ 0`) en la somme de ce mode conjugué et d'un reste
`offlineZeroChannelTail hzero U` portant sur TOUS LES AUTRES zéros non triviaux.

**Ce que ce fichier prouve, sans nouvel axiome, sans hypothèse RH, sans borner
`offlineZeroChannelTail` par un calcul fini :**

1. `offlineZeroAmplitude_conj_ne_zero` — l'amplitude du mode conjugué est non nulle.
2. `tail_norm_lower_bound_of_windowRemainderNonCancellation` — SI la prémisse ouverte
   `WindowRemainderNonCancellation` s'applique à `zeroChannelRemainder ρ` au taux
   `ρ.re`, ALORS elle force une minoration explicite et quantitative de la norme du
   reste `offlineZeroChannelTail hzero U`, portant sur TOUS les zéros autres que
   l'orbite `{ρ, conj ρ}`, valable pour tout `U` assez grand : le reste ne peut pas
   être négligeable devant `exp((ρ.re - 1/2)·U)`.
3. `tail_not_windowRemainderNonCancellation_of_windowRemainderNonCancellation` — le
   coût exact : la MÊME prémisse `WindowRemainderNonCancellation` ne peut PAS
   s'appliquer simultanément à `zeroChannelRemainder ρ` (le reste après avoir retiré
   SEULEMENT le mode de `ρ`) et au reste plus profond `offlineZeroChannelTail hzero`
   (après avoir retiré en plus le mode du conjugué) — les deux instances de
   l'hypothèse ouverte se contredisent l'une l'autre au même taux `ρ.re`. Ceci est une
   preuve directe, par l'absurde, à partir de (2) et de la définition même de
   `WindowRemainderNonCancellation` — aucun axiome nouveau, aucune borne numérique
   admise, aucune hypothèse de sous-exponentialité au-delà de ce qui est cité.

**Ce qui N'EST PAS prouvé ici :** ni `WindowRemainderNonCancellation
(zeroChannelRemainder ρ) ρ.re`, ni sa négation, ni `WindowRemainderNonCancellation
(offlineZeroChannelTail hzero) ρ.re`, ni sa négation, ne sont établis
inconditionnellement — ce sont, l'une comme l'autre, des affirmations RH-fortes sur le
comportement du reste infini de la somme des zéros, hors du périmètre de ce fichier.
Ce qui est établi est uniquement leur INCOMPATIBILITÉ MUTUELLE au même taux `ρ.re` :
poser la prémisse ouverte sur `zeroChannelRemainder ρ` est EXACTEMENT aussi coûteux
que de la refuser sur `offlineZeroChannelTail hzero`. `rh_claimed = false`.
-/

open scoped ComplexConjugate
open Complex

noncomputable section

namespace RhGap

/-! ## 1. Non-nullité de l'amplitude du mode conjugué -/

/-- **Le mode du zéro conjugué a une amplitude non nulle.** Conséquence directe de
`offline_zero_mode_amplitude_ne_zero` appliqué à `conj ρ` : `conj ρ` est un zéro non
trivial (`isNontrivialZetaZero_conj_iff`) de partie réelle `ρ.re` (`Complex.conj_re`),
donc hors ligne dès que `ρ` l'est. -/
theorem offlineZeroAmplitude_conj_ne_zero {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ)
    (hoff : 1 / 2 < ρ.re) :
    offlineZeroAmplitude ((starRingEnd ℂ) ρ) ≠ 0 := by
  have hconjzero : IsNontrivialZetaZero ((starRingEnd ℂ) ρ) :=
    (isNontrivialZetaZero_conj_iff ρ).mpr hzero
  have hconjoff : 1 / 2 < ((starRingEnd ℂ) ρ).re := by
    rw [Complex.conj_re]; exact hoff
  exact offline_zero_mode_amplitude_ne_zero hconjzero hconjoff

/-! ## 2. Le reste au-delà de l'orbite `{ρ, conj ρ}` -/

/-- **Le reste du canal-zéro au-delà de l'orbite `{ρ, conj ρ}`.** Exactement le second
terme du membre de droite de
`offline_zero_channel_orbit_rest_expansion_of_im_ne_zero`, nommé séparément pour
pouvoir énoncer les théorèmes d'audit ci-dessous : `exp(-U/2)` fois le tsum du reste
non-trivial en dehors de l'orbite de conjugaison de `ρ`. -/
noncomputable def offlineZeroChannelTail {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ)
    (U : ℝ) : ℂ :=
  (Real.exp (-U / 2) : ℂ) *
    (∑' ρ' : { ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''} //
          ρ' ∉ offlineZeroOrbitFinset hzero },
        nontrivialZeroResidueTerm (Real.exp U)
          (ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''}))

/-- **Réénoncé de la décomposition orbite/reste (M.37 item 5) avec le nom
`offlineZeroChannelTail`.** Identique, terme à terme, à
`offline_zero_channel_orbit_rest_expansion_of_im_ne_zero` — aucun contenu nouveau, un
simple changement d'habillage vers la définition ci-dessus. -/
theorem zeroChannelRemainder_eq_conjMode_add_tail
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) {U : ℝ} (hU : 0 < U) :
    zeroChannelRemainder ρ U
      = zeroMode ((starRingEnd ℂ) ρ) (offlineZeroAmplitude ((starRingEnd ℂ) ρ)) U
          + offlineZeroChannelTail hzero U :=
  offline_zero_channel_orbit_rest_expansion_of_im_ne_zero hzero him U hU

/-! ## 3. Le coût quantitatif de `WindowRemainderNonCancellation` sur ce reste -/

/-- **Minoration exacte forcée sur `offlineZeroChannelTail` par la prémisse ouverte
appliquée à `zeroChannelRemainder ρ`.** SI `WindowRemainderNonCancellation
(zeroChannelRemainder ρ) ρ.re` (hypothèse ouverte, RH-forte, non prouvée ici), ALORS,
pour le MÊME `ε` fourni par cette hypothèse, pour tout `η > 0`, pour tout `U` assez
grand, la norme du reste au-delà de l'orbite `{ρ, conj ρ}` est minorée par l'amplitude
EXACTE du mode conjugué moins une correction sous-exponentielle de taux `ρ.re - 1/2 -
ε`. Preuve : inégalité triangulaire renversée (`norm_sub_norm_le`) appliquée à
`zeroChannelRemainder ρ U = conjMode U + tail U`. -/
theorem tail_norm_lower_bound_of_windowRemainderNonCancellation
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (_hoff : 1 / 2 < ρ.re) (him : ρ.im ≠ 0)
    (hnc : WindowRemainderNonCancellation (zeroChannelRemainder ρ) ρ.re) :
    ∃ ε > 0, ∀ η > 0, ∃ U₀ : ℝ, ∀ U ≥ U₀,
      ‖offlineZeroAmplitude ((starRingEnd ℂ) ρ)‖ * Real.exp ((ρ.re - 1 / 2) * U)
        - η * Real.exp ((ρ.re - 1 / 2 - ε) * U) ≤ ‖offlineZeroChannelTail hzero U‖ := by
  obtain ⟨ε, hε, hbound⟩ := hnc
  refine ⟨ε, hε, ?_⟩
  intro η hη
  obtain ⟨U₀, hU₀⟩ := hbound η hη
  refine ⟨max U₀ 1, ?_⟩
  intro U hU
  have hU0 : (0 : ℝ) < U := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hU)
  have hUU0 : U₀ ≤ U := le_trans (le_max_left _ _) hU
  have hexpand := zeroChannelRemainder_eq_conjMode_add_tail hzero him hU0
  set conjMode := zeroMode ((starRingEnd ℂ) ρ) (offlineZeroAmplitude ((starRingEnd ℂ) ρ)) U
    with hconjMode_def
  have htail_eq : offlineZeroChannelTail hzero U = zeroChannelRemainder ρ U - conjMode := by
    rw [hexpand]; ring
  have hmode : ‖conjMode‖
      = ‖offlineZeroAmplitude ((starRingEnd ℂ) ρ)‖ * Real.exp ((ρ.re - 1 / 2) * U) := by
    rw [hconjMode_def, zeroMode_norm, Complex.conj_re]
  have hrem : ‖zeroChannelRemainder ρ U‖ ≤ η * Real.exp ((ρ.re - 1 / 2 - ε) * U) :=
    hU₀ U hUU0
  have hrev : ‖conjMode‖ - ‖zeroChannelRemainder ρ U‖ ≤ ‖conjMode - zeroChannelRemainder ρ U‖ :=
    norm_sub_norm_le _ _
  have hswap : ‖conjMode - zeroChannelRemainder ρ U‖ = ‖offlineZeroChannelTail hzero U‖ := by
    rw [htail_eq, ← norm_neg]; ring_nf
  rw [hmode] at hrev
  rw [hswap] at hrev
  linarith [hrev, hrem]

/-! ## 4. Incompatibilité mutuelle des deux instances de la prémisse ouverte -/

/-- Borne technique auxiliaire : pour `ε > 0` et `U ≥ 1/ε`, `exp(-(ε·U)) ≤ 1/2`.
Utilisée uniquement pour rendre explicite le seuil `U` où deux corrections
sous-exponentielles de taux différents deviennent simultanément `≤ 1/2`. -/
private theorem exp_neg_le_half_of_ge_inv {ε U : ℝ} (hε : 0 < ε) (hU : 1 / ε ≤ U) :
    Real.exp (-(ε * U)) ≤ 1 / 2 := by
  have hεU : (1 : ℝ) ≤ ε * U := by
    rw [div_le_iff₀ hε] at hU
    nlinarith [hU]
  have h2 : (2 : ℝ) ≤ Real.exp (ε * U) := by
    have hlin := Real.add_one_le_exp (ε * U)
    linarith
  rw [Real.exp_neg]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hinv := one_div_le_one_div_of_le h2pos h2
  simpa using hinv

/-- **Le coût exact : les deux instances de `WindowRemainderNonCancellation` sur
`zeroChannelRemainder ρ` et sur le reste plus profond `offlineZeroChannelTail hzero`
sont mutuellement incompatibles, au même taux `ρ.re`.** Preuve directe par l'absurde à
partir de (3) : si les deux hypothèses tenaient simultanément, l'amplitude non nulle
`‖offlineZeroAmplitude (conj ρ)‖` du mode conjugué serait à la fois minorée par une
constante positive et majorée par une quantité qui tend vers `0` (deux corrections
sous-exponentielles, chacune de taux strictement négatif exponentiel relatif),
contradiction quantitative rendue explicite ci-dessous, sans passage à la limite. -/
theorem tail_not_windowRemainderNonCancellation_of_windowRemainderNonCancellation
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re) (him : ρ.im ≠ 0)
    (hnc : WindowRemainderNonCancellation (zeroChannelRemainder ρ) ρ.re) :
    ¬ WindowRemainderNonCancellation (offlineZeroChannelTail hzero) ρ.re := by
  intro hnc_tail
  obtain ⟨ε, hε, hbound⟩ :=
    tail_norm_lower_bound_of_windowRemainderNonCancellation hzero hoff him hnc
  obtain ⟨ε', hε', hbound'⟩ := hnc_tail
  have hAne : offlineZeroAmplitude ((starRingEnd ℂ) ρ) ≠ 0 :=
    offlineZeroAmplitude_conj_ne_zero hzero hoff
  set A := ‖offlineZeroAmplitude ((starRingEnd ℂ) ρ)‖ with hA_def
  have hApos : 0 < A := norm_pos_iff.mpr hAne
  obtain ⟨U₁, hU₁⟩ := hbound (A / 4) (by linarith)
  obtain ⟨U₂, hU₂⟩ := hbound' (A / 4) (by linarith)
  set U := max U₁ (max U₂ (max (1 / ε) (1 / ε'))) with hU_def
  have hUU1 : U₁ ≤ U := le_max_left _ _
  have hUU2 : U₂ ≤ max U₂ (max (1 / ε) (1 / ε')) := le_max_left _ _
  have hUU2' : U₂ ≤ U := le_trans hUU2 (le_max_right _ _)
  have hUe1 : (1 / ε) ≤ max (1 / ε) (1 / ε') := le_max_left _ _
  have hUe1' : (1 / ε) ≤ U :=
    le_trans hUe1 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hUe2 : (1 / ε') ≤ max (1 / ε) (1 / ε') := le_max_right _ _
  have hUe2' : (1 / ε') ≤ U :=
    le_trans hUe2 (le_trans (le_max_right _ _) (le_max_right _ _))
  have h1 := hU₁ U hUU1
  have h2 := hU₂ U hUU2'
  -- combine: A * exp(cU) - (A/4) * exp((c-ε)U) ≤ ‖tail U‖ ≤ (A/4) * exp((c-ε')U)
  have hcomb : A * Real.exp ((ρ.re - 1 / 2) * U)
      ≤ (A / 4) * Real.exp ((ρ.re - 1 / 2 - ε) * U)
        + (A / 4) * Real.exp ((ρ.re - 1 / 2 - ε') * U) := by
    have := le_trans h1 h2
    linarith [this]
  have hfact1 :
      Real.exp ((ρ.re - 1 / 2 - ε) * U)
        = Real.exp ((ρ.re - 1 / 2) * U) * Real.exp (-(ε * U)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfact2 :
      Real.exp ((ρ.re - 1 / 2 - ε') * U)
        = Real.exp ((ρ.re - 1 / 2) * U) * Real.exp (-(ε' * U)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hb1 : Real.exp (-(ε * U)) ≤ 1 / 2 := exp_neg_le_half_of_ge_inv hε hUe1'
  have hb2 : Real.exp (-(ε' * U)) ≤ 1 / 2 := exp_neg_le_half_of_ge_inv hε' hUe2'
  have hEpos : 0 < Real.exp ((ρ.re - 1 / 2) * U) := Real.exp_pos _
  have hstep1 : (A / 4) * Real.exp ((ρ.re - 1 / 2 - ε) * U)
      ≤ (A / 4) * (Real.exp ((ρ.re - 1 / 2) * U) * (1 / 2)) := by
    rw [hfact1]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb1 hEpos.le) (by linarith)
  have hstep2 : (A / 4) * Real.exp ((ρ.re - 1 / 2 - ε') * U)
      ≤ (A / 4) * (Real.exp ((ρ.re - 1 / 2) * U) * (1 / 2)) := by
    rw [hfact2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb2 hEpos.le) (by linarith)
  have hfinal : A * Real.exp ((ρ.re - 1 / 2) * U)
      ≤ (A / 4) * Real.exp ((ρ.re - 1 / 2) * U) := by
    calc A * Real.exp ((ρ.re - 1 / 2) * U)
        ≤ (A / 4) * Real.exp ((ρ.re - 1 / 2 - ε) * U)
            + (A / 4) * Real.exp ((ρ.re - 1 / 2 - ε') * U) := hcomb
      _ ≤ (A / 4) * (Real.exp ((ρ.re - 1 / 2) * U) * (1 / 2))
            + (A / 4) * (Real.exp ((ρ.re - 1 / 2) * U) * (1 / 2)) := by linarith
      _ = (A / 4) * Real.exp ((ρ.re - 1 / 2) * U) := by ring
  nlinarith [hfinal, hApos, hEpos]

end RhGap

/-!
## Audit d'axiomes
-/

#print axioms RhGap.offlineZeroAmplitude_conj_ne_zero
#print axioms RhGap.zeroChannelRemainder_eq_conjMode_add_tail
#print axioms RhGap.tail_norm_lower_bound_of_windowRemainderNonCancellation
#print axioms RhGap.tail_not_windowRemainderNonCancellation_of_windowRemainderNonCancellation
