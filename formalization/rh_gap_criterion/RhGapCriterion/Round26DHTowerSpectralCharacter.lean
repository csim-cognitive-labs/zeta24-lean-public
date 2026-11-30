/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4GrammarSpectralSectors

/-!
# Tour 10CV / Round 26-DH — le caractère spectral de la tour

Ce module compile la transformation exacte de la rigidité `u = m·log p` du côté premier
vers le côté spectral.  Il ne s'agit PAS d'une auto-similarité des hauteurs
(`γ ↦ γ/m`), direction que `Round26DG` a montrée neutre.  Il s'agit du multiplicateur

  `towerCharacter P ρ = P ^ (-(ρ - 1/2))`

qui vérifie, sur les points exacts de la tour,

  `exp (-(ρ - 1/2) · (m · log P)) = (towerCharacter P ρ) ^ m`.

L'entier rigide `m` du côté `p^m` devient donc l'indice harmonique d'une suite
géométrique exacte du côté spectral.  Un unique multiplicateur complexe transporte
simultanément les deux coordonnées du zéro :

  `arg` porte la hauteur   `γ`      (phase `-γ log P`),
  `‖·‖` porte le défaut    `β - 1/2` (module `P ^ (-(β - 1/2))`).

Faits compilés ici, tous inconditionnels :

* `towerCharacter_pow` — la transformation exacte tour → suite géométrique ;
* `norm_towerCharacter` / `towerCharacter_eq_modulus_mul_phase` — la séparation
  module/phase, c'est-à-dire défaut/hauteur ;
* `norm_towerCharacter_eq_one_iff` — `‖q‖ = 1 ↔ Re ρ = 1/2` ;
* `towerCharacter_reflect` — la symétrie fonctionnelle agit par `q ↦ (conj q)⁻¹`,
  dont le lieu radialement fixe est exactement le cercle unité ;
* `tendsto_norm_towerCharacter_pow_*` — hors ligne, la tour AMPLIFIE
  géométriquement le défaut au lieu de le reproduire ;
* `primeDirichletWeight_eq_vonMangoldt_mul_towerCharacter` — la SOUDURE : le poids
  de Dirichlet premier déjà compilé se factorise exactement en le poids de von
  Mangoldt `log p · p^(-1/2)` fois le caractère de tour.

Aucune hypothèse de type `W = 0`, `N = N₀`, absence de zéro à droite, ou annulation
de bord n'est utilisée.  Aucun de ces énoncés n'est terminal : ce sont des identités
exactes de transport, pas une exclusion.
-/

open Real Complex Filter
open scoped Topology BigOperators

noncomputable section

namespace RhGap

/-! ### Le multiplicateur de tour -/

/-- Le caractère spectral de la tour attaché à une base `P > 0` et à un point `ρ`,
centré sur la ligne critique.  C'est la valeur en `u = log P` du caractère
`χ_ρ(u) = exp (-(ρ - 1/2) u)`. -/
noncomputable def towerCharacter (P : ℝ) (ρ : ℂ) : ℂ := (P : ℂ) ^ (-(ρ - 1 / 2))

/-- Réécriture de base : pour une base réelle strictement positive, la puissance
complexe est une exponentielle réelle-logarithmique. -/
theorem cpow_ofReal_pos_eq_exp {P : ℝ} (hP : 0 < P) (z : ℂ) :
    (P : ℂ) ^ z = Complex.exp ((Real.log P : ℂ) * z) := by
  have hne : (P : ℂ) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr hP.ne')
  rw [Complex.cpow_def_of_ne_zero hne, Complex.ofReal_log hP.le]

/-- **La transformation exacte.**  Sur les points de tour `u = m · log P`, le caractère
spectral centré devient la puissance `m`-ième d'un unique multiplicateur complexe.
L'entier rigide du côté premier devient l'indice harmonique du côté spectral. -/
theorem towerCharacter_pow {P : ℝ} (hP : 0 < P) (ρ : ℂ) (m : ℕ) :
    Complex.exp (-(ρ - 1 / 2) * ((m : ℂ) * (Real.log P : ℂ)))
      = (towerCharacter P ρ) ^ m := by
  unfold towerCharacter
  rw [cpow_ofReal_pos_eq_exp hP, ← Complex.exp_nat_mul]
  ring_nf

/-! ### Séparation module / phase : défaut et hauteur -/

/-- Le module du caractère de tour ne voit que le défaut horizontal `Re ρ - 1/2`. -/
theorem norm_towerCharacter {P : ℝ} (hP : 0 < P) (ρ : ℂ) :
    ‖towerCharacter P ρ‖ = P ^ (-(ρ.re - 1 / 2)) := by
  unfold towerCharacter
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hP]
  norm_num

/-- Le caractère de tour se factorise exactement en (module portant le défaut) fois
(phase portant la hauteur `γ = Im ρ`). -/
theorem towerCharacter_eq_modulus_mul_phase {P : ℝ} (hP : 0 < P) (ρ : ℂ) :
    towerCharacter P ρ
      = ((P ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ)
          * Complex.exp (-(ρ.im * Real.log P) * Complex.I) := by
  unfold towerCharacter
  rw [cpow_ofReal_pos_eq_exp hP, Real.rpow_def_of_pos hP, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

/-- **La ligne critique est exactement le cercle unité du multiplicateur de tour.**
Pour toute base `P > 1`, `‖q‖ = 1` si et seulement si `Re ρ = 1/2`. -/
theorem norm_towerCharacter_eq_one_iff {P : ℝ} (hP : 1 < P) (ρ : ℂ) :
    ‖towerCharacter P ρ‖ = 1 ↔ ρ.re = 1 / 2 := by
  have hP0 : (0 : ℝ) < P := lt_trans zero_lt_one hP
  rw [norm_towerCharacter hP0, Real.rpow_def_of_pos hP0, Real.exp_eq_one_iff]
  have hlog : Real.log P ≠ 0 := ne_of_gt (Real.log_pos hP)
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hlog
    · linarith [neg_eq_zero.mp h']
  · intro h
    rw [h]
    ring

/-! ### La symétrie fonctionnelle agit par `q ↦ (conj q)⁻¹` -/

/-- Le partenaire fonctionnel `ρ⋆ = 1 - conj ρ` porte exactement le multiplicateur
réciproque-conjugué.  Le lieu radialement fixe de `q ↦ (conj q)⁻¹` est le cercle unité,
donc précisément `Re ρ = 1/2`. -/
theorem towerCharacter_reflect {P : ℝ} (hP : 0 < P) (ρ : ℂ) :
    towerCharacter P (1 - (starRingEnd ℂ) ρ)
      = ((starRingEnd ℂ) (towerCharacter P ρ))⁻¹ := by
  have harg : (P : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hP.le]
    exact ne_of_lt Real.pi_pos
  have hconj : (P : ℂ) ^ ((starRingEnd ℂ) (ρ - 1 / 2))
      = (starRingEnd ℂ) ((P : ℂ) ^ (ρ - 1 / 2)) := by
    rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
  unfold towerCharacter
  have hstep : -((1 - (starRingEnd ℂ) ρ) - 1 / 2) = (starRingEnd ℂ) (ρ - 1 / 2) := by
    simp only [map_sub, map_div₀, map_one, map_ofNat]
    ring
  rw [hstep, hconj, ← map_inv₀, ← Complex.cpow_neg]
  simp

/-- Sur la ligne critique la tour est purement unitaire : elle ne fait que tourner
en phase, sans composante radiale. -/
theorem norm_towerCharacter_pow_eq_one_of_critical
    {P : ℝ} (hP : 0 < P) {ρ : ℂ} (hρ : ρ.re = 1 / 2) (m : ℕ) :
    ‖(towerCharacter P ρ) ^ m‖ = 1 := by
  rw [norm_pow, norm_towerCharacter hP, hρ]
  simp

/-- Le module de l'étage `m` de la tour est exactement `P ^ (-m (Re ρ - 1/2))`. -/
theorem norm_towerCharacter_pow {P : ℝ} (hP : 0 < P) (ρ : ℂ) (m : ℕ) :
    ‖(towerCharacter P ρ) ^ m‖ = P ^ (-((m : ℝ) * (ρ.re - 1 / 2))) := by
  rw [norm_pow, norm_towerCharacter hP, ← Real.rpow_natCast (P ^ (-(ρ.re - 1 / 2))) m,
    ← Real.rpow_mul hP.le]
  ring_nf

/-! ### Hors ligne, la tour AMPLIFIE le défaut -/

/-- Pour un point strictement à droite de la ligne critique, la tour n'est pas
unitaire : son module décroît géométriquement vers `0`.  La tour amplifie donc le
défaut hors ligne au lieu de le reproduire en nouvelles hauteurs. -/
theorem tendsto_norm_towerCharacter_pow_nhds_zero
    {P : ℝ} (hP : 1 < P) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    Tendsto (fun m : ℕ => ‖(towerCharacter P ρ) ^ m‖) atTop (𝓝 0) := by
  have hP0 : (0 : ℝ) < P := lt_trans zero_lt_one hP
  have hlt : ‖towerCharacter P ρ‖ < 1 := by
    rw [norm_towerCharacter hP0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hP (by linarith)
  simpa [norm_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt

/-- Symétriquement, un point strictement à gauche fait diverger géométriquement le
module de la tour. -/
theorem tendsto_norm_towerCharacter_pow_atTop
    {P : ℝ} (hP : 1 < P) {ρ : ℂ} (hρ : ρ.re < 1 / 2) :
    Tendsto (fun m : ℕ => ‖(towerCharacter P ρ) ^ m‖) atTop atTop := by
  have hP0 : (0 : ℝ) < P := lt_trans zero_lt_one hP
  have hgt : 1 < ‖towerCharacter P ρ‖ := by
    rw [norm_towerCharacter hP0]
    exact Real.one_lt_rpow_iff_of_pos hP0 |>.mpr (Or.inl ⟨hP, by linarith⟩)
  simpa [norm_pow] using tendsto_pow_atTop_atTop_of_one_lt hgt

/-- Une paire fonctionnelle hors ligne porte donc deux comportements radiaux
réciproques : le produit des deux modules vaut identiquement `1` à chaque étage,
mais chacun s'éloigne géométriquement de `1`. -/
theorem norm_towerCharacter_pow_mul_reflect
    {P : ℝ} (hP : 0 < P) (ρ : ℂ) (m : ℕ) :
    ‖(towerCharacter P ρ) ^ m‖
        * ‖(towerCharacter P (1 - (starRingEnd ℂ) ρ)) ^ m‖ = 1 := by
  rw [norm_towerCharacter_pow hP, norm_towerCharacter_pow hP, ← Real.rpow_add hP]
  have hre : (1 - (starRingEnd ℂ) ρ).re = 1 - ρ.re := by simp
  rw [hre, show (-((m : ℝ) * (ρ.re - 1 / 2)) + -((m : ℝ) * (1 - ρ.re - 1 / 2))) = 0 by ring,
    Real.rpow_zero]

/-! ### La soudure au canal grammatical déjà compilé -/

/-- **SOUDURE.**  Le poids de Dirichlet premier canonique, déjà utilisé par la
recomposition des quatre secteurs grammaticaux, se factorise exactement en le poids
de von Mangoldt `log p · p^(-1/2)` fois le caractère de tour.  C'est l'identité qui
relie le côté premier (support `p^m`, poids `Λ`) au côté spectral (multiplicateur
`q`), sans aucune hypothèse analytique. -/
theorem primeDirichletWeight_eq_vonMangoldt_mul_towerCharacter (ρ : ℂ) (n : ℕ) :
    primeDirichletWeight ρ n
      = ((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
          * towerCharacter (p n : ℝ) ρ := by
  have hp0 : (0 : ℝ) < (p n : ℝ) := by
    exact_mod_cast (p_prime n).pos
  have hne : ((p n : ℕ) : ℂ) ≠ 0 := by
    simpa using (Complex.ofReal_ne_zero.mpr hp0.ne')
  have hsplit : ((p n : ℕ) : ℂ) ^ (-ρ)
      = ((p n : ℕ) : ℂ) ^ (-(1 / 2) : ℂ) * ((p n : ℕ) : ℂ) ^ (-(ρ - 1 / 2)) := by
    rw [← Complex.cpow_add _ _ hne]
    congr 1
    ring
  have hcast : (((p n : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
      = ((p n : ℕ) : ℂ) ^ (-(1 / 2) : ℂ) := by
    rw [Complex.ofReal_cpow hp0.le]
    push_cast
    norm_num
  unfold primeDirichletWeight towerCharacter
  simp only [Complex.ofReal_natCast, Complex.ofReal_mul]
  rw [hcast, mul_assoc, ← hsplit]

/-- Conséquence directe : chaque secteur grammatical, pour `Re s > 1`, est exactement
une somme pondérée par von Mangoldt des caractères de tour de ses propres premiers.
Les quatre coordonnées grammaticales portent donc littéralement le même multiplicateur
`q`, différant seulement par leur support. -/
theorem grammarSectorPrimeDirichlet_eq_tsum_towerCharacter
    (τ : Transform6) (s : ℂ) :
    grammarSectorPrimeDirichlet τ s
      = ∑' n : ℕ, (grammarTransformIndicator τ n : ℂ)
          * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
              * towerCharacter (p n : ℝ) s) := by
  rw [grammarSectorPrimeDirichlet_eq_tsum_weight]
  exact tsum_congr fun n => by
    rw [primeDirichletWeight_eq_vonMangoldt_mul_towerCharacter]

end RhGap
