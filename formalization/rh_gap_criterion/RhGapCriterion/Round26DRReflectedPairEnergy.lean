/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 RhGap contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import RhGapCriterion.Round26DQSymmetricRadialWitness

/-!
# Round 26 DR — Énergie de paire réfléchie sur le cocycle tordu

## Pourquoi ce module existe

Le réaudit du Tour 10CX a établi deux faits qu'il ne faut PAS confondre :

* aucun théorème compilé ne réduit indépendamment `d = Re ρ - 1/2` à `0` ;
* il existe déjà plusieurs soudures EXACTES entre grammaire, premiers, zéros et tour.

La seconde n'est pas annulée par la première. Ce module reprend la soudure la plus
forte — le cocycle tordu `Q n ρ = σ n · q (p n) ρ`, qui porte SIMULTANÉMENT le signe
grammatical `σ n = χ₃ (p n)`, l'ordre des premiers, la phase de hauteur et le défaut
horizontal `d` — et lui adjoint la SECONDE loi qui manquait : une loi de **module**,
de nature quadratique, donc porteuse d'une INÉGALITÉ.

## Les défauts structurels réparés ici

1. **Transport (`congrArg`).** `prime_determined_any_zero_source_object_eq` transporte
   TOUT objet de la forme `G : ZeroSource → α`. `reflectedPairEnergy` n'est pas de
   cette forme : il est indexé par le MEMBRE `ρ` et lit son rayon, pas la source.

2. **Cécité radiale (`RadiallyBlindObservable`, Round26DN).** Le no-go de DN quantifie
   sur toute observable invariante par remise à l'échelle positive.
   `UnitRadiusObservable` est ici certifiée **hors** de cette classe.

3. **Compensation par le REST.** Dans `primeGapMidpointError_eq_left_right_rest`, la
   décomposition est LINÉAIRE dans la ligne des zéros, donc `REST` peut compenser
   `LEFT + RIGHT`. L'énergie de paire est une somme de carrés : chaque terme est `≥ 0`,
   donc **aucun terme ne peut en annuler un autre**
   (`reflectedPairEnergy_le_totalReflectedPairEnergy`). C'est la réparation exacte.

## Ce qui reste ouvert, nommé

`PrimeChannelEnergyBounded ρ` : le canal premier borne uniformément l'énergie totale.
C'est une **INÉGALITÉ** et non une identité — donc précisément le type de flèche que
la fracture d'abscisse du Tour 10CX autorise à traverser. Elle n'est PAS prouvée ici
et n'est supposée nulle part ailleurs dans le dépôt. L'implication
`PrimeChannelEnergyBounded ρ → ρ.re = 1/2` est, elle, compilée et inconditionnelle.

## Classification

```text
reflectedPairEnergy_nonneg / _eq_zero_iff / _pos_of_off_line   IDENTITY_LEMMA
reflectedPairEnergy_le_totalReflectedPairEnergy                THEOREM_CONSTRAINT (non-compensation)
not_radiallyBlindObservable_unitRadius                         EXACT_NO_GO_ESCAPE
totalReflectedPairEnergy_ge_card_nsmul                         THEOREM_CONSTRAINT (divergence linéaire)
primeChannelEnergyBounded_imp_critical                         TARGET_STRENGTH (flèche ouverte)
rh_claimed = false
```
-/

open Complex Finset

noncomputable section

namespace RhGap

/-! ## §1 — L'énergie de la paire réfléchie -/

/-- **Énergie de la paire réfléchie au premier `p n`.**

La paire fonctionnelle `(ρ, ρ⋆ = 1 - conj ρ)` a la MÊME hauteur, le MÊME signe
grammatical `σ n` et le MÊME indice harmonique ; ses deux rayons sont réciproques
(`norm_twistedTowerCharacter_mul_reflect`). L'énergie mesure l'écart AM-GM de cette
paire de rayons réciproques : elle est nulle exactement quand les deux rayons
coïncident, c'est-à-dire sur la ligne critique. -/
def reflectedPairEnergy (n : ℕ) (ρ : ℂ) : ℝ :=
  ‖twistedTowerCharacter n ρ‖ + ‖twistedTowerCharacter n (1 - (starRingEnd ℂ) ρ)‖ - 2

/-- Le rayon du cocycle tordu est strictement positif. -/
theorem norm_twistedTowerCharacter_pos (n : ℕ) (ρ : ℂ) :
    0 < ‖twistedTowerCharacter n ρ‖ :=
  norm_pos_iff.mpr (twistedTowerCharacter_ne_zero n ρ)

/-- Le rayon réfléchi est l'inverse exact du rayon. -/
theorem norm_twistedTowerCharacter_reflect_eq_inv (n : ℕ) (ρ : ℂ) :
    ‖twistedTowerCharacter n (1 - (starRingEnd ℂ) ρ)‖ = ‖twistedTowerCharacter n ρ‖⁻¹ := by
  have hx : ‖twistedTowerCharacter n ρ‖ ≠ 0 := ne_of_gt (norm_twistedTowerCharacter_pos n ρ)
  have h := norm_twistedTowerCharacter_mul_reflect n ρ
  field_simp
  linarith [h]

/-- **Forme exacte : un carré divisé par le rayon.**

`x + x⁻¹ - 2 = (x - 1)² / x`. C'est l'identité AM-GM sous forme exacte : l'énergie est
manifestement un carré, donc sensible au rayon et de signe fixé. -/
theorem reflectedPairEnergy_eq_sq_div (n : ℕ) (ρ : ℂ) :
    reflectedPairEnergy n ρ
      = (‖twistedTowerCharacter n ρ‖ - 1) ^ 2 / ‖twistedTowerCharacter n ρ‖ := by
  have hx : (0 : ℝ) < ‖twistedTowerCharacter n ρ‖ := norm_twistedTowerCharacter_pos n ρ
  rw [reflectedPairEnergy, norm_twistedTowerCharacter_reflect_eq_inv]
  field_simp
  ring

/-- **L'énergie est positive ou nulle, inconditionnellement.** -/
theorem reflectedPairEnergy_nonneg (n : ℕ) (ρ : ℂ) : 0 ≤ reflectedPairEnergy n ρ := by
  rw [reflectedPairEnergy_eq_sq_div]
  exact div_nonneg (sq_nonneg _) (norm_twistedTowerCharacter_pos n ρ).le

theorem one_lt_p_nat (n : ℕ) : 1 < p n := lt_of_lt_of_le one_lt_two (two_le_p n)

/-- **L'énergie s'annule exactement sur la ligne critique.**

Le lieu d'annulation d'une quantité quadratique construite sur le cocycle GRAMMATICAL
tordu est exactement `Re ρ = 1/2`. -/
theorem reflectedPairEnergy_eq_zero_iff (n : ℕ) (ρ : ℂ) :
    reflectedPairEnergy n ρ = 0 ↔ ρ.re = 1 / 2 := by
  have hx : (0 : ℝ) < ‖twistedTowerCharacter n ρ‖ := norm_twistedTowerCharacter_pos n ρ
  have hp : 1 < p n := one_lt_p_nat n
  rw [reflectedPairEnergy_eq_sq_div, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have h1 : ‖twistedTowerCharacter n ρ‖ - 1 = 0 := by
        nlinarith [sq_nonneg (‖twistedTowerCharacter n ρ‖ - 1)]
      exact (norm_twistedTowerCharacter_eq_one_iff hp ρ).mp (by linarith)
    · exact absurd h (ne_of_gt hx)
  · intro h
    left
    rw [(norm_twistedTowerCharacter_eq_one_iff hp ρ).mpr h]
    ring

/-- **Hors ligne, l'énergie est strictement positive, à CHAQUE premier.** -/
theorem reflectedPairEnergy_pos_of_off_line {ρ : ℂ} (hρ : ρ.re ≠ 1 / 2) (n : ℕ) :
    0 < reflectedPairEnergy n ρ :=
  lt_of_le_of_ne (reflectedPairEnergy_nonneg n ρ)
    (fun h => hρ ((reflectedPairEnergy_eq_zero_iff n ρ).mp h.symm))

/-! ## §2 — Non-compensation : la réparation du défaut `REST` -/

/-- **Énergie totale sur un ensemble fini de premiers.** -/
def totalReflectedPairEnergy (S : Finset ℕ) (ρ : ℂ) : ℝ :=
  ∑ n ∈ S, reflectedPairEnergy n ρ

/-- L'énergie totale est positive ou nulle. -/
theorem totalReflectedPairEnergy_nonneg (S : Finset ℕ) (ρ : ℂ) :
    0 ≤ totalReflectedPairEnergy S ρ :=
  Finset.sum_nonneg fun n _ => reflectedPairEnergy_nonneg n ρ

/-- **AUCUNE COMPENSATION.**

C'est le théorème qui répare le défaut de `primeGapMidpointError_eq_left_right_rest` :
là, la décomposition est linéaire dans la ligne des zéros et `REST` peut annuler
`LEFT + RIGHT`. Ici chaque terme est un carré divisé par un réel strictement positif,
donc le reste de la somme ne peut JAMAIS annuler un terme : il ne peut que l'augmenter. -/
theorem reflectedPairEnergy_le_totalReflectedPairEnergy
    {S : Finset ℕ} {m : ℕ} (hm : m ∈ S) (ρ : ℂ) :
    reflectedPairEnergy m ρ ≤ totalReflectedPairEnergy S ρ :=
  Finset.single_le_sum (f := fun n => reflectedPairEnergy n ρ)
    (fun n _ => reflectedPairEnergy_nonneg n ρ) hm

/-- Hors ligne, l'énergie totale sur un ensemble non vide est strictement positive. -/
theorem totalReflectedPairEnergy_pos_of_off_line
    {S : Finset ℕ} (hS : S.Nonempty) {ρ : ℂ} (hρ : ρ.re ≠ 1 / 2) :
    0 < totalReflectedPairEnergy S ρ := by
  obtain ⟨m, hm⟩ := hS
  exact lt_of_lt_of_le (reflectedPairEnergy_pos_of_off_line hρ m)
    (reflectedPairEnergy_le_totalReflectedPairEnergy hm ρ)

/-! ## §3 — Minoration uniforme et divergence linéaire hors ligne -/

/-- Si `0 < x ≤ y ≤ 1`, l'énergie en `x` domine celle en `y`. -/
theorem energy_antitone_of_le_one {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    (y - 1) ^ 2 / y ≤ (x - 1) ^ 2 / x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [div_le_div_iff₀ hy hx]
  have hxy1 : x * y ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hxy1)]

/-- Si `1 ≤ y ≤ x`, l'énergie en `x` domine celle en `y`. -/
theorem energy_monotone_of_one_le {x y : ℝ} (hy1 : 1 ≤ y) (hyx : y ≤ x) :
    (y - 1) ^ 2 / y ≤ (x - 1) ^ 2 / x := by
  have hy : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hx : 0 < x := lt_of_lt_of_le hy hyx
  rw [div_le_div_iff₀ hy hx]
  have hxy1 : 1 ≤ x * y := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hxy1)]

/-- L'énergie de paire à la base `2`, la plus petite base admissible. -/
def energyBaseTwo (ρ : ℂ) : ℝ :=
  ((2 : ℝ) ^ (-(ρ.re - 1 / 2)) - 1) ^ 2 / (2 : ℝ) ^ (-(ρ.re - 1 / 2))

theorem two_rpow_pos (ρ : ℂ) : (0 : ℝ) < (2 : ℝ) ^ (-(ρ.re - 1 / 2)) :=
  Real.rpow_pos_of_pos two_pos _

theorem two_rpow_ne_one_of_off_line {ρ : ℂ} (hρ : ρ.re ≠ 1 / 2) :
    (2 : ℝ) ^ (-(ρ.re - 1 / 2)) ≠ 1 := by
  intro h
  rw [Real.rpow_def_of_pos two_pos, Real.exp_eq_one_iff] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd h' (ne_of_gt (Real.log_pos one_lt_two))
  · exact hρ (by linarith [neg_eq_zero.mp h'])

theorem energyBaseTwo_pos_of_off_line {ρ : ℂ} (hρ : ρ.re ≠ 1 / 2) : 0 < energyBaseTwo ρ := by
  have hb := two_rpow_pos ρ
  have hne : (2 : ℝ) ^ (-(ρ.re - 1 / 2)) - 1 ≠ 0 :=
    sub_ne_zero.mpr (two_rpow_ne_one_of_off_line hρ)
  exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))) hb

/-- **Minoration uniforme en le premier.**

Hors ligne, l'énergie à `p n` est minorée par l'énergie à la base `2`, quel que soit `n` :
le rayon `p n ^ (-d)` s'éloigne de `1` quand la base croît. La constante ne dépend que
de `ρ`. -/
theorem energyBaseTwo_le (ρ : ℂ) (n : ℕ) : energyBaseTwo ρ ≤ reflectedPairEnergy n ρ := by
  have hpn : (2 : ℝ) ≤ (p n : ℝ) := by exact_mod_cast two_le_p n
  have hp0 : (0 : ℝ) < (p n : ℝ) := lt_of_lt_of_le two_pos hpn
  have hnorm : ‖twistedTowerCharacter n ρ‖ = (p n : ℝ) ^ (-(ρ.re - 1 / 2)) :=
    norm_twistedTowerCharacter n ρ
  have hbpos := two_rpow_pos ρ
  have hppos : (0 : ℝ) < (p n : ℝ) ^ (-(ρ.re - 1 / 2)) := Real.rpow_pos_of_pos hp0 _
  rw [reflectedPairEnergy_eq_sq_div, hnorm, energyBaseTwo]
  rcases le_or_gt (ρ.re - 1 / 2) 0 with hdle | hdpos
  · -- exposant `-d ≥ 0` : les deux rayons sont `≥ 1` et le grand premier donne le plus grand
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (-(ρ.re - 1 / 2)) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) one_le_two
        (show (0 : ℝ) ≤ -(ρ.re - 1 / 2) by linarith)
      simpa using this
    have hle : (2 : ℝ) ^ (-(ρ.re - 1 / 2)) ≤ (p n : ℝ) ^ (-(ρ.re - 1 / 2)) :=
      Real.rpow_le_rpow (by norm_num) hpn (by linarith)
    exact energy_monotone_of_one_le hone hle
  · -- exposant `-d < 0` : les deux rayons sont `≤ 1` et le grand premier donne le plus petit
    have hone : (2 : ℝ) ^ (-(ρ.re - 1 / 2)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) one_le_two
        (show -(ρ.re - 1 / 2) ≤ (0 : ℝ) by linarith)
      simpa using this
    have hle : (p n : ℝ) ^ (-(ρ.re - 1 / 2)) ≤ (2 : ℝ) ^ (-(ρ.re - 1 / 2)) := by
      have h1 : (2 : ℝ) ^ (ρ.re - 1 / 2) ≤ (p n : ℝ) ^ (ρ.re - 1 / 2) :=
        Real.rpow_le_rpow (by norm_num) hpn hdpos.le
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (ρ.re - 1 / 2) := Real.rpow_pos_of_pos two_pos _
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg hp0.le]
      exact inv_anti₀ h2 h1
    exact energy_antitone_of_le_one hppos hle hone

/-- **Divergence linéaire hors ligne.**

L'énergie totale sur `S` est au moins `card S` fois une constante strictement positive
qui ne dépend que de `ρ`. Hors ligne, elle est donc NON BORNÉE en `S`. Sur la ligne, elle
est identiquement nulle. -/
theorem totalReflectedPairEnergy_ge_card_nsmul (S : Finset ℕ) (ρ : ℂ) :
    (S.card : ℝ) * energyBaseTwo ρ ≤ totalReflectedPairEnergy S ρ := by
  have := Finset.sum_le_sum (s := S) (f := fun _ : ℕ => energyBaseTwo ρ)
    (g := fun n => reflectedPairEnergy n ρ) (fun n (_ : n ∈ S) => energyBaseTwo_le ρ n)
  simpa [totalReflectedPairEnergy, Finset.sum_const, nsmul_eq_mul, mul_comm] using this

/-! ## §4 — La flèche manquante, nommée, et sa conséquence compilée -/

/-- **Borne uniforme du canal premier.**

Unique arête ouverte de la route : l'énergie totale de paire réfléchie, sommée sur des
ensembles finis arbitraires de premiers, reste bornée par une constante. C'est une
INÉGALITÉ — donc précisément le type de flèche que la fracture d'abscisse autorise à
traverser. Elle n'est prouvée ni ici ni ailleurs dans le dépôt. -/
def PrimeChannelEnergyBounded (ρ : ℂ) : Prop :=
  ∃ C : ℝ, ∀ S : Finset ℕ, totalReflectedPairEnergy S ρ ≤ C

/-- **La conséquence, elle, est compilée et inconditionnelle.**

Si le canal premier borne uniformément l'énergie de paire réfléchie, alors `d = 0`.
La preuve consomme la divergence linéaire : hors ligne, `card S` fois une constante
strictement positive dépasse toute constante. -/
theorem primeChannelEnergyBounded_imp_critical {ρ : ℂ} (h : PrimeChannelEnergyBounded ρ) :
    ρ.re = 1 / 2 := by
  by_contra hρ
  obtain ⟨C, hC⟩ := h
  have hc : 0 < energyBaseTwo ρ := energyBaseTwo_pos_of_off_line hρ
  obtain ⟨N, hN⟩ := exists_nat_gt (C / energyBaseTwo ρ)
  have hcard : ((Finset.range N).card : ℝ) = (N : ℝ) := by simp
  have h1 : (N : ℝ) * energyBaseTwo ρ ≤ C := by
    have := (totalReflectedPairEnergy_ge_card_nsmul (Finset.range N) ρ).trans
      (hC (Finset.range N))
    rwa [hcard] at this
  have h2 : C < (N : ℝ) * energyBaseTwo ρ := by
    rw [div_lt_iff₀ hc] at hN
    linarith
  linarith

/-- **Certificat d'échappement au no-go radial de Round26DN.**

L'observable de rayon unité n'est PAS radialement aveugle : elle distingue une famille
de sa remise à l'échelle positive. Le no-go
`radiallyBlindObservable_cannot_separate_radial` ne s'applique donc pas à elle. -/
def UnitRadiusObservable (v : ℕ → ℂ) : Prop := ∀ n, ‖v n‖ + ‖v n‖⁻¹ ≤ 2

theorem not_radiallyBlindObservable_unitRadius :
    ¬ RadiallyBlindObservable UnitRadiusObservable := by
  intro h
  have hpos : ∀ _ : ℕ, (0 : ℝ) < 2 := fun _ => two_pos
  have hiff := h (fun _ => (1 : ℂ)) (fun _ => (2 : ℝ)) hpos
  have hright : UnitRadiusObservable (fun _ => (1 : ℂ)) := by
    intro n; norm_num
  have hleft := hiff.mpr hright
  have := hleft 0
  norm_num at this

/-- L'observable de rayon unité, évaluée sur le cocycle tordu, est exactement le
détecteur de ligne critique — mais elle est désormais certifiée hors de la classe
aveugle. -/
theorem unitRadiusObservable_twistedTower_iff (ρ : ℂ) :
    UnitRadiusObservable (fun n => twistedTowerCharacter n ρ) ↔ ρ.re = 1 / 2 := by
  constructor
  · intro h
    have h0 := h 0
    have hx : (0 : ℝ) < ‖twistedTowerCharacter 0 ρ‖ := norm_twistedTowerCharacter_pos 0 ρ
    have henergy : reflectedPairEnergy 0 ρ ≤ 0 := by
      rw [reflectedPairEnergy, norm_twistedTowerCharacter_reflect_eq_inv]
      linarith
    exact (reflectedPairEnergy_eq_zero_iff 0 ρ).mp
      (le_antisymm henergy (reflectedPairEnergy_nonneg 0 ρ))
  · intro h n
    rw [(norm_twistedTowerCharacter_eq_one_iff (one_lt_p_nat n) ρ).mpr h]
    norm_num

end RhGap

end

#check @RhGap.reflectedPairEnergy_le_totalReflectedPairEnergy
#check @RhGap.totalReflectedPairEnergy_ge_card_nsmul
#check @RhGap.primeChannelEnergyBounded_imp_critical
#check @RhGap.not_radiallyBlindObservable_unitRadius
#print axioms RhGap.reflectedPairEnergy_le_totalReflectedPairEnergy
#print axioms RhGap.totalReflectedPairEnergy_ge_card_nsmul
#print axioms RhGap.primeChannelEnergyBounded_imp_critical
#print axioms RhGap.not_radiallyBlindObservable_unitRadius
#print axioms RhGap.unitRadiusObservable_twistedTower_iff
