/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DSIntrinsicTransportHolonomy
import Mathlib.Data.Matrix.Basic

/-!
# Tour 10DA / Round 26-DT — le collapse scalaire en rang 1, et la cécité verticale

Ce module ne prouve RIEN sur RH. Il CLASSIFIE, par théorèmes, la famille d'hypothèses
`H1–H6, H8–H13` de `docs/RH_Hypotheses.md`.

## Le fait mesuré au Tour 10CZ

Les quatre transitions grammaticales sont, dans la base de Hadamard, des isométries
partielles de RANG 1 :

```text
τ11 = v vᵀ,  τ15 = ±w vᵀ,  τ51 = ±v wᵀ,  τ55 = w wᵀ,   τ τ* τ = τ,  ‖τ‖op = 1.
```

Le côté zéro ne fournit, par bloc, qu'UN SEUL scalaire :

```text
z_MN(ρ) = exp(-i γ log(p_N/p_M)) · (p_N/p_M)^(-d).
```

La réalisation analytique est donc nécessairement de la forme `T = z • τ`.

## §1 — Le collapse

`scalar_partialIsometry_iff` : pour TOUTE matrice `τ` vérifiant `τ τᴴ τ = τ`, dans TOUT
type d'indices, la relation d'isométrie partielle de `z • τ` équivaut à `‖z‖ = 1` (ou
`z = 0`). La matrice `τ` n'intervient que par réécriture ; sa nature de rang 1, sa norme,
ses idempotents et sa loi de composition ne contribuent RIEN. C'est le contenu exact du
collapse : **l'algèbre finie découverte en 10CZ n'ajoute aucune force de fermeture tant
que la réalisation reste scalaire.**

Corollairement, `H2`, `H8`, la forme restreinte de `H4`, `H5` et `H13` se réduisent toutes
à la même condition scalaire `‖z‖ = 1`, qui est `d = 0` par `norm_twistedTower_ratio_eq_one_iff`.

## §2 — La cécité verticale

C'est la CORRECTION du contrôle radial invalide de 10CX (retiré en 10CY-R : `ρ ↦ ρ + δ`
sort de l'ensemble des zéros et ne peut donc réfuter aucune loi réservée aux vrais zéros).

Le contrôle correct est VERTICAL. Une observable radiale de tour a exactement la même
valeur de vérité en `ρ` et en `↑(ρ.re)` :

```text
towerRadialObservable_eq_at_re :  F ρ ↔ F ↑(ρ.re)
```

Sa valeur de vérité est donc déjà décidée par UN RÉEL. Elle ne peut consommer aucune
information distinguant `ρ` d'un autre point de la même verticale — et en particulier
aucune information portée par `ζ(ρ) = 0`. Ce n'est pas une réfutation : c'est le certificat
exact que ces hypothèses sont `TARGET_STRENGTH` **par type**, et non par extension.

## §3 — Deux corrections au document maître

* `H4` sous sa forme naïve `T* H T = H` avec `H` définie positive est **VIDE** en rang 1 :
  le membre de gauche est de rang ≤ 1 et ne peut jamais égaler une forme définie positive.
  Seule la forme restreinte aux sous-espaces initial/final a un sens, et elle se réduit à
  un cobord d'état (`stateCoboundary_loop_forces_unit`).
* `H13` sous la forme « rayon spectral » est **RÉFUTÉE** : `τ15` et `τ51` sont nilpotentes
  (`nilpotent_offDiagonal_transition`), donc leur rayon spectral vaut `0` quel que soit
  `z`. Le rayon spectral ne lit `‖z‖` que sur les transitions diagonales.

## §4 — Ce qui n'est PAS affirmé

Aucune route n'est fermée. Le collapse dit où la force NE PEUT PAS venir (d'un
raffinement algébrique de la réalisation scalaire), pas qu'elle n'existe pas.

## Classification

```text
scalar_partialIsometry_iff                 EXACT_NO_GO   (classe : réalisations scalaires)
scalarBlock_partialIsometry_iff_critical   DETECTOR_EQUIVALENCE
towerRadialObservable_blind_to_height      EXACT_NO_GO   (classe : observables radiales)
towerRadialObservable_eq_at_re             EXACT_NO_GO
stateCoboundary_loop_forces_unit           IDENTITY_LEMMA
nilpotent_offDiagonal_transition           EXACT_COUNTERMODEL  (réfute H13 spectral)
singleBlock_bound_is_vacuous               EXACT_NO_GO   (réfute H12 sur un bloc isolé)
rh_claimed = false
```
-/

open Complex Matrix

noncomputable section

namespace RhGap

/-! ## §1 — Le collapse scalaire : la matrice ne contribue rien -/

section ScalarCollapse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **La réalisation scalaire d'une isométrie partielle.**

Pour toute `τ` et tout scalaire `z`, le défaut d'isométrie partielle de `z • τ` est
exactement `z * conj z * z` fois celui de `τ`. Aucune propriété de `τ` n'est utilisée. -/
theorem smul_mul_conjTranspose_mul (z : ℂ) (τ : Matrix ι ι ℂ) :
    (z • τ) * (z • τ)ᴴ * (z • τ) = (z * (starRingEnd ℂ) z * z) • (τ * τᴴ * τ) := by
  rw [Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp [RCLike.star_def]
  ring

/-- **LE COLLAPSE.**

Si `τ` est une isométrie partielle non nulle, alors `z • τ` en est une **si et seulement
si** `‖z‖ = 1` ou `z = 0`.

L'énoncé vaut pour TOUTE `τ` et tout type d'indices : le rang, la norme d'opérateur, les
idempotents et la loi de composition de l'algèbre finie de 10CZ n'interviennent NULLE PART.
C'est le contenu exact du no-go : dans la classe des réalisations scalaires, la structure
matricielle n'ajoute aucune force de fermeture. -/
theorem scalar_partialIsometry_iff {τ : Matrix ι ι ℂ} (hτ : τ ≠ 0)
    (hpi : τ * τᴴ * τ = τ) (z : ℂ) :
    (z • τ) * (z • τ)ᴴ * (z • τ) = z • τ ↔ ‖z‖ = 1 ∨ z = 0 := by
  rw [smul_mul_conjTranspose_mul, hpi]
  -- le facteur scalaire est exactement `‖z‖² · z`
  have hfac : z * (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) * z := by
    rw [Complex.mul_conj']
    push_cast
    ring
  rw [hfac]
  constructor
  · intro h
    -- la matrice `τ` ne sert QU'ICI, et seulement pour annuler le scalaire
    have hz : ((‖z‖ ^ 2 : ℝ) : ℂ) * z = z := by
      by_contra hne
      refine hτ ?_
      have hsub := sub_eq_zero.mpr h
      rw [← sub_smul] at hsub
      rcases smul_eq_zero.mp hsub with h' | h'
      · exact absurd (sub_eq_zero.mp h') hne
      · exact h'
    rcases eq_or_ne z 0 with h0 | h0
    · exact Or.inr h0
    refine Or.inl ?_
    have hone : ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have : (((‖z‖ ^ 2 : ℝ) : ℂ) - 1) * z = 0 := by rw [sub_mul, one_mul, hz, sub_self]
      rcases mul_eq_zero.mp this with h' | h'
      · exact sub_eq_zero.mp h'
      · exact absurd h' h0
    have hr : ‖z‖ ^ 2 = 1 := by exact_mod_cast hone
    nlinarith [norm_nonneg z, hr]
  · rintro (h | h)
    · rw [h]; norm_num
    · rw [h]; simp

end ScalarCollapse

/-! ## §2 — L'instanciation arithmétique : le collapse est exactement `d = 0` -/

/-- **Le bloc de tour, réalisé scalairement, est une isométrie partielle ssi `d = 0`.**

Composition du collapse avec le détecteur de bloc `norm_twistedTower_ratio_eq_one_iff`.
C'est `H2` du document maître, réduite à sa force logique exacte : elle est équivalente à
la conclusion, donc `TARGET_STRENGTH`. -/
theorem scalarBlock_partialIsometry_iff_critical
    {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : Matrix ι ι ℂ} (hτ : τ ≠ 0)
    (hpi : τ * τᴴ * τ = τ) {M N : ℕ} (hMN : M < N) (ρ : ℂ) :
    ((twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ)
        * ((twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ)ᴴ
        * ((twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ)
      = (twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ ↔ ρ.re = 1 / 2 := by
  rw [scalar_partialIsometry_iff hτ hpi]
  constructor
  · rintro (h | h)
    · exact (norm_twistedTower_ratio_eq_one_iff hMN ρ).mp h
    · exact absurd h (div_ne_zero (twistedTowerCharacter_ne_zero N ρ)
        (twistedTowerCharacter_ne_zero M ρ))
  · intro h
    exact Or.inl ((norm_twistedTower_ratio_eq_one_iff hMN ρ).mpr h)

/-! ## §3 — H4 restreinte / H5 / H13 : le cobord d'état, et sa trivialisation sur une
boucle -/

/-- **Forme hermitienne positive, réduite à un poids d'état.**

En rang 1, `τ = |cible⟩⟨source|`, et la condition d'invariance d'une forme hermitienne
positive restreinte aux sous-espaces initial/final s'écrit exactement
`‖z‖² · h(cible) = h(source)`, où `h(s) = ⟨H e_s, e_s⟩ > 0`. C'est un COBORD : `H4`, `H5`
et `H13` sont le même énoncé. -/
def IsStateCoboundary (h : Bool → ℝ) (z : ℂ) (s t : Bool) : Prop :=
  ‖z‖ ^ 2 * h t = h s

/-- **Sur une boucle, le cobord se trivialise.**

Si la transition revient à son état de départ — ce qui arrive pour `τ11` et `τ55`, et sur
la vraie suite des premiers pour une infinité de blocs — alors le poids d'état s'élimine et
`‖z‖ = 1`. C'est pourquoi `H4`, `H5` et `H13` ne sont pas plus faibles que `H2`. -/
theorem stateCoboundary_loop_forces_unit {h : Bool → ℝ} {s : Bool} (hpos : 0 < h s)
    {z : ℂ} (hcob : IsStateCoboundary h z s s) : ‖z‖ = 1 := by
  have hcob' : ‖z‖ ^ 2 * h s = h s := hcob
  have hsq : ‖z‖ ^ 2 = 1 := by
    have hz : (‖z‖ ^ 2 - 1) * h s = 0 := by rw [sub_mul, one_mul, hcob', sub_self]
    rcases mul_eq_zero.mp hz with h' | h'
    · linarith [sub_eq_zero.mp h']
    · exact absurd h' (ne_of_gt hpos)
  nlinarith [norm_nonneg z, hsq]

/-- Instanciation : un bloc-boucle de la tour dont la forme positive est préservée est
sur la ligne critique. -/
theorem stateCoboundary_loop_forces_critical {h : Bool → ℝ} {s : Bool} (hpos : 0 < h s)
    {M N : ℕ} (hMN : M < N) (ρ : ℂ)
    (hcob : IsStateCoboundary h
      (twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) s s) : ρ.re = 1 / 2 :=
  (norm_twistedTower_ratio_eq_one_iff hMN ρ).mp (stateCoboundary_loop_forces_unit hpos hcob)

/-! ## §4 — Deux réfutations exactes -/

/-- **H13 sous la forme « rayon spectral » est RÉFUTÉE.**

Les transitions hors-diagonale `τ15 = w vᵀ` et `τ51 = v wᵀ` de 10CZ sont NILPOTENTES : le
produit `⟨v, w⟩` de deux vecteurs orthogonaux est nul. Leur rayon spectral vaut donc `0`
pour TOUT `z`, et la condition `spectral_radius ≤ 1` ne lit jamais `‖z‖` sur ces
transitions. Modèle exact du phénomène, en dimension 2. -/
theorem nilpotent_offDiagonal_transition (z : ℂ) :
    (z • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 = 0 := by
  rw [smul_pow]
  have : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, smul_zero]

/-- **H12 sur un bloc isolé est VIDE.**

Une borne `‖T‖ ≤ C` sur un unique bloc, avec `C` libre, est satisfaite par TOUT `ρ` : elle
ne contient donc aucune information. Seule une borne UNIFORME le long de la tour a du
contenu — et c'est exactement `TowerTransportBounded`, déjà traitée par `Round26DS`. -/
theorem singleBlock_bound_is_vacuous {M N : ℕ} (ρ : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ ≤ C := by
  refine ⟨‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ + 1, ?_, by linarith⟩
  have := norm_nonneg (twistedTowerCharacter N ρ / twistedTowerCharacter M ρ)
  linarith

/-! ## §5 — La cécité verticale : le contrôle correct, et le certificat de type -/

/-- **Observable radiale de tour.**

Toute propriété de `ρ` qui se factorise par la famille des rayons du cocycle tordu. C'est
la classe où vivent `H1–H6`, `H8–H13` : le côté zéro n'y entre que par `‖Q_n(ρ)‖`. -/
def TowerRadialObservable (F : ℂ → Prop) : Prop :=
  ∃ Φ : (ℕ → ℝ) → Prop, ∀ ρ : ℂ, F ρ ↔ Φ (fun n => ‖twistedTowerCharacter n ρ‖)

/-- Les rayons du cocycle tordu ne dépendent que de `Re ρ`. -/
theorem twistedTower_radii_eq_of_re {ρ σ : ℂ} (h : ρ.re = σ.re) :
    (fun n => ‖twistedTowerCharacter n ρ‖) = fun n => ‖twistedTowerCharacter n σ‖ := by
  funext n
  rw [norm_twistedTowerCharacter, norm_twistedTowerCharacter, h]

/-- **CÉCITÉ VERTICALE — le contrôle correct.**

Le contrôle radial `ρ ↦ ρ + δ` de 10CX était invalide : il quitte l'ensemble des zéros. Le
contrôle VERTICAL, lui, est licite comme énoncé de classe : une observable radiale de tour
a la même valeur de vérité en tout point d'une même verticale. -/
theorem towerRadialObservable_blind_to_height {F : ℂ → Prop} (hF : TowerRadialObservable F)
    (ρ : ℂ) (t : ℝ) : F (ρ + (t : ℂ) * Complex.I) ↔ F ρ := by
  obtain ⟨Φ, hΦ⟩ := hF
  rw [hΦ, hΦ, twistedTower_radii_eq_of_re
    (ρ := ρ + (t : ℂ) * Complex.I) (σ := ρ) (by simp)]

/-- **LE CERTIFICAT DE TYPE.**

La valeur de vérité d'une observable radiale de tour en `ρ` est DÉJÀ décidée par le seul
réel `Re ρ` : elle est identique en `ρ` et au point réel `↑(Re ρ)`, qui n'est jamais un
zéro non trivial.

Conséquence méthodologique — et c'est tout l'objet de ce module : une telle observable ne
peut consommer AUCUNE information portée par `ζ(ρ) = 0`. Prouver `H` revient donc à prouver
`d = 0` par un autre moyen. `H1–H6, H8–H13` sont `TARGET_STRENGTH` **par type**, non par
extension — la distinction exigée par la doctrine corrigée du Tour 10CY-R. -/
theorem towerRadialObservable_eq_at_re {F : ℂ → Prop} (hF : TowerRadialObservable F)
    (ρ : ℂ) : F ρ ↔ F ((ρ.re : ℝ) : ℂ) := by
  obtain ⟨Φ, hΦ⟩ := hF
  rw [hΦ, hΦ, twistedTower_radii_eq_of_re (ρ := ρ) (σ := ((ρ.re : ℝ) : ℂ)) (by simp)]

/-- Les deux prémisses ouvertes du dépôt appartiennent à la classe aveugle : elles ne sont
donc pas des causes indépendantes, mais des reformulations de `d = 0`. -/
theorem primeChannelEnergyBounded_is_towerRadial :
    TowerRadialObservable PrimeChannelEnergyBounded := by
  refine ⟨fun r => ∃ C : ℝ, ∀ S : Finset ℕ, ∑ n ∈ S, (r n + (r n)⁻¹ - 2) ≤ C, fun ρ => ?_⟩
  unfold PrimeChannelEnergyBounded totalReflectedPairEnergy reflectedPairEnergy
  simp only [norm_twistedTowerCharacter_reflect_eq_inv]

theorem towerTransportBounded_is_towerRadial :
    TowerRadialObservable (fun ρ => TowerTransportBounded
      (fun n => twistedTowerCharacter n ρ)) := by
  refine ⟨fun r => ∃ C : ℝ, 0 < C ∧ ∀ n, r n ≤ C ∧ C⁻¹ ≤ r n, fun ρ => Iff.rfl⟩

end RhGap

end

section Certification

#check @RhGap.scalar_partialIsometry_iff
#check @RhGap.scalarBlock_partialIsometry_iff_critical
#check @RhGap.stateCoboundary_loop_forces_unit
#check @RhGap.stateCoboundary_loop_forces_critical
#check @RhGap.nilpotent_offDiagonal_transition
#check @RhGap.singleBlock_bound_is_vacuous
#check @RhGap.towerRadialObservable_blind_to_height
#check @RhGap.towerRadialObservable_eq_at_re
#check @RhGap.primeChannelEnergyBounded_is_towerRadial
#check @RhGap.towerTransportBounded_is_towerRadial

#print axioms RhGap.scalar_partialIsometry_iff
#print axioms RhGap.scalarBlock_partialIsometry_iff_critical
#print axioms RhGap.stateCoboundary_loop_forces_unit
#print axioms RhGap.nilpotent_offDiagonal_transition
#print axioms RhGap.singleBlock_bound_is_vacuous
#print axioms RhGap.towerRadialObservable_blind_to_height
#print axioms RhGap.towerRadialObservable_eq_at_re
#print axioms RhGap.primeChannelEnergyBounded_is_towerRadial
#print axioms RhGap.towerTransportBounded_is_towerRadial

end Certification
