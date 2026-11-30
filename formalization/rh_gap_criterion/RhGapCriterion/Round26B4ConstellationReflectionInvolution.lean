/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4ConstellationGapPattern
import RhGapCriterion.Round26B4ConstellationRefinementTable
import RhGapCriterion.Round26B4ConstellationCollisionRigidity
import RhGapCriterion.Round26B4OfflineOrbitMechanismAudit
import RhGapCriterion.ZetaZeroHeightTruncation
import RhGapCriterion.ZetaConjugationOrbit

/-!
# L'involution de réflexion-conjugaison sur les zéros non triviaux

Ce module construit, sans aucune hypothèse de bande sur l'argument (elle est déchargée en
interne par `isNontrivialZetaZero_re_mem_Ioo`), l'application canonique

```
reflectConjZero ρ = ⟨1 - conj ρ, _⟩ : {ρ : ℂ // IsNontrivialZetaZero ρ}
```

qui envoie chaque zéro non trivial sur son réfléchi-conjugué, déjà construit ponctuellement
dans `Round26B4ConstellationGapPattern.lean` (`isNontrivialZetaZero_reflectConj`) et
`Round26B4ConstellationCollisionRigidity.lean` (`reflectConj_re`, `reflectConj_im`,
`zetaZeroMultiplicity_reflectConj`). Rien n'est reprouvé ici : ces trois lemmes sont réutilisés
tels quels, seulement transportés au niveau de l'application totale sur le sous-type.

## Ce qui est prouvé

* Partie A : `reflectConjZero` est une involution injective sur les zéros non triviaux, à
  point fixe exactement `Re ρ = 1/2`, conservant la hauteur et la multiplicité.
* Partie B : `reflectConjZero` stabilise chaque constellation de hauteur `heightConstellation T`
  — l'image de la constellation par l'involution est la constellation elle-même — et toute
  somme collective sur la constellation est invariante par précomposition avec l'involution.
* Partie C : **le résultat mathématique central.** Deux constellations finies de zéros non
  triviaux de même cardinal ne peuvent pas produire le même ensemble de hauteurs si l'une est
  entièrement sur la droite critique et que l'autre, stable par réflexion-conjugaison, contient
  un zéro hors de la droite critique. La raison est purement combinatoire : sur la droite
  critique l'application `zeroHeight` est injective (théorème C1), donc l'image a le même
  cardinal que l'ensemble de départ (C2) ; dès qu'un zéro hors droite critique est présent dans
  un ensemble stable par l'involution, son réfléchi distinct partage sa hauteur, donc
  `zeroHeight` n'est PAS injective sur cet ensemble et l'image a un cardinal STRICTEMENT plus
  petit (C3). Un même cardinal d'image pour les deux ensembles est donc impossible (C4, C5).
* Partie D : la même impossibilité, empaquetée comme réfutation d'une obligation stratégique
  nommée `ComparableOffLineConstellationPairExists`.

## Ce qui N'EST PAS prouvé ici

Aucun théorème de ce fichier ne suppose l'hypothèse de Riemann, la sous-exponentialité, B4, la
positivité d'une somme complexe, ou une prémisse de non-compensation quelconque. La partie C
ne prouve PAS qu'aucun zéro hors droite critique n'existe : elle prouve seulement qu'un
ensemble hors droite critique stable par réflexion-conjugaison ne peut jamais présenter le même
motif d'image de hauteurs, à cardinal égal, qu'un ensemble entièrement sur la droite critique.
C'est un théorème de comptage pur sur des ensembles finis arbitraires, pas une clôture de RH.
-/

open Complex Finset ComplexConjugate

noncomputable section

namespace RhGap

/-! ## Partie A — l'involution canonique -/

/-- **L'involution de réflexion-conjugaison**, définie SANS hypothèse : la bande ouverte est
déchargée en interne par `isNontrivialZetaZero_re_mem_Ioo`. Valeur sous-jacente
`1 - conj ρ`. -/
noncomputable def reflectConjZero (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  ⟨1 - (starRingEnd ℂ) (ρ : ℂ),
    isNontrivialZetaZero_reflectConj ρ.property
      (isNontrivialZetaZero_re_mem_Ioo ρ.property).1
      (isNontrivialZetaZero_re_mem_Ioo ρ.property).2⟩

/-- Valeur sous-jacente de l'involution. -/
@[simp] theorem reflectConjZero_coe (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
      = 1 - (starRingEnd ℂ) (ρ : ℂ) := rfl

/-- Partie réelle exactement complémentaire. Transport direct du fait algébrique générique
`reflect_conj_re_eq`. -/
theorem reflectConjZero_re (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ).re = 1 - (ρ : ℂ).re := by
  rw [reflectConjZero_coe]
  exact reflect_conj_re_eq (ρ : ℂ)

/-- Partie imaginaire exactement conservée : même hauteur. Transport direct du fait algébrique
générique `reflect_conj_im_eq`. -/
theorem reflectConjZero_im (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ).im = (ρ : ℂ).im := by
  rw [reflectConjZero_coe]
  exact reflect_conj_im_eq (ρ : ℂ)

/-- **`reflectConjZero` est une involution.** -/
theorem reflectConjZero_involutive : Function.Involutive reflectConjZero := by
  intro ρ
  apply Subtype.ext
  rw [reflectConjZero_coe, reflectConjZero_coe]
  simp [sub_sub_cancel]

/-- Une involution est en particulier injective. -/
theorem reflectConjZero_injective : Function.Injective reflectConjZero :=
  reflectConjZero_involutive.injective

/-- **Point fixe exact de l'involution : la droite critique.** Transport direct de
`reflect_conj_eq_self_iff` via `Subtype.ext_iff`. -/
theorem reflectConjZero_eq_self_iff {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    reflectConjZero ρ = ρ ↔ (ρ : ℂ).re = 1 / 2 := by
  rw [Subtype.ext_iff, reflectConjZero_coe]
  exact reflect_conj_eq_self_iff (ρ : ℂ)

/-- Contraposée exacte du point fixe. -/
theorem reflectConjZero_ne_self_iff {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    reflectConjZero ρ ≠ ρ ↔ (ρ : ℂ).re ≠ 1 / 2 :=
  reflectConjZero_eq_self_iff.not

/-- La hauteur est exactement conservée par l'involution. -/
theorem reflectConjZero_zeroHeight (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    zeroHeight (reflectConjZero ρ) = zeroHeight ρ :=
  reflectConjZero_im ρ

/-- La multiplicité analytique est exactement conservée par l'involution : transport direct de
`zetaZeroMultiplicity_reflectConj`. -/
theorem reflectConjZero_multiplicity (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    zetaZeroMultiplicity ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
      = zetaZeroMultiplicity (ρ : ℂ) := by
  rw [reflectConjZero_coe]
  exact zetaZeroMultiplicity_reflectConj ρ.property
    (isNontrivialZetaZero_re_mem_Ioo ρ.property).1
    (isNontrivialZetaZero_re_mem_Ioo ρ.property).2

/-! ## Partie B — l'involution stabilise chaque constellation de hauteur -/

/-- L'involution préserve exactement l'appartenance à `heightConstellation T`, puisqu'elle
préserve exactement la hauteur. -/
theorem reflectConjZero_mem_heightConstellation {T : ℝ}
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} :
    reflectConjZero ρ ∈ heightConstellation T ↔ ρ ∈ heightConstellation T := by
  rw [mem_heightConstellation, mem_heightConstellation, reflectConjZero_im]

/-- **La constellation de hauteur `T` est stable par l'involution** : son image par
`reflectConjZero` est elle-même. -/
theorem heightConstellation_image_reflectConjZero (T : ℝ) :
    (heightConstellation T).image reflectConjZero = heightConstellation T := by
  ext ρ
  rw [Finset.mem_image]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact reflectConjZero_mem_heightConstellation.mpr hσ
  · intro hρ
    exact ⟨reflectConjZero ρ, reflectConjZero_mem_heightConstellation.mpr hρ,
      reflectConjZero_involutive ρ⟩

/-- **Toute somme collective sur une constellation de hauteur est invariante par
précomposition avec l'involution.** -/
theorem sum_reflectConjZero {M : Type*} [AddCommMonoid M] (T : ℝ)
    (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → M) :
    (∑ ρ ∈ heightConstellation T, f (reflectConjZero ρ))
      = ∑ ρ ∈ heightConstellation T, f ρ := by
  have hinj : Set.InjOn reflectConjZero (heightConstellation T : Set _) :=
    fun x _ y _ hxy => reflectConjZero_injective hxy
  conv_rhs => rw [← heightConstellation_image_reflectConjZero T]
  rw [Finset.sum_image (fun x hx y hy => hinj hx hy)]

/-- La trivialité de l'involution sur toute la constellation équivaut exactement à ce que
toute la constellation soit sur la droite critique. -/
theorem heightConstellation_reflection_trivial_iff_critical_line (T : ℝ) :
    (∀ ρ ∈ heightConstellation T, reflectConjZero ρ = ρ)
      ↔ (∀ ρ ∈ heightConstellation T, (ρ : ℂ).re = 1 / 2) := by
  constructor
  · intro h ρ hρ
    exact reflectConjZero_eq_self_iff.mp (h ρ hρ)
  · intro h ρ hρ
    exact reflectConjZero_eq_self_iff.mpr (h ρ hρ)

/-! ## Partie C — l'impossibilité des « constellations comparables »

Cette partie établit le résultat mathématique central : la comparaison, à cardinal égal et à
ensemble de hauteurs égal, entre un ensemble entièrement sur la droite critique et un ensemble
stable par réflexion-conjugaison contenant un zéro hors droite critique, est impossible. C'est
un fait de comptage pur, valable pour des ensembles finis arbitraires de zéros non triviaux.
-/

/-- **C1.** Sur un ensemble de zéros entièrement situés sur la droite critique, la hauteur est
injective : deux membres égaux en hauteur, tous deux de partie réelle `1/2`, ont même partie
imaginaire ET même partie réelle, donc sont égaux. -/
theorem zeroHeight_injOn_of_critical_line
    (S : Finset {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hline : ∀ ρ ∈ S, (ρ : ℂ).re = 1 / 2) :
    Set.InjOn zeroHeight (S : Set _) := by
  intro ρ hρ σ hσ hheight
  have hρS : ρ ∈ S := hρ
  have hσS : σ ∈ S := hσ
  apply Subtype.ext
  apply Complex.ext
  · rw [hline ρ hρS, hline σ hσS]
  · exact hheight

/-- **C2.** Conséquence directe de C1 : l'image des hauteurs a exactement le cardinal de
l'ensemble de départ lorsque celui-ci est entièrement sur la droite critique. -/
theorem card_image_zeroHeight_eq_of_critical_line
    (S : Finset {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hline : ∀ ρ ∈ S, (ρ : ℂ).re = 1 / 2) :
    (S.image zeroHeight).card = S.card :=
  Finset.card_image_of_injOn (zeroHeight_injOn_of_critical_line S hline)

/-- **C3.** Dès qu'un ensemble stable par l'involution de réflexion-conjugaison contient un zéro
hors droite critique, son réfléchi distinct de même hauteur appartient aussi à l'ensemble : la
hauteur n'y est donc PAS injective, et l'image des hauteurs a un cardinal STRICTEMENT plus petit
que l'ensemble de départ. -/
theorem card_image_zeroHeight_lt_of_offline_member
    (S : Finset {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hclosed : ∀ ρ ∈ S, reflectConjZero ρ ∈ S)
    (hoff : ∃ ρ ∈ S, (ρ : ℂ).re ≠ 1 / 2) :
    (S.image zeroHeight).card < S.card := by
  obtain ⟨ρ, hρS, hoffρ⟩ := hoff
  have hninj : ¬ Set.InjOn zeroHeight (S : Set _) := by
    intro hinj
    have hσS : reflectConjZero ρ ∈ S := hclosed ρ hρS
    have hheight : zeroHeight (reflectConjZero ρ) = zeroHeight ρ := reflectConjZero_zeroHeight ρ
    exact (reflectConjZero_ne_self_iff.mpr hoffρ) (hinj hσS hρS hheight)
  have hne : (S.image zeroHeight).card ≠ S.card :=
    fun h => hninj (Finset.card_image_iff.mp h)
  exact lt_of_le_of_ne Finset.card_image_le hne

/-- **C4 — théorème d'impossibilité principal.** Un ensemble entièrement sur la droite
critique et un ensemble stable par réflexion-conjugaison contenant un zéro hors droite critique
ne peuvent pas avoir même cardinal ET même image des hauteurs. -/
theorem no_comparable_constellations_differing_only_by_off_line_membership
    (S T' : Finset {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hline : ∀ ρ ∈ S, (ρ : ℂ).re = 1 / 2)
    (hclosed : ∀ ρ ∈ T', reflectConjZero ρ ∈ T')
    (hoff : ∃ ρ ∈ T', (ρ : ℂ).re ≠ 1 / 2)
    (hcard : S.card = T'.card)
    (hheights : S.image zeroHeight = T'.image zeroHeight) :
    False := by
  have hS := card_image_zeroHeight_eq_of_critical_line S hline
  have hT := card_image_zeroHeight_lt_of_offline_member T' hclosed hoff
  rw [hheights, hcard] at hS
  omega

/-- **C5.** Instanciation de C4 sur la véritable constellation de hauteur `heightConstellation T`,
qui EST stable par l'involution (Partie B, `reflectConjZero_mem_heightConstellation`). -/
theorem no_on_line_constellation_comparable_to_offline_heightConstellation
    (T : ℝ) (S : Finset {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hline : ∀ ρ ∈ S, (ρ : ℂ).re = 1 / 2)
    (hoff : ∃ ρ ∈ heightConstellation T, (ρ : ℂ).re ≠ 1 / 2)
    (hcard : S.card = (heightConstellation T).card)
    (hheights : S.image zeroHeight = (heightConstellation T).image zeroHeight) :
    False :=
  no_comparable_constellations_differing_only_by_off_line_membership S (heightConstellation T)
    hline (fun _ hρ => reflectConjZero_mem_heightConstellation.mpr hρ) hoff hcard hheights

/-! ## Partie D — empaquetage stratégique -/

/-- L'obligation exigée par le protocole expérimental : l'existence d'un ensemble entièrement
sur la droite critique, de même cardinal et de même image de hauteurs que
`heightConstellation T`. -/
def ComparableOffLineConstellationPairExists (T : ℝ) : Prop :=
  ∃ S : Finset {ρ : ℂ // IsNontrivialZetaZero ρ},
    (∀ ρ ∈ S, (ρ : ℂ).re = 1 / 2) ∧
    S.card = (heightConstellation T).card ∧
    S.image zeroHeight = (heightConstellation T).image zeroHeight

/-- **Réfutation de l'obligation.** Dès que `heightConstellation T` contient un zéro hors droite
critique, aucun ensemble entièrement sur la droite critique ne peut lui être comparable au sens
de `ComparableOffLineConstellationPairExists`. -/
theorem not_comparableOffLineConstellationPairExists
    (T : ℝ) (hoff : ∃ ρ ∈ heightConstellation T, (ρ : ℂ).re ≠ 1 / 2) :
    ¬ ComparableOffLineConstellationPairExists T := by
  rintro ⟨S, hline, hcard, hheights⟩
  exact no_on_line_constellation_comparable_to_offline_heightConstellation T S hline hoff hcard
    hheights

/-! ## Partie E — classification exacte de l'égalité cardinale

Le Tour 10W-R a isolé, comme unique maillon manquant en amont de
`constellation_gaps_pos_iff_critical_line`, l'énoncé d'égalité cardinale

```text
card (image zeroHeight (heightConstellation T)) = card (heightConstellation T).
```

Cette partie ne fait AUCUNE mathématique nouvelle : elle compose C2 et C3 pour
classifier cet énoncé. Le résultat est que l'égalité cardinale est **exactement
équivalente** au placement de la constellation sur la droite critique, localement
puis globalement. Elle est donc un ÉNONCÉ DE SORTIE du programme, et non un
verrou intermédiaire strictement plus faible que la conclusion terminale.
-/

/-- **E1 — classification locale.** L'égalité entre le nombre de hauteurs distinctes et le
nombre de membres de `heightConstellation T` équivaut exactement à ce que toute la
constellation soit sur la droite critique.

Sens `←` : c'est exactement C2 (`card_image_zeroHeight_eq_of_critical_line`).

Sens `→` : par contradiction, un membre hors droite critique déclenche C3
(`card_image_zeroHeight_lt_of_offline_member`), dont la prémisse de stabilité par
réflexion est déjà déchargée inconditionnellement pour la constellation réelle par
`reflectConjZero_mem_heightConstellation`, et qui contredit l'égalité supposée.

Aucune hypothèse supplémentaire n'est utilisée. -/
theorem card_image_zeroHeight_eq_iff_critical_line (T : ℝ) :
    ((heightConstellation T).image zeroHeight).card = (heightConstellation T).card
      ↔ ∀ ρ ∈ heightConstellation T, (ρ : ℂ).re = 1 / 2 := by
  constructor
  · intro heq ρ hρ
    by_contra hoff
    have hlt : ((heightConstellation T).image zeroHeight).card < (heightConstellation T).card :=
      card_image_zeroHeight_lt_of_offline_member (heightConstellation T)
        (fun _ hσ => reflectConjZero_mem_heightConstellation.mpr hσ) ⟨ρ, hρ, hoff⟩
    exact absurd heq (Nat.ne_of_lt hlt)
  · exact card_image_zeroHeight_eq_of_critical_line (heightConstellation T)

/-- **E1'.** Contraposée exacte de E1 : la perte stricte de cardinalité des hauteurs
distinctes équivaut exactement à la présence d'un membre hors droite critique. -/
theorem card_image_zeroHeight_lt_iff_offline_member (T : ℝ) :
    ((heightConstellation T).image zeroHeight).card < (heightConstellation T).card
      ↔ ∃ ρ ∈ heightConstellation T, (ρ : ℂ).re ≠ 1 / 2 := by
  constructor
  · intro hlt
    by_contra hall
    push_neg at hall
    exact absurd ((card_image_zeroHeight_eq_iff_critical_line T).mpr hall) (Nat.ne_of_lt hlt)
  · exact fun hoff =>
      card_image_zeroHeight_lt_of_offline_member (heightConstellation T)
        (fun _ hσ => reflectConjZero_mem_heightConstellation.mpr hσ) hoff

/-- **E2.** Tout zéro non trivial appartient effectivement à une constellation de hauteur :
il suffit de prendre la borne `|ρ.im| + 1`. Ce lemme de recouvrement est ce qui permet de
passer du local au global. -/
theorem exists_mem_heightConstellation (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ρ ∈ heightConstellation (|(ρ : ℂ).im| + 1) :=
  mem_heightConstellation.mpr (lt_add_one _)

/-- **E3 — classification globale.** L'égalité cardinale pour TOUTE borne `T` équivaut
exactement à la droite critique pour TOUS les zéros non triviaux.

Sens `→` : chaque zéro est capturé par une constellation via E2, puis E1 s'applique.

Sens `←` : E1 s'applique borne par borne.

C'est la classification demandée : l'égalité cardinale n'est pas une cible affaiblie, c'est
une reformulation exacte de la conclusion terminale du programme. -/
theorem all_height_card_equal_iff_global_critical_line :
    (∀ T : ℝ, ((heightConstellation T).image zeroHeight).card = (heightConstellation T).card)
      ↔ ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 := by
  constructor
  · intro hcard ρ hρ
    exact (card_image_zeroHeight_eq_iff_critical_line (|ρ.im| + 1)).mp
      (hcard (|ρ.im| + 1)) ⟨ρ, hρ⟩ (exists_mem_heightConstellation ⟨ρ, hρ⟩)
  · intro hline T
    exact (card_image_zeroHeight_eq_iff_critical_line T).mpr fun σ _ => hline (σ : ℂ) σ.property

end RhGap

/-!
## Audit d'axiomes
-/

#print axioms RhGap.reflectConjZero_coe
#print axioms RhGap.reflectConjZero_re
#print axioms RhGap.reflectConjZero_im
#print axioms RhGap.reflectConjZero_involutive
#print axioms RhGap.reflectConjZero_injective
#print axioms RhGap.reflectConjZero_eq_self_iff
#print axioms RhGap.reflectConjZero_ne_self_iff
#print axioms RhGap.reflectConjZero_zeroHeight
#print axioms RhGap.reflectConjZero_multiplicity
#print axioms RhGap.reflectConjZero_mem_heightConstellation
#print axioms RhGap.heightConstellation_image_reflectConjZero
#print axioms RhGap.sum_reflectConjZero
#print axioms RhGap.heightConstellation_reflection_trivial_iff_critical_line
#print axioms RhGap.zeroHeight_injOn_of_critical_line
#print axioms RhGap.card_image_zeroHeight_eq_of_critical_line
#print axioms RhGap.card_image_zeroHeight_lt_of_offline_member
#print axioms RhGap.no_comparable_constellations_differing_only_by_off_line_membership
#print axioms RhGap.no_on_line_constellation_comparable_to_offline_heightConstellation
#print axioms RhGap.not_comparableOffLineConstellationPairExists
#print axioms RhGap.card_image_zeroHeight_eq_iff_critical_line
#print axioms RhGap.card_image_zeroHeight_lt_iff_offline_member
#print axioms RhGap.exists_mem_heightConstellation
#print axioms RhGap.all_height_card_equal_iff_global_critical_line
