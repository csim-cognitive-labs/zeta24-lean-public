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
import RhGapCriterion.Round26B4ConstellationReflectionInvolution
import RhGapCriterion.ZetaZeroHeightTruncation

/-!
# Contrainte structurelle sur tout placement déterminé par la hauteur

## Contexte

Une expérience minimale (Tour 10M) a constaté que tout candidat de placement des membres
d'une constellation sur des positions premières, lorsqu'il est CALCULÉ à partir de la seule
HAUTEUR (`zeroHeight`) du membre, cesse d'être injectif dès la position `6`. Ce module prouve
la raison structurelle exacte de cette observation, sans aucune hypothèse supplémentaire, et la
transforme en une contrainte que toute construction future de placement doit respecter.

## Contenu mathématique

Un zéro non trivial hors de la droite critique et son réfléchi-conjugué `reflectConjZero ρ`
(déjà construit dans `Round26B4ConstellationReflectionInvolution.lean`) sont deux membres
DISTINCTS de la MÊME constellation de hauteur `heightConstellation T`, partageant la MÊME
hauteur `zeroHeight`. Par conséquent toute application `Φ` déterminée par la seule hauteur
(`HeightDetermined Φ`, c'est-à-dire `zeroHeight ρ = zeroHeight σ → Φ ρ = Φ σ`) envoie ces deux
membres distincts sur la même image, donc ne peut pas être injective sur un ensemble qui
contient un membre hors droite critique. Réciproquement, tout placement effectivement
injectif sur une telle constellation doit séparer un membre hors droite critique de son
réfléchi, donc ne peut pas être déterminé par la seule hauteur.

## Ce qui EST prouvé

* La constante triviale : toute application déterminée par la hauteur est invariante par
  `reflectConjZero` (`reflectConjZero_heightDetermined_eq`).
* Le constat d'impossibilité, sur `positiveRepresentatives T` et sur `heightConstellation T` :
  une application déterminée par la hauteur n'est jamais injective sur un tel ensemble dès
  qu'il contient un membre hors droite critique
  (`not_injOn_of_heightDetermined_of_off_critical_line`,
  `not_injOn_heightConstellation_of_heightDetermined_of_off_critical_line`).
* La forme positive de la même contrainte : ce que tout placement injectif est OBLIGÉ de faire
  face à une paire réfléchie hors droite critique (`injOn_placement_separates_reflected_pair`),
  et la conclusion nommée correspondante : un placement injectif sur une constellation portant
  un membre hors droite critique n'est jamais déterminé par la seule hauteur
  (`not_heightDetermined_of_injOn_of_off_critical_line`).

## Ce qui N'EST PAS prouvé

* Ce module ne construit AUCUN placement des membres de la constellation sur des positions
  premières. Il énonce uniquement une CONDITION NÉCESSAIRE que tout placement futur doit
  satisfaire pour espérer être injectif.
* Ce module ne décide RIEN sur la droite critique : aucune conclusion n'est tirée d'une
  correspondance, d'un placement ou d'une positivité d'écart supposés vers un énoncé sur
  `Re ρ = 1/2`. La direction est strictement inverse : c'est la présence supposée d'un membre
  hors droite critique qui contraint le placement, jamais l'inverse.
* Aucune hypothèse RH, de sous-exponentialité, B4, ou de non-annulation n'est utilisée.
-/

noncomputable section

namespace RhGap

/-- Une application `Φ` sur les zéros non triviaux est déterminée par la hauteur si deux zéros
de même hauteur (`zeroHeight`) ont toujours la même image par `Φ`. -/
def HeightDetermined {α : Type*} (Φ : {ρ : ℂ // IsNontrivialZetaZero ρ} → α) : Prop :=
  ∀ ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}, zeroHeight ρ = zeroHeight σ → Φ ρ = Φ σ

/-- Une application déterminée par la hauteur est invariante par la réflexion-conjugaison,
puisque celle-ci préserve exactement la hauteur (`reflectConjZero_zeroHeight`). -/
theorem reflectConjZero_heightDetermined_eq {α : Type*}
    {Φ : {ρ : ℂ // IsNontrivialZetaZero ρ} → α} (hΦ : HeightDetermined Φ)
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    Φ (reflectConjZero ρ) = Φ ρ :=
  hΦ (reflectConjZero ρ) ρ (reflectConjZero_zeroHeight ρ)

/-- **La contrainte, sur les représentants positifs.** Toute application déterminée par la
hauteur cesse d'être injective sur `positiveRepresentatives T` dès que cet ensemble contient un
membre hors de la droite critique : son réfléchi-conjugué est un second représentant positif,
distinct, de même hauteur, donc de même image par `Φ`. -/
theorem not_injOn_of_heightDetermined_of_off_critical_line
    {α : Type*} (T : ℝ) (Φ : {ρ : ℂ // IsNontrivialZetaZero ρ} → α)
    (hΦ : HeightDetermined Φ)
    (hoff : ∃ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re ≠ 1 / 2) :
    ¬ Set.InjOn Φ (positiveRepresentatives T : Set {ρ : ℂ // IsNontrivialZetaZero ρ}) := by
  obtain ⟨ρ, hmem, hρoff⟩ := hoff
  have hstrip := isNontrivialZetaZero_re_mem_Ioo ρ.property
  obtain ⟨σ, hσmem, hσne, hσheight⟩ :=
    off_critical_line_gives_height_collision T hmem hstrip.1 hstrip.2 hρoff
  intro hinj
  exact hσne (hinj hσmem hmem (hΦ σ ρ hσheight))

/-- **La même contrainte sur la véritable constellation de hauteur** `heightConstellation T`,
obtenue directement à partir de la réflexion-conjugaison : celle-ci stabilise la constellation
et n'y a pas de point fixe hors droite critique. -/
theorem not_injOn_heightConstellation_of_heightDetermined_of_off_critical_line
    {α : Type*} (T : ℝ) (Φ : {ρ : ℂ // IsNontrivialZetaZero ρ} → α)
    (hΦ : HeightDetermined Φ)
    (hoff : ∃ ρ ∈ heightConstellation T, (ρ : ℂ).re ≠ 1 / 2) :
    ¬ Set.InjOn Φ (heightConstellation T : Set {ρ : ℂ // IsNontrivialZetaZero ρ}) := by
  obtain ⟨ρ, hmem, hρoff⟩ := hoff
  have hmem' : reflectConjZero ρ ∈ heightConstellation T :=
    reflectConjZero_mem_heightConstellation.mpr hmem
  have hne : reflectConjZero ρ ≠ ρ := reflectConjZero_ne_self_iff.mpr hρoff
  intro hinj
  exact hne (hinj hmem' hmem (reflectConjZero_heightDetermined_eq hΦ ρ))

/-- **La forme positive de la contrainte.** Tout placement `Φ` effectivement injectif sur
`heightConstellation T` est obligé de séparer un membre hors droite critique de son
réfléchi-conjugué : il ne peut donc pas se contenter de lire la seule hauteur en cette paire. -/
theorem injOn_placement_separates_reflected_pair
    {α : Type*} (T : ℝ) (Φ : {ρ : ℂ // IsNontrivialZetaZero ρ} → α)
    (hinj : Set.InjOn Φ (heightConstellation T : Set {ρ : ℂ // IsNontrivialZetaZero ρ}))
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hmem : ρ ∈ heightConstellation T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    Φ (reflectConjZero ρ) ≠ Φ ρ := by
  have hmem' : reflectConjZero ρ ∈ heightConstellation T :=
    reflectConjZero_mem_heightConstellation.mpr hmem
  have hne : reflectConjZero ρ ≠ ρ := reflectConjZero_ne_self_iff.mpr hoff
  intro heq
  exact hne (hinj hmem' hmem heq)

/-- **Conclusion nommée : impossibilité.** Un placement injectif sur une constellation portant
un membre hors de la droite critique n'est jamais déterminé par la seule hauteur. -/
theorem not_heightDetermined_of_injOn_of_off_critical_line
    {α : Type*} (T : ℝ) (Φ : {ρ : ℂ // IsNontrivialZetaZero ρ} → α)
    (hinj : Set.InjOn Φ (heightConstellation T : Set {ρ : ℂ // IsNontrivialZetaZero ρ}))
    (hoff : ∃ ρ ∈ heightConstellation T, (ρ : ℂ).re ≠ 1 / 2) :
    ¬ HeightDetermined Φ := by
  intro hΦ
  exact not_injOn_heightConstellation_of_heightDetermined_of_off_critical_line T Φ hΦ hoff hinj

#print axioms RhGap.reflectConjZero_heightDetermined_eq
#print axioms RhGap.not_injOn_of_heightDetermined_of_off_critical_line
#print axioms RhGap.not_injOn_heightConstellation_of_heightDetermined_of_off_critical_line
#print axioms RhGap.injOn_placement_separates_reflected_pair
#print axioms RhGap.not_heightDetermined_of_injOn_of_off_critical_line

end RhGap

end
