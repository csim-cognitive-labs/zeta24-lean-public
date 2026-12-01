/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4ConstellationCollisionRigidity
import RhGapCriterion.Round26B4ReflectionOrbit
import RhGapCriterion.ZetaZeroHeightTruncation

/-!
# Le défaut interne d'une orbite de réflexion à deux membres

Ce module montre qu'une orbite de réflexion-conjugaison à deux membres porte un **défaut
interne** : il existe au moins une transition première sur laquelle les deux membres de
l'orbite ont des contributions différentes. Il en donne aussi la caractérisation exacte :
ce défaut existe si et seulement si le zéro est hors de la droite critique.

## DISTINCTION CRITIQUE — à ne jamais confondre

Il y a deux énoncés différents. Seul le premier est prouvé ici.

```
(1) les deux membres de l'orbite ont des contributions DIFFÉRENTES sur une transition -- PROUVÉ
(2) la SOMME des contributions de l'orbite diffère de quelque chose                   -- NON PROUVÉ
```

**(2) n'est prouvé nulle part dans ce module et ne découle PAS de (1).** L'existence d'une
transition `j` où la contribution de `ρ` diffère de celle de `reflectConjZero ρ`
ne dit rien sur `orbitStepContribution ρ j 0 = zeroPrimeStepContribution ρ j 0
+ zeroPrimeStepContribution (reflectConjZero ρ) j 0` (défini dans
`Round26B4ReflectionOrbit.lean`) : cette somme pourrait très bien coïncider, transition par
transition, avec toute autre quantité de référence — ce module ne calcule, ne compare et ne
borne AUCUNE somme d'orbite. Il réutilise exclusivement le résultat déjà compilé
`reflected_offline_rows_have_contribution_defect` de
`Round26B4ConstellationCollisionRigidity.lean`, dont il décharge les hypothèses de bande
`0 < Re ρ` et `Re ρ < 1` grâce à `isNontrivialZetaZero_re_mem_Ioo`, et l'exprime avec
`reflectConjZero` (`Round26B4ConstellationReflectionInvolution.lean`) plutôt qu'avec le témoin
explicite `1 - conj ρ`.

## Ce qui EST prouvé

* `offline_orbit_internal_defect` : hors de la droite critique, il existe une transition
  première où les deux membres de l'orbite diffèrent.
* `criticalLine_orbit_no_internal_defect` : sur la droite critique, l'orbite est réduite à un
  point (`reflectConjZero ρ = ρ`) et les deux contributions coïncident trivialement, sur
  TOUTE transition.
* `orbit_internal_defect_iff_off_critical_line` : l'équivalence exacte entre les deux faits
  précédents.
* `two_member_orbit_has_internal_defect` : reformulation packagée avec le cardinal `2` de
  `reflectionOrbit`.
* `offline_orbit_internal_defect_symm` : le défaut est une propriété de l'orbite, pas du
  représentant choisi pour l'énoncer.

## Ce qui N'EST PAS prouvé

Aucune borne, aucune énergie, aucune sous-exponentialité, aucune hypothèse de Riemann,
aucune non-compensation, et surtout aucun énoncé sur la somme `orbitStepContribution`.
-/

noncomputable section

namespace RhGap

/-- **Le défaut interne d'une orbite hors de la droite critique.** Si `ρ` est hors de la droite
critique, il existe une transition première exacte `j` où la contribution individuelle de `ρ`
diffère de celle de son réfléchi-conjugué `reflectConjZero ρ`. Conséquence directe de
`reflected_offline_rows_have_contribution_defect`, dont les hypothèses de bande sont ici
déchargées via `isNontrivialZetaZero_re_mem_Ioo` plutôt que portées comme prémisses. -/
theorem offline_orbit_internal_defect
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ j : ℕ, zeroPrimeStepContribution ρ j 0
      ≠ zeroPrimeStepContribution (reflectConjZero ρ) j 0 := by
  obtain ⟨hre0, hre1⟩ := isNontrivialZetaZero_re_mem_Ioo ρ.property
  obtain ⟨j, hj⟩ := reflected_offline_rows_have_contribution_defect hre0 hre1 hoff
  refine ⟨j, ?_⟩
  have hσ : reflectConjZero ρ
      = (⟨1 - starRingEnd ℂ (ρ : ℂ), isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩
          : {ρ : ℂ // IsNontrivialZetaZero ρ}) := Subtype.ext rfl
  rwa [hσ]

/-- **Aucun défaut interne sur une orbite fixée par l'involution.** Sur la droite critique,
`reflectConjZero ρ = ρ` (`reflectConjZero_eq_self_iff`), donc les deux contributions coïncident
trivialement sur TOUTE transition première. -/
theorem criticalLine_orbit_no_internal_defect
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hline : (ρ : ℂ).re = 1 / 2) (j : ℕ) :
    zeroPrimeStepContribution ρ j 0 = zeroPrimeStepContribution (reflectConjZero ρ) j 0 := by
  rw [reflectConjZero_eq_self_iff.mpr hline]

/-- **Caractérisation exacte du défaut interne d'orbite.** Le défaut interne existe sur
l'orbite de `ρ` si et seulement si `ρ` est hors de la droite critique.

AVERTISSEMENT : étant une équivalence, cet énoncé reformule l'objectif au niveau d'une seule
orbite et ne doit JAMAIS servir de prémisse — exactement comme
`constellation_gaps_pos_iff_critical_line`. -/
theorem orbit_internal_defect_iff_off_critical_line
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (∃ j : ℕ, zeroPrimeStepContribution ρ j 0
        ≠ zeroPrimeStepContribution (reflectConjZero ρ) j 0)
      ↔ (ρ : ℂ).re ≠ 1 / 2 := by
  constructor
  · rintro ⟨j, hj⟩ hline
    exact hj (criticalLine_orbit_no_internal_defect hline j)
  · intro hoff
    exact offline_orbit_internal_defect hoff

/-- **Le défaut interne, packagé avec le cardinal de l'orbite.** Si l'orbite de `ρ` a
exactement deux membres, alors il existe deux membres de cette orbite et une transition
première sur laquelle leurs contributions diffèrent. -/
theorem two_member_orbit_has_internal_defect
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hcard : (reflectionOrbit ρ).card = 2) :
    ∃ j : ℕ, ∃ τ ∈ reflectionOrbit ρ, ∃ υ ∈ reflectionOrbit ρ,
      zeroPrimeStepContribution τ j 0 ≠ zeroPrimeStepContribution υ j 0 := by
  have hoff : (ρ : ℂ).re ≠ 1 / 2 := (reflectionOrbit_card_eq_two_iff ρ).mp hcard
  obtain ⟨j, hj⟩ := offline_orbit_internal_defect hoff
  exact ⟨j, ρ, mem_reflectionOrbit_self ρ, reflectConjZero ρ,
    reflectConjZero_mem_reflectionOrbit ρ, hj⟩

/-- **Le défaut interne est une propriété de l'orbite, pas du représentant.** La même
transition défaillante apparaît en partant du réfléchi-conjugué de `ρ`, dans l'ordre inverse. -/
theorem offline_orbit_internal_defect_symm
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ j : ℕ, zeroPrimeStepContribution (reflectConjZero ρ) j 0
      ≠ zeroPrimeStepContribution ρ j 0 := by
  obtain ⟨j, hj⟩ := offline_orbit_internal_defect hoff
  exact ⟨j, fun h => hj h.symm⟩

end RhGap

/-!
## Audit d'axiomes
-/

#print axioms RhGap.offline_orbit_internal_defect
#print axioms RhGap.criticalLine_orbit_no_internal_defect
#print axioms RhGap.orbit_internal_defect_iff_off_critical_line
#print axioms RhGap.two_member_orbit_has_internal_defect
#print axioms RhGap.offline_orbit_internal_defect_symm
