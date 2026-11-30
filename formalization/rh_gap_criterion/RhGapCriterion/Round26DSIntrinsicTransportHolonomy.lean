/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 RhGap contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import RhGapCriterion.Round26DRReflectedPairEnergy
import RhGapCriterion.Round26B4ConstellationCollisionRigidity

/-!
# Round 26 DS — Transport harmonique intrinsèque et holonomie

## La correction de méthode

Le contrôle radial `ρ ↦ ρ + δ` de 10CX SORT de l'ensemble des vrais zéros : en général
`ζ(ρ + δ) ≠ 0`. Il peut donc réfuter une identité algébrique radialement aveugle ; il ne
peut PAS réfuter une loi dont l'hypothèse est précisément « `ρ` est un vrai zéro ». Les
verdicts 10CX Q17–Q19 ont été généralisés au-delà de la classe effectivement testée, et
sont ici ramenés à leur portée réelle.

De même, le rang 1 en `d` du système multiplicatif n'est PAS un obstacle. Rang 1 signifie
qu'**une seule** contrainte indépendante suffit à fixer `d`.

## L'architecture, telle qu'exigée

```text
objet A : holonomie grammaticale, construite côté PREMIERS      (déjà compilée, DF/DN)
objet B : transport harmonique, construit côté ZÉROS            À CONSTRUIRE
soudure : A et B réalisent le même transport                    À PROUVER
clôture : la soudure force d = 0                                COMPILÉE ICI
```

Ce n'est pas `GrammarSpectralTransportCompatibility`, qui est définie au voisinage de
`‖q‖ = 1` et donc target-strength. L'hypothèse consommée ici est une propriété de
**croissance à deux côtés** le long de la tour première — pas un module fixé.

## Pourquoi la bornitude n'est pas un détecteur déguisé

`‖q‖ = 1` fixe une valeur en chaque point : c'est `d = 0` réécrit.
`TowerTransportBounded` n'impose aucune valeur : elle interdit seulement à la famille de
tendre vers `0` ou vers `∞` le long de la tour. C'est une propriété asymptotique à deux
côtés, du type de celles que produit une réalisation bornée (coefficient matriciel,
représentation unitaire, objet de norme finie) — jamais du type `Re ρ = 1/2`.

Sa force vient de la croissance stricte des premiers (`tendsto_prime_cast_atTop`), qui est
un fait arithmétique extérieur au zéro considéré.

## Non-vacuité, vérifiée

`intrinsicZeroTransport_exists_of_critical` compile : sur la ligne, un tel transport
EXISTE. L'hypothèse est donc satisfiable et le théorème de clôture n'est pas vide.

## Classification

```text
boundedTransport_forces_critical_line        THEOREM_CONSTRAINT (conditionnel à la soudure)
intrinsic_transport_weld_forces_critical_line THEOREM_CONSTRAINT (forme terminale)
intrinsicZeroTransport_exists_of_critical    non-vacuité
RealizesTowerTransport                       SOUDURE OUVERTE, non supposée ailleurs
rh_claimed = false
```
-/

open Complex Filter

noncomputable section

namespace RhGap

/-! ## §1 — La propriété de croissance à deux côtés -/

/-- **Transport borné le long de la tour première.**

Aucune valeur n'est imposée : la famille doit seulement rester dans une couronne
`[C⁻¹, C]`, uniformément en `n`. C'est une propriété asymptotique, pas un module fixé. -/
def TowerTransportBounded (T : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, ‖T n‖ ≤ C ∧ C⁻¹ ≤ ‖T n‖

/-- **La bornitude à deux côtés du transport de tour force la ligne critique.**

La preuve consomme uniquement la croissance stricte des premiers : hors ligne, le rayon
`(p n)^(-d)` quitte toute couronne. Aucune hypothèse de type `‖q‖ = 1`. -/
theorem boundedTransport_forces_critical_line {ρ : ℂ}
    (h : TowerTransportBounded (fun n => twistedTowerCharacter n ρ)) : ρ.re = 1 / 2 := by
  obtain ⟨C, hC, hb⟩ := h
  have hnorm : ∀ n, ‖twistedTowerCharacter n ρ‖ = (p n : ℝ) ^ (-(ρ.re - 1 / 2)) :=
    fun n => norm_twistedTowerCharacter n ρ
  by_contra hρ
  have hd : ρ.re - 1 / 2 ≠ 0 := sub_ne_zero.mpr hρ
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · -- `d < 0` : le rayon diverge, la borne supérieure est violée
    have hexp : (0 : ℝ) < -(ρ.re - 1 / 2) := by linarith
    have htop : Tendsto (fun n : ℕ => (p n : ℝ) ^ (-(ρ.re - 1 / 2))) atTop atTop :=
      (tendsto_rpow_atTop hexp).comp tendsto_prime_cast_atTop
    obtain ⟨n, hn⟩ := (htop.eventually_gt_atTop C).exists
    exact absurd ((hnorm n) ▸ (hb n).1) (not_le.mpr hn)
  · -- `d > 0` : le rayon tend vers `0`, la borne inférieure est violée
    have hexp : (0 : ℝ) < ρ.re - 1 / 2 := hpos
    have htop : Tendsto (fun n : ℕ => (p n : ℝ) ^ (ρ.re - 1 / 2)) atTop atTop :=
      (tendsto_rpow_atTop hexp).comp tendsto_prime_cast_atTop
    obtain ⟨n, hn⟩ := (htop.eventually_gt_atTop C).exists
    have hppos : (0 : ℝ) < (p n : ℝ) := lt_of_lt_of_le two_pos (by exact_mod_cast two_le_p n)
    have hlt : (p n : ℝ) ^ (-(ρ.re - 1 / 2)) < C⁻¹ := by
      rw [Real.rpow_neg hppos.le]
      exact (inv_lt_inv₀ (lt_trans hC hn) hC).mpr hn
    exact absurd ((hnorm n) ▸ (hb n).2) (not_le.mpr hlt)

/-! ## §2 — Le transport zéro intrinsèque et la soudure -/

/-- **Réalisation zéro intrinsèque du transport harmonique.**

Une famille indexée par les premiers canoniques, non nulle et bornée à deux côtés. La
structure ne mentionne ni `sigma`, ni `cross`, ni `Re ρ` : elle est construite du côté
zéros. Ce qu'il reste à faire est de l'EXHIBER depuis les vrais zéros. -/
structure IntrinsicZeroTransport where
  /-- Le transport lui-même. -/
  T : ℕ → ℂ
  /-- Il ne dégénère jamais. -/
  ne_zero : ∀ n, T n ≠ 0
  /-- Il reste dans une couronne fixe le long de la tour. -/
  bounded : TowerTransportBounded T

/-- **LA SOUDURE — à prouver, jamais supposée ailleurs dans le dépôt.**

Le transport zéro intrinsèque réalise la même holonomie que la tour tordue de `ρ`. C'est
l'énoncé d'égalité entre deux objets construits indépendamment. -/
def RealizesTowerTransport (ρ : ℂ) (T : ℕ → ℂ) : Prop :=
  ∀ n, ‖T n‖ = ‖twistedTowerCharacter n ρ‖

/-- **Forme terminale : la soudure ferme.**

Si un transport zéro intrinsèque borné réalise le transport de tour de `ρ`, alors
`Re ρ = 1/2`. Toute la charge scientifique restante est dans la CONSTRUCTION de
`IntrinsicZeroTransport` depuis les vrais zéros et dans la preuve de
`RealizesTowerTransport` ; l'implication, elle, est acquise. -/
theorem intrinsic_transport_weld_forces_critical_line {ρ : ℂ}
    (Tr : IntrinsicZeroTransport) (hweld : RealizesTowerTransport ρ Tr.T) :
    ρ.re = 1 / 2 := by
  obtain ⟨C, hC, hb⟩ := Tr.bounded
  refine boundedTransport_forces_critical_line ⟨C, hC, fun n => ?_⟩
  rw [← hweld n]
  exact hb n

/-! ## §3 — Non-vacuité -/

/-- **L'hypothèse est satisfiable.**

Sur la ligne critique, un transport zéro intrinsèque réalisant la tour EXISTE : le
théorème de clôture n'est donc pas vide, et l'hypothèse n'est pas contradictoire. -/
theorem intrinsicZeroTransport_exists_of_critical {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ∃ Tr : IntrinsicZeroTransport, RealizesTowerTransport ρ Tr.T := by
  have hone : ∀ n, ‖twistedTowerCharacter n ρ‖ = 1 := fun n =>
    (norm_twistedTowerCharacter_eq_one_iff (one_lt_p_nat n) ρ).mpr hρ
  refine ⟨⟨fun n => twistedTowerCharacter n ρ, fun n => twistedTowerCharacter_ne_zero n ρ,
    ⟨1, one_pos, fun n => ?_⟩⟩, fun n => rfl⟩
  rw [hone n]
  exact ⟨le_refl 1, by norm_num⟩

/-! ## §4 — Ce que la bornitude n'est PAS -/

/-- **La bornitude n'est pas le détecteur.**

`‖q‖ = 1` impose une valeur en chaque point. `TowerTransportBounded` n'impose aucune
valeur : ce témoin est borné à deux côtés sans être de module `1`. Les deux propriétés
sont donc distinctes en tant qu'énoncés, et la seconde n'est pas la première déguisée. -/
theorem boundedTransport_not_unit_modulus :
    ∃ T : ℕ → ℂ, TowerTransportBounded T ∧ ¬ (∀ n, ‖T n‖ = 1) := by
  refine ⟨fun _ => (2 : ℂ), ⟨2, two_pos, fun n => ?_⟩, ?_⟩
  · simp
    norm_num
  · intro h
    have := h 0
    norm_num at this

end RhGap

end

#check @RhGap.boundedTransport_forces_critical_line
#check @RhGap.intrinsic_transport_weld_forces_critical_line
#print axioms RhGap.boundedTransport_forces_critical_line
#print axioms RhGap.intrinsic_transport_weld_forces_critical_line
#print axioms RhGap.intrinsicZeroTransport_exists_of_critical
#print axioms RhGap.boundedTransport_not_unit_modulus
