/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26FALocalEdgeChannel
import RhGapCriterion.Round26EUOperatorWeldDichotomy

/-!
# Tour 10EB / Round 26-FB — audit de la SOURCE réfléchie, et test de suffisance du §4

Deux travaux indépendants, tous deux exigés par le cahier des charges du Tour 10EB.

## §A — la source et sa réflexion (cahier des charges §7)

`canonicalCarrier` porte DEUX amplitudes de provenance : `source = reflectedRowCoeff ρ` et
`reflectedSource = reflectedRowCoeff ρ⋆`. Leur relation exacte n'avait jamais été calculée.
On l'établit ici sans rien supposer :

* la multiplicité analytique est invariante par l'involution (`reflectConjZero_multiplicity`,
  déjà au dépôt, INCONDITIONNEL) ;
* donc `source · ρ(ρ+1) = reflectedSource · ρ⋆(ρ⋆+1)`, la multiplicité s'éliminant
  (`source_mul_eq_reflectedSource_mul`) ;
* et surtout : **`source = reflectedSource ↔ Re ρ = 1/2`**
  (`source_eq_reflectedSource_iff_critical`).

Portée exacte, à ne PAS amplifier : ce dernier énoncé est une REFORMULATION EXACTE de RH, de
la même force que `carrier_holonomy_eq_iff_critical` (Tour 10EA). Il ne doit jamais être
supposé. Son apport est structurel et négatif pour une illusion précise : les deux champs
`source` / `reflectedSource` du carrier ne fournissent AUCUNE relation utilisable sans déjà
avoir la conclusion, et la route « comparer les deux sources » est donc close.

## §B — test de suffisance du §4, appliqué au candidat du Tour 10EA

Le Tour 10EA déclarait `FIRST_EXACT_MISSING_THEOREM` la continuation méromorphe des secteurs
INDIVIDUELS, sous la forme

```text
∃ S : Transform6 → ℂ → ℂ,
  (accord avec grammarSectorPrimeDirichlet sur Re s > 1) ∧ (MeromorphicAt (S τ) ρ en tout vrai zéro).
```

Le §4 du Tour 10EB impose de tester la SUFFISANCE de tout énoncé avant de l'appeler verrou.
Le test est fait ici, et il est **négatif de la façon la plus forte possible** : cet énoncé
n'est pas seulement insuffisant, il est **VRAI et VIDE**
(`sectorContinuation_pointwise_is_vacuous`). Un vrai zéro non trivial a `Re ρ < 1` strictement,
donc il possède un voisinage entier contenu dans `{Re s < 1}` ; la fonction qui vaut la série
sur `Re s > 1` et `0` ailleurs y est analytique, donc méromorphe, et satisfait les deux
clauses. `MeromorphicAt` PONCTUEL ne relie rien : c'est la CONNEXITÉ du domaine de
continuation qui porte toute l'information, et elle était absente de l'énoncé.

Conséquence disciplinaire immédiate :
`FIRST_EXACT_MISSING_THEOREM (Tour 10EA) = RETIRÉ / PROUVÉ_VIDE`.

Aucun drapeau RH ne bouge.
-/

open Real Complex Finset Filter
open scoped BigOperators Topology

noncomputable section

namespace RhGap

/-! ## §A — la source réfléchie -/

/-- Le point réfléchi, sous forme complexe explicite. -/
theorem reflectConjZero_val (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
      = 1 - (starRingEnd ℂ) (ρ : ℂ) := rfl

/-- **`REFLECTED_MULTIPLICITY_RELATION`** — rappel machine : la multiplicité analytique est
exactement conservée par l'involution, INCONDITIONNELLEMENT. C'est le seul ingrédient
vrai-zéro de tout ce paragraphe. -/
theorem carrier_reflected_multiplicity (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    zetaZeroMultiplicity (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ)
      = zetaZeroMultiplicity ((ρ : ℂ)) :=
  reflectConjZero_multiplicity ρ

/-- **`REFLECTED_SOURCE_EXACT_RELATION`.** Les deux amplitudes de provenance du carrier sont
liées par une relation SANS multiplicité : la multiplicité s'élimine exactement.

C'est la forme croisée, valable même si l'un des deux dénominateurs devait s'annuler ; les
lemmes `nontrivialZero_ne_zero` / `nontrivialZero_add_one_ne_zero` garantissent d'ailleurs que
ce n'est jamais le cas. -/
theorem source_mul_eq_reflectedSource_mul (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).source * ((ρ : ℂ) * ((ρ : ℂ) + 1))
      = (canonicalCarrier ρ).reflectedSource
        * (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
            * (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) + 1)) := by
  simp only [canonicalCarrier_source, canonicalCarrier_reflectedSource, reflectedRowCoeff]
  rw [carrier_reflected_multiplicity ρ]
  have h1 : (ρ : ℂ) * ((ρ : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (nontrivialZero_ne_zero ρ) (nontrivialZero_add_one_ne_zero ρ)
  have h2 : ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
      * (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (nontrivialZero_ne_zero (reflectConjZero ρ))
      (nontrivialZero_add_one_ne_zero (reflectConjZero ρ))
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h2]

/-- Différence des deux « positions » algébriques : elle est RÉELLE, et vaut exactement le
double du défaut radial. -/
theorem zero_sub_reflected_eq_two_radial_defect
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (ρ : ℂ) - ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
      = ((2 * ((ρ : ℂ).re - 1 / 2) : ℝ) : ℂ) := by
  rw [reflectConjZero_val]
  apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im] <;> ring

/-- La somme des deux positions, décalée de `1`, ne s'annule JAMAIS : sa partie réelle vaut
`2`. C'est le facteur parasite de la factorisation `x² + x − y² − y = (x−y)(x+y+1)`. -/
theorem zero_add_reflected_add_one_ne_zero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (ρ : ℂ) + ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) + 1 ≠ 0 := by
  intro h
  have hre : ((ρ : ℂ) + ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) + 1).re
      = 0 := by rw [h]; simp
  rw [reflectConjZero_val] at hre
  simp [Complex.add_re, Complex.sub_re] at hre

/-- **LA RELATION DÉCISIVE, et son statut exact.**

Les deux amplitudes de provenance du carrier sont ÉGALES si et seulement si le point de base
est sur la droite critique.

`STATUS = EXACT_REFORMULATION_OF_RH`. Ce théorème ne doit jamais être utilisé comme prémisse :
il est de la force de la conclusion. Sa valeur est de fermer par théorème la route « comparer
`source` et `reflectedSource` » : cette comparaison ne peut pas être une étape intermédiaire. -/
theorem source_eq_reflectedSource_iff_critical
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).source = (canonicalCarrier ρ).reflectedSource
      ↔ ((ρ : ℂ)).re = 1 / 2 := by
  have hX : (ρ : ℂ) * ((ρ : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (nontrivialZero_ne_zero ρ) (nontrivialZero_add_one_ne_zero ρ)
  have hb : (canonicalCarrier ρ).reflectedSource ≠ 0 :=
    reflectedRowCoeff_ne_zero (reflectConjZero ρ)
  have hkey := source_mul_eq_reflectedSource_mul ρ
  have hd := zero_sub_reflected_eq_two_radial_defect ρ
  constructor
  · intro heq
    rw [heq] at hkey
    have hXY : (ρ : ℂ) * ((ρ : ℂ) + 1)
        = ((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
          * ((((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ) + 1) :=
      mul_left_cancel₀ hb hkey
    have hfac : ((ρ : ℂ) - (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ))
        * ((ρ : ℂ) + (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ) + 1)
        = 0 := by
      linear_combination hXY
    rcases mul_eq_zero.mp hfac with h | h
    · rw [hd] at h
      have h0 : (2 : ℝ) * (((ρ : ℂ)).re - 1 / 2) = 0 := by exact_mod_cast h
      linarith
    · exact absurd h (zero_add_reflected_add_one_ne_zero ρ)
  · intro hcrit
    have hzz : (ρ : ℂ) = (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ) := by
      have hzero : (ρ : ℂ) - (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ)
          = 0 := by
        rw [hd, hcrit]
        norm_num
      exact sub_eq_zero.mp hzero
    rw [← hzz] at hkey
    exact mul_right_cancel₀ hX hkey

/-- **`REFLECTED_SOURCE_NORM_RELATION`.** Le rapport des modules des deux amplitudes est
exactement le rapport inverse des modules des deux positions algébriques. Aucune multiplicité
n'y figure. -/
theorem reflectedSource_norm_relation (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    ‖(canonicalCarrier ρ).source‖ * ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖
      = ‖(canonicalCarrier ρ).reflectedSource‖
        * ‖((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
            * ((((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ) + 1)‖ := by
  rw [← norm_mul, ← norm_mul, source_mul_eq_reflectedSource_mul ρ]

/-- Produit croisé source × conjuguée de la source réfléchie : il n'introduit aucune
information nouvelle, puisqu'il se calcule entièrement depuis la relation exacte ci-dessus.
Consigné pour clore le point 5 du §7 du cahier des charges. -/
theorem source_mul_conj_reflectedSource (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).source * (starRingEnd ℂ) ((canonicalCarrier ρ).reflectedSource)
      = (canonicalCarrier ρ).source
        * (starRingEnd ℂ)
            (-(zetaZeroMultiplicity ((ρ : ℂ)) : ℂ)
              / (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
                  * ((((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ) + 1))) := by
  congr 2
  simp only [canonicalCarrier_reflectedSource, reflectedRowCoeff]
  rw [carrier_reflected_multiplicity ρ]

/-! ## §B — TEST DE SUFFISANCE : le candidat « continuation sectorielle ponctuelle » est VIDE

Le §4 du cahier des charges interdit d'appeler `FIRST_EXACT_MISSING_THEOREM` un énoncé dont la
suffisance n'est pas compilée. Le test est ici plus tranchant que prévu : l'énoncé du Tour 10EA
est un THÉORÈME, et il est vide. -/

/-- La continuation naïve : la série là où elle converge, `0` ailleurs. Aucune propriété n'est
revendiquée pour cet objet — il sert uniquement de témoin de vacuité. -/
noncomputable def naiveSectorContinuation (τ : Transform6) (s : ℂ) : ℂ :=
  if 1 < s.re then grammarSectorPrimeDirichlet τ s else 0

/-- Tout vrai zéro non trivial possède un voisinage ouvert entièrement contenu dans
`{Re s < 1}` : c'est la seule propriété de zérohood utilisée dans la vacuité. -/
theorem eventually_re_lt_one_of_isNontrivialZetaZero
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ∀ᶠ s : ℂ in 𝓝 ρ, s.re < 1 := by
  have hopen : IsOpen {s : ℂ | s.re < 1} :=
    isOpen_lt Complex.continuous_re continuous_const
  exact hopen.mem_nhds (isNontrivialZetaZero_re_mem_Ioo hρ).2

/-- **LE TEST DE SUFFISANCE, RÉSULTAT NÉGATIF MAXIMAL.**

L'énoncé déclaré `FIRST_EXACT_MISSING_THEOREM` au Tour 10EA — existence d'une continuation
sectorielle accordée à la série sur `Re s > 1` et MÉROMORPHE EN CHAQUE VRAI ZÉRO — est un
théorème inconditionnel du dépôt, et il ne contient aucune information : le témoin naïf le
satisfait, parce que la méromorphie PONCTUELLE en un point à distance strictement positive de
`{Re s > 1}` ne contraint rien.

`FIRST_EXACT_MISSING_THEOREM (Tour 10EA) = RETIRÉ / PROUVÉ_VIDE`. -/
theorem sectorContinuation_pointwise_is_vacuous :
    ∃ S : Transform6 → ℂ → ℂ,
      (∀ (τ : Transform6) (s : ℂ), 1 < s.re → S τ s = grammarSectorPrimeDirichlet τ s)
        ∧ (∀ (τ : Transform6) (ρ : ℂ), IsNontrivialZetaZero ρ → MeromorphicAt (S τ) ρ) := by
  refine ⟨naiveSectorContinuation, fun τ s hs => by simp [naiveSectorContinuation, hs], ?_⟩
  intro τ ρ hρ
  have heq : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 ρ] naiveSectorContinuation τ := by
    filter_upwards [eventually_re_lt_one_of_isNontrivialZetaZero hρ] with s hs
    simp [naiveSectorContinuation, not_lt.mpr hs.le]
  exact ((analyticAt_const (v := (0 : ℂ))).congr heq).meromorphicAt

/-- Corollaire de discipline : le candidat du Tour 10EA ne peut pas être une prémisse utile,
puisque le supposer revient à ne rien supposer. -/
theorem sectorContinuation_pointwise_not_a_lock :
    ((∃ S : Transform6 → ℂ → ℂ,
        (∀ (τ : Transform6) (s : ℂ), 1 < s.re → S τ s = grammarSectorPrimeDirichlet τ s)
          ∧ (∀ (τ : Transform6) (ρ : ℂ), IsNontrivialZetaZero ρ → MeromorphicAt (S τ) ρ))
      → RiemannHypothesis)
      ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact h sectorContinuation_pointwise_is_vacuous
  · intro h _
    exact h

/-! ## §C — ce que le weld terminal exige VRAIMENT, énoncé sans le supposer

`Round26EU` a prouvé que `CommonFactorWeldAt` en tout vrai zéro donne RH en une étape. Le §9
du cahier des charges demande de produire `canonicalCarrier_commonFactorWeldAt` comme THÉORÈME.
Ce module ne le produit pas et n'en approche pas : on consigne ici, par théorème, la raison
exacte pour laquelle une telle production ne peut PAS être un pas intermédiaire. -/

/-- **Le weld à facteur commun est la CONCLUSION, pas un lemme.** Produire
`canonicalCarrier_commonFactorWeldAt` pour une paire orientée à pôle est exactement aussi fort
que prouver RH. Ce théorème est le contrôle négatif qui interdit de présenter le weld comme un
objectif intermédiaire. -/
theorem commonFactorWeld_everywhere_is_rh
    {F15 F51 : ℂ → ℂ} (hpair : IsOrientedContinuationPair F15 F51)
    (hmero : ∀ ρ : ℂ, IsNontrivialZetaZero ρ → MeromorphicAt F51 ρ)
    (hpole : ∀ ρ : ℂ, IsNontrivialZetaZero ρ → meromorphicOrderAt F51 ρ < 0) :
    ((∀ ρ : ℂ, IsNontrivialZetaZero ρ → CommonFactorWeldAt F15 F51 ρ) → RiemannHypothesis) := by
  intro hweld
  exact rh_of_commonFactorWeld_everywhere hpair hmero hpole hweld

end RhGap

#check @RhGap.carrier_reflected_multiplicity
#check @RhGap.source_mul_eq_reflectedSource_mul
#check @RhGap.source_eq_reflectedSource_iff_critical
#check @RhGap.reflectedSource_norm_relation
#check @RhGap.sectorContinuation_pointwise_is_vacuous
#check @RhGap.sectorContinuation_pointwise_not_a_lock
