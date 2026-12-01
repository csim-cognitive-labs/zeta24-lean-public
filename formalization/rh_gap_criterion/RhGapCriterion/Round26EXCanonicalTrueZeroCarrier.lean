/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EPTransformedZeroGrammar
import RhGapCriterion.Round26ELPrimeHeightCrossOperatorFiber
import RhGapCriterion.Round26EDTrueZeroFullRigidityIntegration

/-!
# Tour 10EA / Round 26-EX — le carrier canonique réel du vrai zéro transformé

Ce module remplace la RECHERCHE d'un objet réel par la CONSTRUCTION d'un objet réel.

`CanonicalTrueZeroTransformedGrammarCarrier` est un carrier de DONNÉES pures : aucun champ
propositionnel, donc aucun champ terminal, aucun champ `normal`, `bounded`, `fidelity`,
`critical`, `equal residues`, `common weld`, `Re rho = 1/2`. Il ne peut donc rien « supposer ».
Son unique constructeur canonique `canonicalCarrier` part d'un vrai zéro non trivial
`ρ : {z // IsNontrivialZetaZero z}` : la provenance vrai-zéro est portée par le TYPE, pas par
une hypothèse.

Le point critique de conception, imposé par le constat architectural du Tour 10DZ : la source
vrai-zéro `reflectedRowCoeff ρ` n'est JAMAIS quotientée. C'est exactement ce que
`trueZeroReturnTransport` détruit (`Round26ED` : le coefficient canonique s'annule dans le
quotient de retour), et c'est la raison pour laquelle `TrueZeroReflectedCrossOperator` ne porte
aucune provenance. Ici la source est un champ, conservé à côté du transport.

## Ce que ce module PROUVE

* les huit projections définitionnelles du carrier vers les objets déjà compilés du dépôt
  (grammaire discrète, grammaire transformée `M ⋉ κ`, signature brute, arêtes orientées
  `τ15`/`τ51`, tour harmonique, holonomie du bloc `[2,4)`, canal sectoriel transformé fini) ;
* le télescopage exact de l'holonomie du cocycle transformé sur un bloc premier arbitraire ;
* **la soudure opératorielle** : l'holonomie du carrier sur le bloc certifié `[2,4)` EST
  l'entrée `(0,1)` de `TrueZeroReflectedCrossTransport`, et l'holonomie du carrier RÉFLÉCHI en
  est l'entrée `(1,0)`. Le weld n'est donc plus un prédicat externe : les deux entrées de
  l'opérateur sont deux projections du MÊME carrier, lues aux deux points de base.

Aucun drapeau RH ne bouge dans ce module.
-/

open Real Complex Finset
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ## §1 — le carrier canonique : DONNÉES seules -/

/-- **Le carrier canonique du vrai zéro transformé.**

Huit champs, tous de DONNÉES : aucun champ propositionnel, donc aucune possibilité de glisser
une hypothèse terminale. Les six informations que le Tour 10EA exige de conserver
simultanément sont :

* `source` — l'amplitude de provenance vrai-zéro, JAMAIS quotientée ;
* `state` — l'état grammatical premier canonique ;
* `signedTransition` — la transition SIGNÉE `τ15 − τ51` (pas son carré) ;
* `character` — le caractère de tour à CHAQUE échelle première ;
* `edgeCocycle` — le cocycle d'arête transformé `κ_ρ` ;
* `basePoint` / `reflectedPoint` / `reflectedSource` — la réflexion à la MÊME hauteur, avec sa
  propre source.

La zerohood est portée par le type des deux points de base, donc le carrier n'est habité qu'en
un vrai zéro non trivial. -/
structure CanonicalTrueZeroTransformedGrammarCarrier where
  /-- Le vrai zéro non trivial qui est le point de base. -/
  basePoint : {z : ℂ // IsNontrivialZetaZero z}
  /-- Le réfléchi, vrai zéro non trivial à la même hauteur. -/
  reflectedPoint : {z : ℂ // IsNontrivialZetaZero z}
  /-- L'amplitude de provenance vrai-zéro au point de base. -/
  source : ℂ
  /-- L'amplitude de provenance vrai-zéro au point réfléchi. -/
  reflectedSource : ℂ
  /-- L'état grammatical premier canonique. -/
  state : ℕ → ℝ
  /-- La transition orientée signée. -/
  signedTransition : ℕ → ℝ
  /-- Le caractère de tour à chaque échelle première. -/
  character : ℕ → ℂ
  /-- Le cocycle d'arête transformé. -/
  edgeCocycle : ℕ → ℂ

/-- **Le carrier canonique d'un vrai zéro.** Tout est construit à partir de `ρ` seul : aucun
coefficient libre, aucune fonction libre. -/
noncomputable def canonicalCarrier (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    CanonicalTrueZeroTransformedGrammarCarrier where
  basePoint := ρ
  reflectedPoint := reflectConjZero ρ
  source := reflectedRowCoeff ρ
  reflectedSource := reflectedRowCoeff (reflectConjZero ρ)
  state := grammarPrimeStateChi3
  signedTransition := fun n =>
    grammarTransformIndicator Transform6.tau15 n - grammarTransformIndicator Transform6.tau51 n
  character := fun n => towerCharacter (p n : ℝ) (ρ : ℂ)
  edgeCocycle := fun n => transformedZeroEdgeCocycle (ρ : ℂ) n

@[simp] theorem canonicalCarrier_basePoint (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).basePoint = ρ := rfl

@[simp] theorem canonicalCarrier_reflectedPoint (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).reflectedPoint = reflectConjZero ρ := rfl

@[simp] theorem canonicalCarrier_source (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).source = reflectedRowCoeff ρ := rfl

@[simp] theorem canonicalCarrier_reflectedSource (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).reflectedSource = reflectedRowCoeff (reflectConjZero ρ) := rfl

@[simp] theorem canonicalCarrier_state (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    (canonicalCarrier ρ).state n = grammarPrimeStateChi3 n := rfl

@[simp] theorem canonicalCarrier_signedTransition
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    (canonicalCarrier ρ).signedTransition n
      = grammarTransformIndicator Transform6.tau15 n
        - grammarTransformIndicator Transform6.tau51 n := rfl

@[simp] theorem canonicalCarrier_character (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    (canonicalCarrier ρ).character n = towerCharacter (p n : ℝ) (ρ : ℂ) := rfl

@[simp] theorem canonicalCarrier_edgeCocycle
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    (canonicalCarrier ρ).edgeCocycle n = transformedZeroEdgeCocycle (ρ : ℂ) n := rfl

/-- La source vrai-zéro du carrier canonique n'est jamais nulle : la provenance est réelle,
pas une décoration. -/
theorem canonicalCarrier_source_ne_zero (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).source ≠ 0 :=
  reflectedRowCoeff_ne_zero ρ

/-! ## §2 — les projections définitionnelles

Chaque projection est une DÉFINITION à partir des champs du carrier, et son égalité à l'objet
déjà compilé du dépôt est un théorème `rfl`. C'est ce qui autorise le registre 33/33 à compter
un champ comme dérivé du carrier : la surface porte littéralement une projection du carrier. -/

/-- Projection 1 — la vieille grammaire discrète `M`. -/
def CanonicalTrueZeroTransformedGrammarCarrier.toGrammarState
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (n : ℕ) : ℝ := C.state n

/-- Projection 2 — la grammaire transformée `M ⋉ κ`, sommet par sommet. -/
def CanonicalTrueZeroTransformedGrammarCarrier.toTransformedVertex
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (n : ℕ) :
    TransformedZeroGrammarVertex where
  state := C.state n
  character := C.character n

/-- Projection 3 — la signature brute du vrai zéro : la source, non quotientée. -/
def CanonicalTrueZeroTransformedGrammarCarrier.toRawSignature
    (C : CanonicalTrueZeroTransformedGrammarCarrier) : ℂ := C.source

/-- Projection 4 — le cocycle tordu de la tour, `σ · q`. -/
noncomputable def CanonicalTrueZeroTransformedGrammarCarrier.toTwistedTower
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (n : ℕ) : ℂ :=
  (sigma n : ℂ) * C.character n

/-- Projection 5 — une arête orientée transformée. -/
noncomputable def CanonicalTrueZeroTransformedGrammarCarrier.toOrientedEdge
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (τ : Transform6) (n : ℕ) : ℂ :=
  (grammarTransformIndicator τ n : ℂ) * C.edgeCocycle n

/-- Projection 6 — l'holonomie du cocycle transformé sur un bloc premier. -/
noncomputable def CanonicalTrueZeroTransformedGrammarCarrier.toBlockHolonomy
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (M N : ℕ) : ℂ :=
  ∏ n ∈ Finset.Ico M N, C.edgeCocycle n

/-- Projection 7 — l'opérateur cross réfléchi du point de base du carrier. -/
noncomputable def CanonicalTrueZeroTransformedGrammarCarrier.toCrossOperator
    (C : CanonicalTrueZeroTransformedGrammarCarrier) : Matrix (Fin 2) (Fin 2) ℂ :=
  TrueZeroReflectedCrossOperator (C.basePoint : ℂ)

/-- Projection 8 — le canal sectoriel transformé FINI, toujours défini, portant sur la MÊME
arête la source vrai-zéro, l'indicateur grammatical, le cocycle transformé et le poids de
Dirichlet premier. -/
noncomputable def CanonicalTrueZeroTransformedGrammarCarrier.toSectorPartial
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (τ : Transform6) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico 2 N,
    C.source * (grammarTransformIndicator τ n : ℂ) * C.edgeCocycle n * primeDirichletWeight s n

/-! ### Les projections sont littéralement les objets déjà compilés -/

@[simp] theorem canonicalCarrier_toGrammarState (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    (canonicalCarrier ρ).toGrammarState n = grammarPrimeStateChi3 n := rfl

@[simp] theorem canonicalCarrier_toTransformedVertex
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    (canonicalCarrier ρ).toTransformedVertex n = transformedZeroGrammarVertex (ρ : ℂ) n := rfl

@[simp] theorem canonicalCarrier_toRawSignature (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).toRawSignature = reflectedRowCoeff ρ := rfl

@[simp] theorem canonicalCarrier_toTwistedTower
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    (canonicalCarrier ρ).toTwistedTower n = twistedTowerCharacter n (ρ : ℂ) := rfl

@[simp] theorem canonicalCarrier_toOrientedEdge
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (τ : Transform6) (n : ℕ) :
    (canonicalCarrier ρ).toOrientedEdge τ n = transformedZeroOrientedEdge (ρ : ℂ) τ n := rfl

@[simp] theorem canonicalCarrier_toCrossOperator (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).toCrossOperator = TrueZeroReflectedCrossOperator (ρ : ℂ) := rfl

/-- La projection « tour harmonique » du carrier EST le carrier de vrai zéro de `Round26ED`,
donc réalise le module de la tour harmonique. -/
theorem canonicalCarrier_toTwistedTower_eq_trueZeroCarrier
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (n : ℕ) :
    (canonicalCarrier ρ).toTwistedTower n = trueZeroCarrier ρ n := by
  rw [canonicalCarrier_toTwistedTower, trueZeroCarrier_eq]

/-! ## §3 — télescopage exact de l'holonomie du bloc -/

/-- **L'holonomie du cocycle transformé télescope exactement.** Sur tout bloc `M ≤ N`, le
produit des cocycles d'arête ne dépend que des deux extrémités. Inconditionnel, valable pour
tout point du plan. -/
theorem prod_transformedZeroEdgeCocycle_Ico (rho : ℂ) {M N : ℕ} (h : M ≤ N) :
    (∏ n ∈ Finset.Ico M N, transformedZeroEdgeCocycle rho n)
      = transformedZeroScaleCocycle rho (p M : ℝ) (p N : ℝ) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hMN ih =>
      rw [Finset.prod_Ico_succ_top hMN, ih, transformedZeroEdgeCocycle,
        ← transformedZeroScaleCocycle_comp]

/-- L'holonomie du carrier sur un bloc est le rapport des deux caractères de tour extrêmes. -/
theorem canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) {M N : ℕ} (h : M ≤ N) :
    (canonicalCarrier ρ).toBlockHolonomy M N
      = towerCharacter (p N : ℝ) (ρ : ℂ) / towerCharacter (p M : ℝ) (ρ : ℂ) := by
  rw [CanonicalTrueZeroTransformedGrammarCarrier.toBlockHolonomy]
  simp only [canonicalCarrier_edgeCocycle]
  rw [prod_transformedZeroEdgeCocycle_Ico (ρ : ℂ) h,
    transformedZeroScaleCocycle_eq_towerCharacter_ratio _ (p_pos_real M) (p_pos_real N)]

/-! ## §4 — LA SOUDURE OPÉRATORIELLE

Le weld cesse d'être un prédicat externe. Les deux entrées de `TrueZeroReflectedCrossTransport`
sont l'holonomie du MÊME carrier sur le MÊME bloc certifié `[2,4)`, lue aux deux points de base
du carrier. -/

/-- **L'holonomie du carrier sur `[2,4)` EST l'entrée `(0,1)` du transport cross réfléchi.** -/
theorem canonicalCarrier_toBlockHolonomy_eq_crossTransport_zero_one
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).toBlockHolonomy 2 4
      = TrueZeroReflectedCrossTransport (ρ : ℂ) 0 1 := by
  rw [canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio ρ (by norm_num),
    ← towerCharacter_div (p_pos_real 4) (p_pos_real 2), TrueZeroReflectedCrossTransport]
  simp [crossBlockRatio]

/-- **L'holonomie du carrier RÉFLÉCHI sur `[2,4)` EST l'entrée `(1,0)`.** Les deux entrées de
l'opérateur sont donc deux projections d'un même carrier canonique, aux deux points de base
que ce carrier porte déjà. -/
theorem canonicalCarrier_reflected_toBlockHolonomy_eq_crossTransport_one_zero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier (reflectConjZero ρ)).toBlockHolonomy 2 4
      = TrueZeroReflectedCrossTransport (ρ : ℂ) 1 0 := by
  rw [canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio _ (by norm_num),
    ← towerCharacter_div (p_pos_real 4) (p_pos_real 2), TrueZeroReflectedCrossTransport]
  simp [crossBlockRatio]

/-- Forme groupée : le transport cross réfléchi est ENTIÈREMENT reconstruit depuis les
holonomies du carrier et de son réfléchi. Aucune donnée externe n'intervient. -/
theorem crossTransport_eq_carrier_holonomies
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    TrueZeroReflectedCrossTransport (ρ : ℂ)
      = !![0, (canonicalCarrier ρ).toBlockHolonomy 2 4;
           (canonicalCarrier (reflectConjZero ρ)).toBlockHolonomy 2 4, 0] := by
  rw [canonicalCarrier_toBlockHolonomy_eq_crossTransport_zero_one,
    canonicalCarrier_reflected_toBlockHolonomy_eq_crossTransport_one_zero,
    TrueZeroReflectedCrossTransport]
  norm_num [Matrix.etaExpand_eq]

/-! ## §5 — les deux identités transformées, sur des sommes FINIES toujours définies

Ces deux identités sont l'analogue `Finset` exact des identités d'arête de `Round26EP`, portées
par le canal sectoriel transformé du carrier. Elles sont réutilisées telles quelles : aucune
identité déjà compilée n'est recréée. La source vrai-zéro y est présente en facteur de CHAQUE
terme — c'est précisément ce que le quotient de retour détruisait. -/

/-- **Identité transformée SIGNÉE, sur toute somme partielle.** La différence des deux canaux
sectoriels orientés du carrier est le cobord grammatical signé, multiplié par le cocycle
transformé ET par la source vrai-zéro. -/
theorem canonicalCarrier_toSectorPartial_sub
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (N : ℕ) (s : ℂ) :
    (canonicalCarrier ρ).toSectorPartial Transform6.tau15 N s
        - (canonicalCarrier ρ).toSectorPartial Transform6.tau51 N s
      = ∑ n ∈ Finset.Ico 2 N,
          (canonicalCarrier ρ).source
            * (((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
                - (grammarPotentialV2 (p n % 6) : ℝ) : ℝ) : ℂ)
            * (canonicalCarrier ρ).edgeCocycle n * primeDirichletWeight s n := by
  rw [CanonicalTrueZeroTransformedGrammarCarrier.toSectorPartial,
    CanonicalTrueZeroTransformedGrammarCarrier.toSectorPartial, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
  have hEP := transformedZero_tau15_sub_tau51 (ρ : ℂ) hn2
  simp only [transformedZeroOrientedEdge] at hEP
  simp only [canonicalCarrier_source, canonicalCarrier_edgeCocycle]
  linear_combination (reflectedRowCoeff ρ * primeDirichletWeight s n) * hEP

/-- **Identité transformée NON SIGNÉE, sur toute somme partielle.** La somme des deux canaux
sectoriels orientés est l'ancienne coordonnée cross, multipliée par le même cocycle et la même
source. -/
theorem canonicalCarrier_toSectorPartial_add
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (N : ℕ) (s : ℂ) :
    (canonicalCarrier ρ).toSectorPartial Transform6.tau15 N s
        + (canonicalCarrier ρ).toSectorPartial Transform6.tau51 N s
      = ∑ n ∈ Finset.Ico 2 N,
          (canonicalCarrier ρ).source
            * ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ) : ℂ)
            * (canonicalCarrier ρ).edgeCocycle n * primeDirichletWeight s n := by
  rw [CanonicalTrueZeroTransformedGrammarCarrier.toSectorPartial,
    CanonicalTrueZeroTransformedGrammarCarrier.toSectorPartial, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
  have hEP := transformedZero_tau15_add_tau51 (ρ : ℂ) hn2
  simp only [transformedZeroOrientedEdge] at hEP
  simp only [canonicalCarrier_source, canonicalCarrier_edgeCocycle]
  linear_combination (reflectedRowCoeff ρ * primeDirichletWeight s n) * hEP

/-! ## §6 — la projection ANALYTIQUE du même carrier

On étudie ici directement les sommes partielles TRANSFORMÉES, sans les réduire au vieux canal
non transformé, et sans introduire aucune fonction libre `Corr` : le canal accumulé est
construit depuis les seuls champs du carrier.

Le résultat de cette section est un fait exact de changement de variable, et il est
STRUCTURELLEMENT NÉGATIF pour la route transformée. -/

/-- Le caractère de tour absorbe exactement le poids de Dirichlet premier : il TRANSLATE
l'argument de `ρ − 1/2`. Inconditionnel, valable pour tout point du plan. -/
theorem towerCharacter_mul_primeDirichletWeight (rho s : ℂ) (n : ℕ) :
    towerCharacter (p n : ℝ) rho * primeDirichletWeight s n
      = primeDirichletWeight (s + (rho - 1 / 2)) n := by
  have h0 : (p n : ℂ) ≠ 0 := by
    have h := p_pos_real n
    have h' : (p n : ℝ) ≠ 0 := ne_of_gt h
    exact_mod_cast h'
  unfold towerCharacter primeDirichletWeight
  have hcast : ((p n : ℝ) : ℂ) = (p n : ℂ) := by push_cast; ring
  rw [hcast, show -(s + (rho - 1 / 2)) = -s + -(rho - 1 / 2) by ring,
    Complex.cpow_add _ _ h0]
  ring

/-- Le canal sectoriel transformé ACCUMULÉ : sur chaque arête, la source vrai-zéro,
l'indicateur grammatical, l'holonomie du cocycle transformé depuis la base certifiée `p₂`, et
le poids de Dirichlet premier. C'est la normalisation qui rend les sommes partielles
comparables entre échelles. -/
noncomputable def CanonicalTrueZeroTransformedGrammarCarrier.toAccumulatedSectorPartial
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (τ : Transform6) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ico 2 N,
    C.source * (grammarTransformIndicator τ n : ℂ)
      * (∏ k ∈ Finset.Ico 2 n, C.edgeCocycle k) * primeDirichletWeight s n

/-- **LE CANAL TRANSFORMÉ ACCUMULÉ EST LE VIEUX CANAL TRANSLATÉ.**

Pour tout secteur, tout `N` et tout `s`, la somme partielle sectorielle transformée du carrier
est la somme partielle sectorielle NON transformée évaluée en `s + (ρ − 1/2)`, multipliée par
la seule constante `source / q(p₂, ρ)`.

Portée exacte, à ne pas amplifier : ceci est un CHANGEMENT DE VARIABLE, pas une information
nouvelle. Il en résulte que la transformation `M ⋉ κ_ρ` ne peut pas, à elle seule, rendre le
canal orienté sensible aux zéros : toute propriété analytique du vieux canal se transporte
telle quelle par translation, y compris l'aveuglement aux zéros du canal cobord établi au
Tour 10DX (`Round26EQ`). -/
theorem canonicalCarrier_toAccumulatedSectorPartial_eq_shifted
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (τ : Transform6) (N : ℕ) (s : ℂ) :
    (canonicalCarrier ρ).toAccumulatedSectorPartial τ N s
      = ((canonicalCarrier ρ).source / towerCharacter (p 2 : ℝ) (ρ : ℂ))
        * ∑ n ∈ Finset.Ico 2 N,
            (grammarTransformIndicator τ n : ℂ)
              * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n := by
  rw [CanonicalTrueZeroTransformedGrammarCarrier.toAccumulatedSectorPartial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
  have hprod : (∏ k ∈ Finset.Ico 2 n, (canonicalCarrier ρ).edgeCocycle k)
      = towerCharacter (p n : ℝ) (ρ : ℂ) / towerCharacter (p 2 : ℝ) (ρ : ℂ) := by
    simpa [CanonicalTrueZeroTransformedGrammarCarrier.toBlockHolonomy] using
      canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio ρ hn2
  have hshift := towerCharacter_mul_primeDirichletWeight (ρ : ℂ) s n
  rw [hprod, ← hshift]
  ring

/-- Corollaire de lecture : la source vrai-zéro et la base certifiée `p₂` n'entrent dans le
canal accumulé que par UNE constante multiplicative non nulle, indépendante de `s`, de `N` et
du secteur `τ`. Aucune donnée grammaticale, aucune échelle première et aucune orientation ne
la distingue. -/
theorem canonicalCarrier_accumulated_constant_ne_zero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCarrier ρ).source / towerCharacter (p 2 : ℝ) (ρ : ℂ) ≠ 0 :=
  div_ne_zero (canonicalCarrier_source_ne_zero ρ)
    (towerCharacter_ne_zero (p_pos_real 2) (ρ : ℂ))

/-! ## §7 — l'holonomie du bloc EST un rapport de normalisations de la projection analytique

Cette section relie les deux projections du carrier — l'opératorielle (§4) et l'analytique (§6)
— sans aucune hypothèse. Elle mesure aussi exactement ce que le carrier ne fournit PAS. -/

/-- Le canal accumulé, avec base d'accumulation arbitraire `M`. -/
noncomputable def CanonicalTrueZeroTransformedGrammarCarrier.toAccumulatedSectorPartialFrom
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (M : ℕ) (τ : Transform6) (N : ℕ) (s : ℂ) :
    ℂ :=
  ∑ n ∈ Finset.Ico M N,
    C.source * (grammarTransformIndicator τ n : ℂ)
      * (∏ k ∈ Finset.Ico M n, C.edgeCocycle k) * primeDirichletWeight s n

/-- La constante de normalisation du canal accumulé, à base `M`. -/
noncomputable def CanonicalTrueZeroTransformedGrammarCarrier.accumulationConstant
    (C : CanonicalTrueZeroTransformedGrammarCarrier) (M : ℕ) : ℂ :=
  C.source / towerCharacter (p M : ℝ) (C.basePoint : ℂ)

/-- §6 à base arbitraire : pour toute base `M`, le canal transformé accumulé est le vieux canal
translaté de `ρ − 1/2`, multiplié par la seule constante de normalisation de cette base. -/
theorem canonicalCarrier_toAccumulatedSectorPartialFrom_eq_shifted
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) (τ : Transform6) (N : ℕ) (s : ℂ) :
    (canonicalCarrier ρ).toAccumulatedSectorPartialFrom M τ N s
      = (canonicalCarrier ρ).accumulationConstant M
        * ∑ n ∈ Finset.Ico M N,
            (grammarTransformIndicator τ n : ℂ)
              * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n := by
  rw [CanonicalTrueZeroTransformedGrammarCarrier.toAccumulatedSectorPartialFrom,
    CanonicalTrueZeroTransformedGrammarCarrier.accumulationConstant, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hMn : M ≤ n := (Finset.mem_Ico.mp hn).1
  have hprod : (∏ k ∈ Finset.Ico M n, (canonicalCarrier ρ).edgeCocycle k)
      = towerCharacter (p n : ℝ) (ρ : ℂ) / towerCharacter (p M : ℝ) (ρ : ℂ) := by
    simpa [CanonicalTrueZeroTransformedGrammarCarrier.toBlockHolonomy] using
      canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio ρ hMn
  have hshift := towerCharacter_mul_primeDirichletWeight (ρ : ℂ) s n
  rw [hprod, ← hshift]
  simp only [canonicalCarrier_basePoint]
  ring

/-- **L'HOLONOMIE DU BLOC EST UN RAPPORT DE NORMALISATIONS.**

Le facteur `q(p_M, ρ) / q(p_N, ρ)` qui distingue les deux bases d'accumulation de la MÊME
projection analytique du carrier est exactement l'holonomie du cocycle transformé sur le bloc
`[M, N)`. Avec `M = 2`, `N = 4`, c'est donc l'entrée `(0,1)` de l'opérateur cross réfléchi
(§4) : l'objet opératoriel et l'objet analytique cessent d'être deux objets. -/
theorem canonicalCarrier_toBlockHolonomy_eq_accumulationConstant_ratio
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) {M N : ℕ} (h : M ≤ N) :
    (canonicalCarrier ρ).toBlockHolonomy M N
      = (canonicalCarrier ρ).accumulationConstant M
        / (canonicalCarrier ρ).accumulationConstant N := by
  rw [canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio ρ h,
    CanonicalTrueZeroTransformedGrammarCarrier.accumulationConstant,
    CanonicalTrueZeroTransformedGrammarCarrier.accumulationConstant]
  simp only [canonicalCarrier_basePoint, canonicalCarrier_source]
  have hM := towerCharacter_ne_zero (p_pos_real M) (ρ : ℂ)
  have hN := towerCharacter_ne_zero (p_pos_real N) (ρ : ℂ)
  have hr := reflectedRowCoeff_ne_zero ρ
  field_simp

/-- **CE QUE LE CARRIER NE FOURNIT PAS, énoncé comme théorème et non comme absence.**

La constante de normalisation du canal accumulé ne dépend PAS du secteur : les deux
orientations `τ15` et `τ51` du MÊME point de base reçoivent la MÊME constante et donc, par
`canonicalCarrier_toBlockHolonomy_eq_accumulationConstant_ratio`, la MÊME holonomie.

C'est exactement pourquoi la factorisation cible du Tour 10EA n'est pas atteinte par la seule
projection analytique du carrier : le weld de `Round26EU` exige DEUX projections d'holonomie
DISTINCTES, `T 0 1` et `T 1 0`, alors que le canal accumulé en un point de base donné est
orientation-aveugle sur sa normalisation. La distinction ne peut venir que du SECOND point de
base porté par le carrier (`reflectedPoint`), et aucun théorème du dépôt ne relie le canal
`τ51` en `ρ` au canal `τ15` en `ρ⋆`. -/
theorem canonicalCarrier_accumulationConstant_orientation_blind
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (M : ℕ) (τ τ' : Transform6) (N : ℕ) (s : ℂ) :
    ((canonicalCarrier ρ).toAccumulatedSectorPartialFrom M τ N s
        = (canonicalCarrier ρ).accumulationConstant M
          * ∑ n ∈ Finset.Ico M N,
              (grammarTransformIndicator τ n : ℂ)
                * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n)
      ∧ ((canonicalCarrier ρ).toAccumulatedSectorPartialFrom M τ' N s
        = (canonicalCarrier ρ).accumulationConstant M
          * ∑ n ∈ Finset.Ico M N,
              (grammarTransformIndicator τ' n : ℂ)
                * primeDirichletWeight (s + ((ρ : ℂ) - 1 / 2)) n) :=
  ⟨canonicalCarrier_toAccumulatedSectorPartialFrom_eq_shifted ρ M τ N s,
   canonicalCarrier_toAccumulatedSectorPartialFrom_eq_shifted ρ M τ' N s⟩

end RhGap

#check @RhGap.canonicalCarrier
#check @RhGap.canonicalCarrier_source_ne_zero
#check @RhGap.prod_transformedZeroEdgeCocycle_Ico
#check @RhGap.canonicalCarrier_toBlockHolonomy_eq_crossTransport_zero_one
#check @RhGap.canonicalCarrier_reflected_toBlockHolonomy_eq_crossTransport_one_zero
#check @RhGap.crossTransport_eq_carrier_holonomies
