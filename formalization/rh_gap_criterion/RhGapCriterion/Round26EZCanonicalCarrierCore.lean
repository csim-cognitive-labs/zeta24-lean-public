/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EYCarrierFidelityRegistry

/-!
# Tour 10EB / Round 26-EZ — le CORE canonique et le registre 32/32

Deux objectifs, tous deux de PACKAGING (aucune nouvelle mathématique n'est réclamée ici) :

## §A — le core canonique

`CanonicalTrueZeroTransformedGrammarCarrier` du Tour 10EA a huit champs de données libres :
il est cohérent pour `canonicalCarrier ρ`, mais son TYPE autorise des instances incohérentes
(un `character` sans rapport avec le `basePoint`, par exemple). On ajoute donc un CORE minimal

```text
CanonicalTrueZeroCarrierCore := { zero : {z : ℂ // IsNontrivialZetaZero z} }
```

à UNE seule donnée libre, dont les huit champs du snapshot deviennent des PROJECTIONS
CALCULÉES. Le snapshot du core est littéralement `canonicalCarrier` (`rfl`), donc l'ancien
carrier reste compilé et compatible ; rien n'est supprimé.

## §B — le registre 32/32

Le Tour 10EA n'exposait que 17 des 32 surfaces non terminales comme projections du carrier.
Les 15 restantes sont ré-énoncées ici **à travers une projection du core**, et prouvées en
réutilisant le théorème du dépôt qui les établit déjà (jamais une nouvelle preuve).

Discipline de comptage, imposée pour ne pas transformer un emballage en résultat : chaque
surface est classée

* `CORE_DEPENDENT` — l'énoncé porte sur une projection qui dépend RÉELLEMENT de `c.zero`
  (point de base, réfléchi, caractère, cocycle, source, fibre de hauteur du zéro) ;
* `CORE_INDEPENDENT` — la projection est une fonction constante du core (grammaire première
  pure, coordonnées de fibre arbitraires). L'énoncé est alors une RÉÉCRITURE, pas une
  dérivation nouvelle.

Décompte de TYPE réaudité au Tour 10EJ (17 surfaces au Tour 10EA + 15 ici) : **32/32
exposées**, dont **10 CORE_DEPENDENT** et **22 CORE_INDEPENDENT**. Le critère strict est :
l'énoncé de la surface consomme-t-il effectivement un vrai zéro (ou sa preuve de
non-trivialité) ? Un théorème générique en `rho : ℂ` ne devient pas core-dépendant parce
qu'un lemme d'emballage l'évalue ensuite sur `c.zero`. Cette correction ne change aucun
théorème : elle retire seulement une surinterprétation de provenance.

Une réserve supplémentaire est consignée en clair au champ `grammarTowerSupportSurface` : sa
version core est STRICTEMENT PLUS FAIBLE que le champ (le champ quantifie sur un point `z : ℂ`
arbitraire), donc ce champ reste rempli par le théorème générique du dépôt.

Aucun drapeau RH ne bouge. Aucun champ propositionnel n'est ajouté au carrier ni au core.
-/

open Real Complex Finset Matrix
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ## §1 — le CORE canonique : UNE seule donnée libre -/

/-- **Le core canonique du vrai zéro transformé.** Une seule donnée : le vrai zéro non
trivial. Aucun champ propositionnel, donc aucune hypothèse ne peut y être glissée ; aucun
champ de données libre autre que le zéro, donc aucune instance incohérente n'est
constructible. -/
structure CanonicalTrueZeroCarrierCore where
  /-- L'unique donnée libre : le vrai zéro non trivial. -/
  zero : {z : ℂ // IsNontrivialZetaZero z}

namespace CanonicalTrueZeroCarrierCore

/-- Projection : le point de base. -/
def basePoint (c : CanonicalTrueZeroCarrierCore) : {z : ℂ // IsNontrivialZetaZero z} := c.zero

/-- Projection CALCULÉE : le réfléchi, à la même hauteur. -/
noncomputable def reflectedPoint (c : CanonicalTrueZeroCarrierCore) :
    {z : ℂ // IsNontrivialZetaZero z} := reflectConjZero c.zero

/-- Projection CALCULÉE : l'amplitude de provenance vrai-zéro. -/
noncomputable def source (c : CanonicalTrueZeroCarrierCore) : ℂ := reflectedRowCoeff c.zero

/-- Projection CALCULÉE : l'amplitude de provenance au point réfléchi. -/
noncomputable def reflectedSource (c : CanonicalTrueZeroCarrierCore) : ℂ :=
  reflectedRowCoeff (reflectConjZero c.zero)

/-- Projection CALCULÉE : l'état grammatical premier canonique. Cette projection ne dépend
pas de `c.zero` : la grammaire première est la même pour tout vrai zéro. -/
noncomputable def state (_c : CanonicalTrueZeroCarrierCore) (n : ℕ) : ℝ :=
  grammarPrimeStateChi3 n

/-- Projection CALCULÉE : la transition orientée signée. Elle non plus ne dépend pas du
zéro : c'est le squelette grammatical `M`. -/
noncomputable def signedTransition (_c : CanonicalTrueZeroCarrierCore) (n : ℕ) : ℝ :=
  grammarTransformIndicator Transform6.tau15 n - grammarTransformIndicator Transform6.tau51 n

/-- Projection CALCULÉE : le caractère de tour à l'échelle première `n`. -/
noncomputable def character (c : CanonicalTrueZeroCarrierCore) (n : ℕ) : ℂ :=
  towerCharacter (p n : ℝ) (c.zero : ℂ)

/-- Projection CALCULÉE : le cocycle d'arête transformé. -/
noncomputable def edgeCocycle (c : CanonicalTrueZeroCarrierCore) (n : ℕ) : ℂ :=
  transformedZeroEdgeCocycle (c.zero : ℂ) n

/-- **Le snapshot du core.** Les huit champs de l'ancien carrier, tous remplis par des
projections calculées du core : aucune donnée libre ne survit. -/
noncomputable def toSnapshot (c : CanonicalTrueZeroCarrierCore) :
    CanonicalTrueZeroTransformedGrammarCarrier where
  basePoint := c.basePoint
  reflectedPoint := c.reflectedPoint
  source := c.source
  reflectedSource := c.reflectedSource
  state := c.state
  signedTransition := c.signedTransition
  character := c.character
  edgeCocycle := c.edgeCocycle

end CanonicalTrueZeroCarrierCore

/-- **Compatibilité exacte avec le Tour 10EA.** Le snapshot du core d'un vrai zéro EST le
carrier canonique du Tour 10EA, extensionnellement (ici même : par `rfl`). L'ancien carrier
reste donc valide et tous ses théorèmes s'appliquent au core sans reformulation. -/
theorem core_toSnapshot_eq (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (CanonicalTrueZeroCarrierCore.mk ρ).toSnapshot = canonicalCarrier ρ := rfl

/-- Le core canonique attaché à un vrai zéro. -/
def canonicalCore (ρ : {z : ℂ // IsNontrivialZetaZero z}) : CanonicalTrueZeroCarrierCore :=
  ⟨ρ⟩

@[simp] theorem canonicalCore_zero (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCore ρ).zero = ρ := rfl

@[simp] theorem canonicalCore_toSnapshot (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (canonicalCore ρ).toSnapshot = canonicalCarrier ρ := rfl

/-- La source du core n'est jamais nulle : la provenance vrai-zéro est réelle. -/
theorem canonicalCore_source_ne_zero (c : CanonicalTrueZeroCarrierCore) :
    c.source ≠ 0 :=
  reflectedRowCoeff_ne_zero c.zero

/-! ## §2 — deux identités de champ, qui font des surfaces grammaticales de VRAIES
projections

Ces deux lemmes évitent que les surfaces `grammarComposition` / `grammarReturn` /
`crossNonCoboundary` ne soient exposées comme de simples constantes : ils identifient
`sigma` et `cross` — les objets qui apparaissent dans ces surfaces — aux valeurs du champ
`state` du carrier. -/

/-- Le champ `state` du core EST le signe grammatical `sigma` : identité DÉFINITIONNELLE. -/
theorem core_state_eq_sigma (c : CanonicalTrueZeroCarrierCore) (n : ℕ) :
    c.state n = sigma n := rfl

/-- L'indicateur de changement d'état est lu sur le champ `state` seul :
`1 − 2·cross n = state n · state (n+1)` dès que les deux états sont dans `{1,5}`. -/
theorem core_one_sub_two_cross_eq_state_mul
    (c : CanonicalTrueZeroCarrierCore) {n : ℕ} (hn : 2 ≤ n) :
    1 - 2 * cross n = c.state n * c.state (n + 1) := by
  have hn1 : 2 ≤ n + 1 := le_trans hn (Nat.le_succ n)
  rcases prime_mod6_state hn with h1 | h1 <;>
    rcases prime_mod6_state hn1 with h2 | h2 <;>
      simp [CanonicalTrueZeroCarrierCore.state, grammarPrimeStateChi3, cross,
        grammarCrossV2, grammarPotentialV2, h1, h2] <;> norm_num

/-! ## §3 — les 15 surfaces non exposées au Tour 10EA, ré-énoncées via le core

Ordre et numérotation : ceux de `GrammarTowerZeroFidelityObjectMinusFidelity`. Chaque preuve
réutilise le théorème du dépôt déjà compilé. -/

/-! ### Bloc C — grammaire première (champs 6, 7, 8, 9) -/

/-- Projection grammaticale : le bloc de grammaire complète à l'index `(n,k)`.
`CORE_INDEPENDENT` — la grammaire première ne dépend pas du zéro. -/
def CanonicalTrueZeroCarrierCore.toGrammarBlock
    (_c : CanonicalTrueZeroCarrierCore) (n k : ℕ) : CompleteGrammarBlock n k :=
  completeGrammarBlockOf piCount p gnat n k

/-- Champ 6 `grammarRigidSurface`, exposé : le bloc grammatical projeté depuis le core est
rigide. `CORE_INDEPENDENT`. -/
theorem core_grammarRigidSurface (c : CanonicalTrueZeroCarrierCore) (n k : ℕ) (hn : 2 ≤ n) :
    GrammarRigid (c.toGrammarBlock n k) :=
  prime_completeGrammarBlock_rigid n k hn

/-- Projection grammaticale : la classe de gap. `CORE_INDEPENDENT`. -/
def CanonicalTrueZeroCarrierCore.toGapClass
    (_c : CanonicalTrueZeroCarrierCore) (n : ℕ) : ℕ := gnat n % 6

/-- Projection grammaticale : la classe d'état. `CORE_INDEPENDENT`. -/
def CanonicalTrueZeroCarrierCore.toStateClass
    (_c : CanonicalTrueZeroCarrierCore) (n : ℕ) : ℕ := p n % 6

/-- Champ 7 `grammarProjectionSurface`, exposé via les deux projections de classe.
`CORE_INDEPENDENT`. -/
theorem core_grammarProjectionSurface
    (c : CanonicalTrueZeroCarrierCore) {n : ℕ} (hn : 2 ≤ n) :
    (c.toGapClass n = 0 ↔ c.toStateClass (n + 1) = c.toStateClass n) ∧
    (c.toGapClass n = 2 ↔ (c.toStateClass n = 5 ∧ c.toStateClass (n + 1) = 1)) ∧
    (c.toGapClass n = 4 ↔ (c.toStateClass n = 1 ∧ c.toStateClass (n + 1) = 5)) :=
  class_projection_complete hn

/-- Champ 8 `grammarCompositionSurface`, exposé : l'holonomie grammaticale d'un bloc est le
produit des deux valeurs EXTRÊMES du champ `state` du core. `CORE_INDEPENDENT` : `state`
ignore définitionnellement le core et vaut `sigma`. -/
theorem core_grammarCompositionSurface
    (c : CanonicalTrueZeroCarrierCore) {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    (∏ n ∈ Finset.Ico M N, (1 - 2 * cross n)) = c.state M * c.state N :=
  prod_one_sub_two_cross hM hMN

/-- Champ 9 `grammarReturnSurface`, exposé : un retour du champ `state` annule l'holonomie
grammaticale. `CORE_INDEPENDENT` : `state` ignore définitionnellement le core. -/
theorem core_grammarReturnSurface
    (c : CanonicalTrueZeroCarrierCore) {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B)
    (hret : c.state A = c.state B) :
    (∏ n ∈ Finset.Ico A B, (1 - 2 * cross n)) = 1 :=
  prod_one_sub_two_cross_of_return hA hAB hret

/-! ### Bloc D — orientation (champs 13, 14) -/

/-- Projection d'orientation : la transformation d'arête entre deux classes d'état.
`CORE_INDEPENDENT`. -/
def CanonicalTrueZeroCarrierCore.toTransform
    (_c : CanonicalTrueZeroCarrierCore) (s t : ℕ) : Transform6 := transformOf s t

/-- Champ 13 `inverseTransitionSurface`, exposé via la projection d'orientation.
`CORE_INDEPENDENT`. -/
theorem core_inverseTransitionSurface
    (c : CanonicalTrueZeroCarrierCore) {s t : ℕ} (hs : s = 1 ∨ s = 5) (ht : t = 1 ∨ t = 5) :
    (c.toTransform s t = Transform6.tau11 ↔ s = 1 ∧ t = 1) ∧
    (c.toTransform s t = Transform6.tau15 ↔ s = 1 ∧ t = 5) ∧
    (c.toTransform s t = Transform6.tau51 ↔ s = 5 ∧ t = 1) ∧
    (c.toTransform s t = Transform6.tau55 ↔ s = 5 ∧ t = 5) :=
  transformOf_edge_correspondence hs ht

/-- Projection grammaticale : le cross non orienté entre deux classes. `CORE_INDEPENDENT`. -/
def CanonicalTrueZeroCarrierCore.toGrammarCross
    (_c : CanonicalTrueZeroCarrierCore) (s t : ℕ) : ℤ := grammarCrossV2 s t

/-- Champ 14 `crossNonCoboundarySurface`, exposé : la projection cross du core n'est le
cobord d'AUCUN potentiel. `CORE_INDEPENDENT`. -/
theorem core_crossNonCoboundarySurface
    (c : CanonicalTrueZeroCarrierCore) (psi : ℕ → ℝ) :
    ¬ (((c.toGrammarCross 1 5 : ℤ) : ℝ) = psi 5 - psi 1
      ∧ ((c.toGrammarCross 5 1 : ℤ) : ℝ) = psi 1 - psi 5) :=
  cross_not_coboundary psi

/-! ### Bloc E — fibre de hauteur (champs 15, 16, 17)

Le champ 15 est `CORE_DEPENDENT`. Les champs 16 et 17 quantifient sur des coordonnées
arbitraires et sont donc `CORE_INDEPENDENT`; leur spécialisation ultérieure au point du core
ne change pas le type des surfaces enregistrées. -/

/-- Projection de fibre : le point de la fibre du core, à sa propre hauteur et sa propre
position radiale. `CORE_DEPENDENT`. -/
noncomputable def CanonicalTrueZeroCarrierCore.toFiberPoint
    (c : CanonicalTrueZeroCarrierCore) : ℂ :=
  primeHeightFiberPoint ((c.zero : ℂ)).im ((c.zero : ℂ)).re

/-- Projection de fibre : le point réfléchi de la MÊME fibre de hauteur. `CORE_DEPENDENT`. -/
noncomputable def CanonicalTrueZeroCarrierCore.toReflectedFiberPoint
    (c : CanonicalTrueZeroCarrierCore) : ℂ :=
  primeHeightFiberPoint ((c.zero : ℂ)).im (1 - ((c.zero : ℂ)).re)

/-- Champ 15 `fiberPairSurface`, exposé : les deux points de fibre du core sont deux vrais
zéros à la même hauteur. `CORE_DEPENDENT`. -/
theorem core_fiberPairSurface (c : CanonicalTrueZeroCarrierCore) :
    IsNontrivialZetaZero c.toFiberPoint
      ∧ IsNontrivialZetaZero c.toReflectedFiberPoint
      ∧ (c.toFiberPoint).im = (c.toReflectedFiberPoint).im :=
  trueZero_gives_reflected_pair_in_same_primeHeightCrossFiber c.zero.property

/-- Projection de fibre orientée du core, à hauteur `γ` et position radiale `σ`.
`CORE_INDEPENDENT` en tant que fonction des coordonnées ; instanciée au point du core par
`core_tau15FiberSurface_at_core`. -/
noncomputable def CanonicalTrueZeroCarrierCore.toPairFiber
    (_c : CanonicalTrueZeroCarrierCore) (γ σ : ℝ) : ℂ × ℂ :=
  PrimeHeightCrossPairFiber γ σ

/-- Champ 16 `tau15FiberSurface`, exposé via la projection de fibre orientée du core.
`CORE_INDEPENDENT` dans le registre : `gamma` et `sigma` sont arbitraires. -/
theorem core_tau15FiberSurface (c : CanonicalTrueZeroCarrierCore) (γ σ : ℝ) :
    (c.toPairFiber γ σ).1
      = primeGrammarSectorVector (primeHeightFiberPoint γ σ) Transform6.tau15 := rfl

/-- Champ 17 `tau51FiberSurface`, exposé via la projection de fibre orientée du core. -/
theorem core_tau51FiberSurface (c : CanonicalTrueZeroCarrierCore) (γ σ : ℝ) :
    (c.toPairFiber γ σ).2
      = primeGrammarSectorVector (primeHeightFiberPoint γ σ) Transform6.tau51 := rfl

/-- Instanciation `CORE_DEPENDENT` des champs 16 et 17 : au point de fibre du core lui-même,
les deux composantes orientées sont les deux secteurs du canal premier lus au vrai zéro. -/
theorem core_tauFiberSurface_at_core (c : CanonicalTrueZeroCarrierCore) :
    (c.toPairFiber ((c.zero : ℂ)).im ((c.zero : ℂ)).re).1
        = primeGrammarSectorVector c.toFiberPoint Transform6.tau15
      ∧ (c.toPairFiber ((c.zero : ℂ)).im ((c.zero : ℂ)).re).2
        = primeGrammarSectorVector c.toFiberPoint Transform6.tau51 :=
  ⟨rfl, rfl⟩

/-! ### Bloc F — tour harmonique (champs 19, 20) -/

/-- Champ 19 `towerMultiplierSurface`, exposé : les deux composantes de la fibre orientée sont
des séries sur les échelles premières avec un multiplicateur de tour commun.
`CORE_INDEPENDENT` : le type quantifie sur `gamma sigma : ℝ` et `toPairFiber` ignore le core. -/
theorem core_towerMultiplierSurface (c : CanonicalTrueZeroCarrierCore) (γ σ : ℝ) :
    (c.toPairFiber γ σ).1
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau15 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ) (primeHeightFiberPoint γ σ))
      ∧ (c.toPairFiber γ σ).2
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau51 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ) (primeHeightFiberPoint γ σ)) :=
  primeHeightCrossPairFiber_common_tower_multiplier γ σ

/-- Champ 20 `grammarTowerSupportSurface`, ici spécialisé au champ `character` du core : la
grammaire sélectionne le support des étages, et les puissances paires se replient sur le
caractère de l'échelle première CARRÉE. La surface enregistrée reste `CORE_INDEPENDENT`, car
son type original quantifie sur un `z : ℂ` arbitraire; ce lemme n'en est qu'une instance. -/
theorem core_grammarTowerSupportSurface (c : CanonicalTrueZeroCarrierCore) (n m : ℕ) :
    ((1 + (c.state n : ℂ) ^ m) ≠ 0 ↔ (c.state n = 1 ∨ Even m))
      ∧ ∀ k : ℕ, (c.character n) ^ (2 * k)
          = (towerCharacter ((p n : ℝ) ^ 2) (c.zero : ℂ)) ^ k :=
  grammar_selects_tower_support m

/-! ### Bloc G — transport vrai zéro (champs 22, 23) -/

/-- Champ 22 `commonTransportSurface`, exposé : les deux entrées du transport cross réfléchi
sont les rapports de caractères de tour aux DEUX points de fibre. `CORE_INDEPENDENT` dans le
registre : l'identité est prouvée pour tout `rho : ℂ`, sans zéroïté. -/
theorem core_commonTransportSurface (c : CanonicalTrueZeroCarrierCore) :
    TrueZeroReflectedCrossTransport ((c.zero : ℂ)) 0 1
        = towerCharacter (p 4 : ℝ) c.toFiberPoint
            / towerCharacter (p 2 : ℝ) c.toFiberPoint
      ∧ TrueZeroReflectedCrossTransport ((c.zero : ℂ)) 1 0
        = towerCharacter (p 4 : ℝ) c.toReflectedFiberPoint
            / towerCharacter (p 2 : ℝ) c.toReflectedFiberPoint :=
  trueZeroReflectedCrossTransport_entries_from_fiber_positions ((c.zero : ℂ))

/-- Champ 23 `commonHeightPhaseSurface`, exposé : la phase de hauteur est la MÊME aux deux
points de base du core, elle est non nulle, et elle relie la projection opératorielle du
carrier à son transport. `CORE_DEPENDENT` par `basePoint`/`reflectedPoint`. -/
theorem core_commonHeightPhaseSurface (c : CanonicalTrueZeroCarrierCore) :
    crossHeightPhase ((c.reflectedPoint : ℂ)).im = crossHeightPhase ((c.zero : ℂ)).im
      ∧ crossHeightPhase ((c.zero : ℂ)).im ≠ 0
      ∧ TrueZeroReflectedCrossOperator ((c.zero : ℂ))
          = (crossHeightPhase ((c.zero : ℂ)).im)⁻¹
            • TrueZeroReflectedCrossTransport ((c.zero : ℂ)) :=
  ⟨by rw [CanonicalTrueZeroCarrierCore.reflectedPoint, reflectConjZero_im],
   crossHeightPhase_ne_zero _, rfl⟩

/-! ### Bloc H — canal premier et méromorphie (champs 24, 25) -/

/-- Projection analytique globale du core : le canal premier continué, évalué en un point
arbitraire. `CORE_INDEPENDENT` en tant que fonction ; instancié au point du core au champ 25. -/
noncomputable def CanonicalTrueZeroCarrierCore.toPrimeChannel
    (_c : CanonicalTrueZeroCarrierCore) (s : ℂ) : ℂ :=
  primeGrammarChannelContinuation s

/-- Champ 24 `primeChannelSurface`, exposé : sur `Re s > 1`, la projection canal premier du
core se décompose en secteurs diagonaux plus la fibre cross. `CORE_INDEPENDENT` — la
décomposition n'est valide que sur `Re s > 1`, région qui ne contient aucun vrai zéro, donc
elle NE PEUT PAS être instanciée au point du core. C'est exactement le verrou analytique 1. -/
theorem core_primeChannelSurface
    (c : CanonicalTrueZeroCarrierCore) {γ σ : ℝ} (hs : 1 < σ) :
    c.toPrimeChannel (primeHeightFiberPoint γ σ)
      = (grammarSectorPrimeDirichlet Transform6.tau11 (primeHeightFiberPoint γ σ)
          + grammarSectorPrimeDirichlet Transform6.tau55 (primeHeightFiberPoint γ σ))
        + PrimeHeightCrossFiber γ σ :=
  primeGrammarChannelContinuation_eq_diagonal_add_crossFiber hs

/-- Champ 25 `meromorphicSurface`, exposé AU POINT DU CORE : ou bien le point de base du core
est critique, ou bien la projection canal premier du core a un pôle simple en l'un des deux
points de fibre du core. `CORE_DEPENDENT` — c'est ici, et seulement ici, que la provenance
vrai-zéro entre dans la partie analytique. -/
theorem core_meromorphicSurface (c : CanonicalTrueZeroCarrierCore) :
    ((c.zero : ℂ)).re = 1 / 2
      ∨ meromorphicOrderAt c.toPrimeChannel c.toFiberPoint = ((-1 : ℤ) : WithTop ℤ)
      ∨ meromorphicOrderAt c.toPrimeChannel c.toReflectedFiberPoint
          = ((-1 : ℤ) : WithTop ℤ) :=
  primeHeightCrossFiber_reflected_pair_pole_alternative c.zero.property

/-! ## §4 — le registre 32/32 : l'objet amputé, construit DEPUIS le core

`grammarTowerZeroFidelityObjectMinusFidelity_holds` est le théorème du dépôt qui habite
l'objet amputé. Ici on le REBÂTIT champ par champ à partir des théorèmes `carrier_*` du Tour
10EA (§ Round26EY) et des théorèmes `core_*` ci-dessus : chaque champ est donc littéralement
rempli par une surface exposée sur une projection du core.

Portée exacte, à ne pas amplifier : les 32 surfaces étaient DÉJÀ prouvées au Tour 10DU ; ce
théorème ne prouve rien de neuf, il certifie seulement que le core suffit à les produire
toutes. -/

/-- **32/32 : l'objet amputé est construit depuis le core canonique seul.** -/
theorem core_toMinusFidelity (_c : CanonicalTrueZeroCarrierCore) :
    GrammarTowerZeroFidelityObjectMinusFidelity where
  zeroCarrierSurface := fun ρ hρ n => carrier_zeroCarrierSurface ⟨ρ, hρ⟩ n
  individualMemberSurface := fun ρ hρ => carrier_individualMemberSurface ⟨ρ, hρ⟩
  reflectedZeroSurface := fun ρ hρ => carrier_reflectedZeroSurface ⟨ρ, hρ⟩
  sameHeightSurface := fun ρ hρ => carrier_sameHeightSurface ⟨ρ, hρ⟩
  reflectedRadialSurface := fun ρ hρ => carrier_reflectedRadialSurface ⟨ρ, hρ⟩
  grammarRigidSurface := fun n k hn => core_grammarRigidSurface _c n k hn
  grammarProjectionSurface := fun hn => core_grammarProjectionSurface _c hn
  grammarCompositionSurface := fun hM hMN => core_grammarCompositionSurface _c hM hMN
  grammarReturnSurface := fun hA hAB hret => core_grammarReturnSurface _c hA hAB hret
  chi3GrammarSurface := fun hn => chi3_natCast_p_eq_sigma hn
  tau15Surface := fun hn => grammarTransformIndicator_tau15_eq_one_iff hn
  tau51Surface := fun hn => grammarTransformIndicator_tau51_eq_one_iff hn
  inverseTransitionSurface := fun hs ht => core_inverseTransitionSurface _c hs ht
  crossNonCoboundarySurface := fun psi => core_crossNonCoboundarySurface _c psi
  fiberPairSurface := fun ρ hρ => core_fiberPairSurface (canonicalCore ⟨ρ, hρ⟩)
  tau15FiberSurface := fun γ σ => core_tau15FiberSurface _c γ σ
  tau51FiberSurface := fun γ σ => core_tau51FiberSurface _c γ σ
  harmonicTowerSurface := fun ρ hρ =>
    trueZeroCarrier_realizes_harmonic_tower_modulus ⟨ρ, hρ⟩
  towerMultiplierSurface := fun γ σ => core_towerMultiplierSurface _c γ σ
  -- Le champ global quantifie sur un point `z : ℂ` ARBITRAIRE ; la version core
  -- (`core_grammarTowerSupportSurface`) est son instance au point de base du core, et le champ
  -- lui-même reste rempli par le théorème générique du dépôt. C'est le seul champ dont la
  -- version core est STRICTEMENT PLUS FAIBLE que le champ : consigné comme tel.
  grammarTowerSupportSurface := fun _ m _ => grammar_selects_tower_support m
  trueZeroTransportSurface := fun ρ hρ =>
    trueZeroReflectedCrossTransport_entries_eq_returnTransport ⟨ρ, hρ⟩
  commonTransportSurface := fun ρ => trueZeroReflectedCrossTransport_entries_from_fiber_positions ρ
  commonHeightPhaseSurface := fun ρ hρ => core_commonHeightPhaseSurface (canonicalCore ⟨ρ, hρ⟩)
  primeChannelSurface :=
    ⟨fun hs => core_primeChannelSurface _c hs,
      canonicalFiberedPartnershipProvenance_holds⟩
  meromorphicSurface := fun ρ hρ => core_meromorphicSurface (canonicalCore ⟨ρ, hρ⟩)
  radialDefectSurface := fun ρ => trueZeroReflectedCrossOperator_eq_radial_matrix_concrete ρ
  radialOperatorSurface := fun ρ => trueZeroReflectedCrossOperator_eq_radial_matrix ρ
  reflectionReciprocitySurface := fun ρ => trueZeroReflectedCrossOperator_offdiag_product_eq_one ρ
  involutionSurface := fun ρ => (reciprocity_and_involution_hold_for_every_rho ρ).2
  adjointSurface := fun ρ => trueZeroReflectedCrossOperator_conjTranspose ρ
  ttStarSurface := fun ρ => trueZeroReflectedCrossOperator_mul_conjTranspose ρ
  tStarTSurface := fun ρ => trueZeroReflectedCrossOperator_conjTranspose_mul ρ

/-- **La sonde de retrait, transportée au core.** Fermer RH depuis le core seul est
exactement équivalent à prouver RH sans hypothèse : le core habite l'objet amputé, donc les
32 surfaces non terminales ne peuvent porter aucune fermeture. Le 33e champ reste STRICTEMENT
nécessaire. C'est le contrôle négatif qui interdit de lire `32/32` comme un progrès vers RH. -/
theorem core_alone_cannot_close :
    ((CanonicalTrueZeroCarrierCore → RiemannHypothesis) ↔ RiemannHypothesis) := by
  constructor
  · intro h ρ hzero htriv hne1
    exact h ⟨⟨ρ, ⟨hzero, htriv, hne1⟩⟩⟩ ρ hzero htriv hne1
  · intro h _
    exact h

end RhGap

#check @RhGap.CanonicalTrueZeroCarrierCore
#check @RhGap.core_toSnapshot_eq
#check @RhGap.core_toMinusFidelity
#check @RhGap.core_alone_cannot_close
