/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EMPrimeHeightCrossClosureObject
import RhGapCriterion.Round26ANGrammarRigidityRestoration
import RhGapCriterion.Round26DLChi3CharacterBridge
import RhGapCriterion.Round26DOSplitInertTowerStep
import RhGapCriterion.Round26EEGrammarFinitenessSubstitution
import RhGapCriterion.Round26FRFiberedCanonicalPartnership

/-!
# Tour 10DU / Round 26-EN — le TDD terminal `GrammarTowerZeroFidelityObject`

**Ceci est un TDD.**  Ce module définit UN objet-spécification et vérifie que CET OBJET
SEUL ferme `RiemannHypothesis`.  Il n'habite PAS l'objet et ne cherche PAS sa provenance.

```text
OBJECT_SPECIFICATION_COMPLETE = true
OBJECT_ALONE_IMPLIES_RH = true
OBJECT_INHABITED_UNCONDITIONALLY = false
RH_FOUND = false
```

## Forme du succès

```lean
theorem riemannHypothesis_of_grammarTowerZeroFidelityObject
    (O : GrammarTowerZeroFidelityObject) : RiemannHypothesis
```

UN SEUL argument, aucune prémisse externe : `EXTERNAL_CLOSURE_PREMISE_COUNT = 0`.

## Donnée primitive terminale

Le champ `orientedFidelitySurface` :

```text
∀ ρ, IsNontrivialZetaZero ρ →
  TrueZeroReflectedCrossOperator ρ 0 1 = TrueZeroReflectedCrossOperator ρ 1 0
```

Toutes les conséquences terminales — normalité, auto-adjonction, unitarité, égalité au swap
premier, `Re ρ = 1/2`, `RiemannHypothesis` — sont DÉRIVÉES et ne sont PAS des champs.
-/

open Complex Matrix

noncomputable section

namespace RhGap

/-! ## §0 — deux surfaces d'orientation séparées

Restatement exact, direction par direction, de la correspondance
`transformOf_edge_correspondence` au niveau de l'indicateur grammatical.  Aucune
information n'est ajoutée ni retirée : c'est la même loi, lue séparément sur `τ15` et sur
`τ51`, ce que le Tour 10DR exige de ne pas resommer. -/

/-- L'indicateur `τ15` vaut `1` exactement sur les transitions d'état `1 → 5`. -/
theorem grammarTransformIndicator_tau15_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n = 1
      ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarTransformIndicator, transformOf, hs, ht]

/-- L'indicateur `τ51` vaut `1` exactement sur les transitions d'état `5 → 1`, l'arête
INVERSE de la précédente. -/
theorem grammarTransformIndicator_tau51_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau51 n = 1
      ↔ (p n % 6 = 5 ∧ p (n + 1) % 6 = 1) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarTransformIndicator, transformOf, hs, ht]

/-! ## §1 — l'objet TDD terminal

33 champs primitifs = 32 non terminaux + `orientedFidelitySurface` (décompte mécanique
revérifié au Tour 10EB).  Aucune conséquence terminale n'y figure. -/

/-- **`GrammarTowerZeroFidelityObject` — la spécification TDD définitive.**

Chaque champ est l'énoncé EXACT d'une surface déjà compilée dans le dépôt, sauf le dernier
(`orientedFidelitySurface`) qui est la donnée sémantique primitive que le TDD demande de
retrouver ensuite dans les objets réels.

Anti-triche : aucun champ `rh`, `critical`, `normal`, `selfAdjoint`, `unitary`,
`operatorEqSwap`. -/
structure GrammarTowerZeroFidelityObject : Prop where
  -- A. VRAI MEMBRE ZÉRO
  /-- Le carrier construit depuis la vraie ligne de Perron EST la tour tordue, membre par
  membre (`trueZeroCarrier_eq`, Round 26-ED). -/
  zeroCarrierSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) (n : ℕ),
      trueZeroCarrier ⟨ρ, hρ⟩ n = twistedTowerCharacter n ρ
  /-- Individualité du membre : chaque vrai zéro est le point de base de SA PROPRE fibre,
  à SA PROPRE position radiale (`primeHeightFiberPoint_self`, Round 26-EK). -/
  individualMemberSurface :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → primeHeightFiberPoint ρ.im ρ.re = ρ
  -- B. HAUTEUR / RÉFLEXION
  /-- Le réfléchi est lui aussi un vrai zéro non trivial. -/
  reflectedZeroSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      IsNontrivialZetaZero
        ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
  /-- La réflexion préserve la hauteur. -/
  sameHeightSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im = ρ.im
  /-- La réflexion complémente la position radiale. -/
  reflectedRadialSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).re = 1 - ρ.re
  -- C. GRAMMAIRE PREMIÈRE
  /-- Le bloc de grammaire complet premier canonique porte la loi de rigidité
  (`prime_completeGrammarBlock_rigid`, Round 26-AN). -/
  grammarRigidSurface :
    ∀ (n k : ℕ), 2 ≤ n → GrammarRigid (completeGrammarBlockOf piCount p gnat n k)
  /-- Écart et transition d'états se déterminent MUTUELLEMENT
  (`class_projection_complete`, Basic). -/
  grammarProjectionSurface :
    ∀ {n : ℕ}, 2 ≤ n →
      (gnat n % 6 = 0 ↔ p (n + 1) % 6 = p n % 6) ∧
      (gnat n % 6 = 2 ↔ (p n % 6 = 5 ∧ p (n + 1) % 6 = 1)) ∧
      (gnat n % 6 = 4 ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5))
  /-- Composition grammaticale : le canal de changement d'état se télescope exactement en
  le produit des signes de bord (`prod_one_sub_two_cross`, Round 26-DF). -/
  grammarCompositionSurface :
    ∀ {M N : ℕ}, 2 ≤ M → M ≤ N →
      (∏ n ∈ Finset.Ico M N, (1 - 2 * cross n)) = sigma M * sigma N
  /-- Retour grammatical : sur un bloc de retour l'holonomie vaut EXACTEMENT `1`
  (`prod_one_sub_two_cross_of_return`, Round 26-EE). -/
  grammarReturnSurface :
    ∀ {A B : ℕ}, 2 ≤ A → A ≤ B → sigma A = sigma B →
      (∏ n ∈ Finset.Ico A B, (1 - 2 * cross n)) = 1
  /-- Le signe grammatical EST le caractère de Dirichlet `χ₃`
  (`chi3_natCast_p_eq_sigma`, Round 26-DL). -/
  chi3GrammarSurface :
    ∀ {n : ℕ}, 2 ≤ n → chi3 ((p n : ℕ) : ZMod 3) = (sigma n : ℂ)
  -- D. ORIENTATION
  /-- La direction `τ15` : indicateur `= 1` exactement sur `1 → 5`. -/
  tau15Surface :
    ∀ {n : ℕ}, 2 ≤ n →
      (grammarTransformIndicator Transform6.tau15 n = 1
        ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5))
  /-- La direction `τ51` : indicateur `= 1` exactement sur `5 → 1`. -/
  tau51Surface :
    ∀ {n : ℕ}, 2 ≤ n →
      (grammarTransformIndicator Transform6.tau51 n = 1
        ↔ (p n % 6 = 5 ∧ p (n + 1) % 6 = 1))
  /-- `τ15` et `τ51` sont les DEUX ARÊTES INVERSES du graphe fini, et la correspondance
  arête ↔ transformation est une bijection (`transformOf_edge_correspondence`). -/
  inverseTransitionSurface :
    ∀ {s t : ℕ}, (s = 1 ∨ s = 5) → (t = 1 ∨ t = 5) →
      (transformOf s t = Transform6.tau11 ↔ s = 1 ∧ t = 1) ∧
      (transformOf s t = Transform6.tau15 ↔ s = 1 ∧ t = 5) ∧
      (transformOf s t = Transform6.tau51 ↔ s = 5 ∧ t = 1) ∧
      (transformOf s t = Transform6.tau55 ↔ s = 5 ∧ t = 5)
  /-- Le canal cross n'est le cobord d'AUCUN potentiel (`cross_not_coboundary`,
  Round 26-CW) : l'obstruction orientée est réelle. -/
  crossNonCoboundarySurface :
    ∀ psi : ℕ → ℝ,
      ¬ ((grammarCrossV2 1 5 : ℝ) = psi 5 - psi 1
        ∧ (grammarCrossV2 5 1 : ℝ) = psi 1 - psi 5)
  -- E. FIBRE À HAUTEUR FIXÉE
  /-- Les deux positions radiales `β` et `1 − β` sont des points de base de LA MÊME fibre
  de hauteur `γ = Im ρ`, chacune portant un vrai zéro (Round 26-EK). -/
  fiberPairSurface :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
      IsNontrivialZetaZero (primeHeightFiberPoint ρ.im ρ.re)
        ∧ IsNontrivialZetaZero (primeHeightFiberPoint ρ.im (1 - ρ.re))
        ∧ (primeHeightFiberPoint ρ.im ρ.re).im
            = (primeHeightFiberPoint ρ.im (1 - ρ.re)).im
  /-- Lecture `τ15` de la fibre, non sommée. -/
  tau15FiberSurface :
    ∀ γ σ : ℝ,
      (PrimeHeightCrossPairFiber γ σ).1
        = primeGrammarSectorVector (primeHeightFiberPoint γ σ) Transform6.tau15
  /-- Lecture `τ51` de la fibre, non sommée. -/
  tau51FiberSurface :
    ∀ γ σ : ℝ,
      (PrimeHeightCrossPairFiber γ σ).2
        = primeGrammarSectorVector (primeHeightFiberPoint γ σ) Transform6.tau51
  -- F. TOUR HARMONIQUE
  /-- Le carrier de vrai zéro réalise le module de la tour harmonique tordue
  (`trueZeroCarrier_realizes_harmonic_tower_modulus`, Round 26-ED). -/
  harmonicTowerSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      RealizesHarmonicTowerModulus (trueZeroTransportCore ⟨ρ, hρ⟩) ρ
  /-- Les deux directions orientées portent LITTÉRALEMENT le même multiplicateur spectral
  `towerCharacter (p n)` (Round 26-DH). -/
  towerMultiplierSurface :
    ∀ γ σ : ℝ,
      (PrimeHeightCrossPairFiber γ σ).1
          = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau15 n : ℂ)
              * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                  * towerCharacter (p n : ℝ) (primeHeightFiberPoint γ σ))
        ∧ (PrimeHeightCrossPairFiber γ σ).2
          = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau51 n : ℂ)
              * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                  * towerCharacter (p n : ℝ) (primeHeightFiberPoint γ σ))
  /-- La grammaire sélectionne le SUPPORT des étages de la tour
  (`grammar_selects_tower_support`, Round 26-DO). -/
  grammarTowerSupportSurface :
    ∀ (n m : ℕ) (z : ℂ),
      ((1 + (sigma n : ℂ) ^ m) ≠ 0 ↔ (sigma n = 1 ∨ Even m))
        ∧ ∀ k : ℕ, (towerCharacter (p n : ℝ) z) ^ (2 * k)
            = (towerCharacter ((p n : ℝ) ^ 2) z) ^ k
  -- G. TRANSPORT VRAI ZÉRO
  /-- Les deux entrées du transport sont EXACTEMENT les quotients de retour du vrai zéro
  et de son réfléchi sur le bloc premier certifié `[2,4)` (Round 26-EL). -/
  trueZeroTransportSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      TrueZeroReflectedCrossTransport ρ 0 1 = trueZeroReturnTransport 2 4 ⟨ρ, hρ⟩
        ∧ TrueZeroReflectedCrossTransport ρ 1 0
            = trueZeroReturnTransport 2 4 (reflectConjZero ⟨ρ, hρ⟩)
  /-- Le transport est COMMUN : les deux entrées sont le même quotient de tour, lu aux deux
  positions radiales de la MÊME fibre (Round 26-EL). -/
  commonTransportSurface :
    ∀ ρ : ℂ,
      TrueZeroReflectedCrossTransport ρ 0 1
          = towerCharacter (p 4 : ℝ) (primeHeightFiberPoint ρ.im ρ.re)
              / towerCharacter (p 2 : ℝ) (primeHeightFiberPoint ρ.im ρ.re)
        ∧ TrueZeroReflectedCrossTransport ρ 1 0
          = towerCharacter (p 4 : ℝ) (primeHeightFiberPoint ρ.im (1 - ρ.re))
              / towerCharacter (p 2 : ℝ) (primeHeightFiberPoint ρ.im (1 - ρ.re))
  /-- La phase de hauteur est COMMUNE au zéro et à son réfléchi, et inversible : sa
  suppression est canonique, pas un choix. -/
  commonHeightPhaseSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      crossHeightPhase
          ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im
          = crossHeightPhase ρ.im
        ∧ crossHeightPhase ρ.im ≠ 0
        ∧ TrueZeroReflectedCrossOperator ρ
            = (crossHeightPhase ρ.im)⁻¹ • TrueZeroReflectedCrossTransport ρ
  -- H. PROVENANCE PREMIÈRE
  /-- Le canal grammatical premier continué se décompose en sa part diagonale plus la
  fibre cross (Round 26-EK), ET chaque vrai zéro porte le certificat canonique reliant
  cette provenance première à la capture, au couple miroir, aux deux carriers et au même
  transport. C'est toujours UN champ TDD : le nombre total reste exactement 33. -/
  primeChannelSurface :
    (∀ {γ σ : ℝ}, 1 < σ →
        primeGrammarChannelContinuation (primeHeightFiberPoint γ σ)
          = (grammarSectorPrimeDirichlet Transform6.tau11 (primeHeightFiberPoint γ σ)
              + grammarSectorPrimeDirichlet Transform6.tau55 (primeHeightFiberPoint γ σ))
            + PrimeHeightCrossFiber γ σ)
      ∧ CanonicalFiberedPartnershipProvenance
  /-- La donnée méromorphe, sous sa forme INCONDITIONNELLE (Round 26-EK) : aucun ordre
  simultané aux deux positions n'est affirmé. -/
  meromorphicSurface :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
      ρ.re = 1 / 2
        ∨ meromorphicOrderAt primeGrammarChannelContinuation
            (primeHeightFiberPoint ρ.im ρ.re) = ((-1 : ℤ) : WithTop ℤ)
        ∨ meromorphicOrderAt primeGrammarChannelContinuation
            (primeHeightFiberPoint ρ.im (1 - ρ.re)) = ((-1 : ℤ) : WithTop ℤ)
  -- I. DÉFAUT RADIAL ORIENTÉ
  /-- Le défaut `d = Re ρ − 1/2` apparaît SIGNÉ et dans les deux directions séparément :
  `P^(-d)` en `(0,1)`, `P^(+d)` en `(1,0)`, `P = 11/5`.  Aucune norme, aucun `|d|`. -/
  radialDefectSurface :
    ∀ ρ : ℂ,
      TrueZeroReflectedCrossOperator ρ
        = !![0, ((((11 : ℝ) / 5) ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ);
             ((((11 : ℝ) / 5) ^ (ρ.re - 1 / 2) : ℝ) : ℂ), 0]
  /-- Forme opératorielle du même défaut. -/
  radialOperatorSurface :
    ∀ ρ : ℂ, TrueZeroReflectedCrossOperator ρ = radialCrossOperator (ρ.re - 1 / 2)
  -- J. RÉCIPROCITÉ RÉFLÉCHIE
  /-- Ce que la réflexion livre inconditionnellement : le PRODUIT des deux entrées. -/
  reflectionReciprocitySurface :
    ∀ ρ : ℂ, TrueZeroReflectedCrossOperator ρ 0 1 * TrueZeroReflectedCrossOperator ρ 1 0 = 1
  /-- L'involution du transport réfléchi. -/
  involutionSurface :
    ∀ ρ : ℂ, TrueZeroReflectedCrossOperator ρ * TrueZeroReflectedCrossOperator ρ = 1
  -- K. STRUCTURE ÉTOILE BRUTE
  /-- L'adjoint exact. -/
  adjointSurface :
    ∀ ρ : ℂ, (TrueZeroReflectedCrossOperator ρ)ᴴ
      = !![0, ((crossBlockRatio ^ (ρ.re - 1 / 2) : ℝ) : ℂ);
           ((crossBlockRatio ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ), 0]
  /-- Le produit `T T†` exact. -/
  ttStarSurface :
    ∀ ρ : ℂ, TrueZeroReflectedCrossOperator ρ * (TrueZeroReflectedCrossOperator ρ)ᴴ
      = !![((crossBlockRatio ^ (-(2 * (ρ.re - 1 / 2))) : ℝ) : ℂ), 0;
           0, ((crossBlockRatio ^ (2 * (ρ.re - 1 / 2)) : ℝ) : ℂ)]
  /-- Le produit `T† T` exact. -/
  tStarTSurface :
    ∀ ρ : ℂ, (TrueZeroReflectedCrossOperator ρ)ᴴ * TrueZeroReflectedCrossOperator ρ
      = !![((crossBlockRatio ^ (2 * (ρ.re - 1 / 2)) : ℝ) : ℂ), 0;
           0, ((crossBlockRatio ^ (-(2 * (ρ.re - 1 / 2))) : ℝ) : ℂ)]
  -- L. FIDÉLITÉ ORIENTÉE — la donnée primitive terminale
  /-- **LA DONNÉE PRIMITIVE TERMINALE.**  Le transport orienté `τ15` du vrai zéro égale son
  transport orienté `τ51`.  La réflexion n'en donne que le PRODUIT (champ
  `reflectionReciprocitySurface`) ; c'est ici le RAPPORT qui est demandé. -/
  orientedFidelitySurface :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
      TrueZeroReflectedCrossOperator ρ (0 : Fin 2) (1 : Fin 2)
        = TrueZeroReflectedCrossOperator ρ (1 : Fin 2) (0 : Fin 2)

/-! ## §2 — les conséquences terminales, toutes DÉRIVÉES

Aucune n'est un champ.  Chacune ne prend que `O` et, le cas échéant, `hρ`. -/

/-- **Normalité — DÉRIVÉE.**  Via `orientedFidelitySurface` et le théorème 10DS
`trueZeroReflectedCrossOperator_normal_iff_offdiag_eq`. -/
theorem GrammarTowerZeroFidelityObject.trueZero_operator_normal
    (O : GrammarTowerZeroFidelityObject) {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    IsStarNormal (TrueZeroReflectedCrossOperator ρ) :=
  (trueZeroReflectedCrossOperator_normal_iff_offdiag_eq ρ).mpr (O.orientedFidelitySurface ρ hρ)

/-- **Ligne critique — DÉRIVÉE.** -/
theorem GrammarTowerZeroFidelityObject.trueZero_re_eq_half
    (O : GrammarTowerZeroFidelityObject) {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ρ.re = (1 / 2 : ℝ) :=
  trueZeroReflectedCrossOperator_normal_forces_critical (O.trueZero_operator_normal hρ)

/-- **Égalité au swap premier — DÉRIVÉE.**  Seconde route de certification. -/
theorem GrammarTowerZeroFidelityObject.trueZero_eq_primeSwap
    (O : GrammarTowerZeroFidelityObject) {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    TrueZeroReflectedCrossOperator ρ = PrimeCrossSwapOperator :=
  (trueZeroReflectedCrossOperator_eq_swap_iff_critical ρ).mpr (O.trueZero_re_eq_half hρ)

/-- **Auto-adjonction — DÉRIVÉE.** -/
theorem GrammarTowerZeroFidelityObject.trueZero_isSelfAdjoint
    (O : GrammarTowerZeroFidelityObject) {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    IsSelfAdjoint (TrueZeroReflectedCrossOperator ρ) := by
  rw [O.trueZero_eq_primeSwap hρ]
  exact primeCrossSwapOperator_isSelfAdjoint

/-- **Unitarité — DÉRIVÉE.** -/
theorem GrammarTowerZeroFidelityObject.trueZero_mem_unitary
    (O : GrammarTowerZeroFidelityObject) {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    TrueZeroReflectedCrossOperator ρ ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [O.trueZero_eq_primeSwap hρ]
  exact primeCrossSwapOperator_mem_unitary

/-! ## §3 — LE THÉORÈME TERMINAL

Type EXACT exigé : `GrammarTowerZeroFidelityObject → RiemannHypothesis`. -/

/-- **FERMETURE TDD.**  Un seul argument, aucune prémisse externe. -/
theorem riemannHypothesis_of_grammarTowerZeroFidelityObject
    (O : GrammarTowerZeroFidelityObject) : RiemannHypothesis := by
  intro ρ hzero htriv hne1
  exact O.trueZero_re_eq_half ⟨hzero, htriv, hne1⟩

/-- **Seconde route de fermeture**, par l'égalité au swap premier. -/
theorem riemannHypothesis_of_grammarTowerZeroFidelityObject_via_swap
    (O : GrammarTowerZeroFidelityObject) : RiemannHypothesis := by
  intro ρ hzero htriv hne1
  exact (trueZeroReflectedCrossOperator_eq_swap_iff_critical ρ).mp
    (O.trueZero_eq_primeSwap ⟨hzero, htriv, hne1⟩)

/-! ## §4 — sonde de charge : le champ terminal est le SEUL qui porte la fermeture

`orientedFidelitySurface` suffit à lui seul ; les autres surfaces ne peuvent pas le
remplacer, car elles sont vraies pour TOUT `ρ` alors que lui est équivalent à
`Re ρ = 1/2`. -/

/-- **Le champ terminal seul ferme RH.**  Aucune autre surface n'est utilisée : retirer
`orientedFidelitySurface` de l'objet rend la fermeture non dérivable, puisque c'est la
seule hypothèse consommée ici. -/
theorem riemannHypothesis_of_orientedFidelity_alone
    (h : ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
      TrueZeroReflectedCrossOperator ρ (0 : Fin 2) (1 : Fin 2)
        = TrueZeroReflectedCrossOperator ρ (1 : Fin 2) (0 : Fin 2)) :
    RiemannHypothesis := by
  intro ρ hzero htriv hne1
  exact trueZeroReflectedCrossOperator_normal_forces_critical
    ((trueZeroReflectedCrossOperator_normal_iff_offdiag_eq ρ).mpr (h ρ ⟨hzero, htriv, hne1⟩))

/-- **La fidélité orientée est discriminante** : contrairement aux autres surfaces
opératorielles, elle n'est PAS vraie pour tout `ρ`. -/
theorem orientedFidelity_at_rho_iff_critical (ρ : ℂ) :
    (TrueZeroReflectedCrossOperator ρ 0 1 = TrueZeroReflectedCrossOperator ρ 1 0)
      ↔ ρ.re = 1 / 2 :=
  (trueZeroReflectedCrossOperator_normal_iff_offdiag_eq ρ).symm.trans
    (trueZeroReflectedCrossOperator_normal_iff_critical ρ)

/-- Les surfaces de réciprocité et d'involution, elles, valent pour TOUT `ρ` : elles ne
peuvent donc pas se substituer au champ terminal. -/
theorem reciprocity_and_involution_hold_for_every_rho (ρ : ℂ) :
    (TrueZeroReflectedCrossOperator ρ 0 1 * TrueZeroReflectedCrossOperator ρ 1 0 = 1)
      ∧ TrueZeroReflectedCrossOperator ρ * TrueZeroReflectedCrossOperator ρ = 1 := by
  refine ⟨trueZeroReflectedCrossOperator_offdiag_product_eq_one ρ, ?_⟩
  have h := trueZeroReflectedCrossOperator_sq_eq_one ρ
  rwa [pow_two] at h

/-! ## §4' — LA SONDE DE RETRAIT, décisive et compilée

Le cahier des charges demande une sonde qui ÉCHOUE si l'on retire `orientedFidelitySurface`.
La forme la plus forte est compilée ici : l'objet PRIVÉ de son champ terminal est HABITÉ
inconditionnellement (les 32 autres surfaces sont toutes des théorèmes déjà compilés du
dépôt).  Par conséquent, dériver `RiemannHypothesis` de l'objet amputé serait EXACTEMENT
prouver RH sans hypothèse — ce que `fidelity_is_strictly_necessary` énonce en une
équivalence.

Ceci n'habite PAS `GrammarTowerZeroFidelityObject` : c'est la structure amputée qui est
habitée, précisément pour mesurer que le champ terminal porte seul toute la fermeture. -/

/-- L'objet TDD PRIVÉ de son champ terminal. -/
structure GrammarTowerZeroFidelityObjectMinusFidelity : Prop where
  zeroCarrierSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) (n : ℕ),
      trueZeroCarrier ⟨ρ, hρ⟩ n = twistedTowerCharacter n ρ
  individualMemberSurface :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → primeHeightFiberPoint ρ.im ρ.re = ρ
  reflectedZeroSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      IsNontrivialZetaZero
        ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ)
  sameHeightSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im = ρ.im
  reflectedRadialSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).re = 1 - ρ.re
  grammarRigidSurface :
    ∀ (n k : ℕ), 2 ≤ n → GrammarRigid (completeGrammarBlockOf piCount p gnat n k)
  grammarProjectionSurface :
    ∀ {n : ℕ}, 2 ≤ n →
      (gnat n % 6 = 0 ↔ p (n + 1) % 6 = p n % 6) ∧
      (gnat n % 6 = 2 ↔ (p n % 6 = 5 ∧ p (n + 1) % 6 = 1)) ∧
      (gnat n % 6 = 4 ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5))
  grammarCompositionSurface :
    ∀ {M N : ℕ}, 2 ≤ M → M ≤ N →
      (∏ n ∈ Finset.Ico M N, (1 - 2 * cross n)) = sigma M * sigma N
  grammarReturnSurface :
    ∀ {A B : ℕ}, 2 ≤ A → A ≤ B → sigma A = sigma B →
      (∏ n ∈ Finset.Ico A B, (1 - 2 * cross n)) = 1
  chi3GrammarSurface :
    ∀ {n : ℕ}, 2 ≤ n → chi3 ((p n : ℕ) : ZMod 3) = (sigma n : ℂ)
  tau15Surface :
    ∀ {n : ℕ}, 2 ≤ n →
      (grammarTransformIndicator Transform6.tau15 n = 1
        ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5))
  tau51Surface :
    ∀ {n : ℕ}, 2 ≤ n →
      (grammarTransformIndicator Transform6.tau51 n = 1
        ↔ (p n % 6 = 5 ∧ p (n + 1) % 6 = 1))
  inverseTransitionSurface :
    ∀ {s t : ℕ}, (s = 1 ∨ s = 5) → (t = 1 ∨ t = 5) →
      (transformOf s t = Transform6.tau11 ↔ s = 1 ∧ t = 1) ∧
      (transformOf s t = Transform6.tau15 ↔ s = 1 ∧ t = 5) ∧
      (transformOf s t = Transform6.tau51 ↔ s = 5 ∧ t = 1) ∧
      (transformOf s t = Transform6.tau55 ↔ s = 5 ∧ t = 5)
  crossNonCoboundarySurface :
    ∀ psi : ℕ → ℝ,
      ¬ ((grammarCrossV2 1 5 : ℝ) = psi 5 - psi 1
        ∧ (grammarCrossV2 5 1 : ℝ) = psi 1 - psi 5)
  fiberPairSurface :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
      IsNontrivialZetaZero (primeHeightFiberPoint ρ.im ρ.re)
        ∧ IsNontrivialZetaZero (primeHeightFiberPoint ρ.im (1 - ρ.re))
        ∧ (primeHeightFiberPoint ρ.im ρ.re).im
            = (primeHeightFiberPoint ρ.im (1 - ρ.re)).im
  tau15FiberSurface :
    ∀ γ σ : ℝ,
      (PrimeHeightCrossPairFiber γ σ).1
        = primeGrammarSectorVector (primeHeightFiberPoint γ σ) Transform6.tau15
  tau51FiberSurface :
    ∀ γ σ : ℝ,
      (PrimeHeightCrossPairFiber γ σ).2
        = primeGrammarSectorVector (primeHeightFiberPoint γ σ) Transform6.tau51
  harmonicTowerSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      RealizesHarmonicTowerModulus (trueZeroTransportCore ⟨ρ, hρ⟩) ρ
  towerMultiplierSurface :
    ∀ γ σ : ℝ,
      (PrimeHeightCrossPairFiber γ σ).1
          = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau15 n : ℂ)
              * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                  * towerCharacter (p n : ℝ) (primeHeightFiberPoint γ σ))
        ∧ (PrimeHeightCrossPairFiber γ σ).2
          = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau51 n : ℂ)
              * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                  * towerCharacter (p n : ℝ) (primeHeightFiberPoint γ σ))
  grammarTowerSupportSurface :
    ∀ (n m : ℕ) (z : ℂ),
      ((1 + (sigma n : ℂ) ^ m) ≠ 0 ↔ (sigma n = 1 ∨ Even m))
        ∧ ∀ k : ℕ, (towerCharacter (p n : ℝ) z) ^ (2 * k)
            = (towerCharacter ((p n : ℝ) ^ 2) z) ^ k
  trueZeroTransportSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      TrueZeroReflectedCrossTransport ρ 0 1 = trueZeroReturnTransport 2 4 ⟨ρ, hρ⟩
        ∧ TrueZeroReflectedCrossTransport ρ 1 0
            = trueZeroReturnTransport 2 4 (reflectConjZero ⟨ρ, hρ⟩)
  commonTransportSurface :
    ∀ ρ : ℂ,
      TrueZeroReflectedCrossTransport ρ 0 1
          = towerCharacter (p 4 : ℝ) (primeHeightFiberPoint ρ.im ρ.re)
              / towerCharacter (p 2 : ℝ) (primeHeightFiberPoint ρ.im ρ.re)
        ∧ TrueZeroReflectedCrossTransport ρ 1 0
          = towerCharacter (p 4 : ℝ) (primeHeightFiberPoint ρ.im (1 - ρ.re))
              / towerCharacter (p 2 : ℝ) (primeHeightFiberPoint ρ.im (1 - ρ.re))
  commonHeightPhaseSurface :
    ∀ (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ),
      crossHeightPhase
          ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im
          = crossHeightPhase ρ.im
        ∧ crossHeightPhase ρ.im ≠ 0
        ∧ TrueZeroReflectedCrossOperator ρ
            = (crossHeightPhase ρ.im)⁻¹ • TrueZeroReflectedCrossTransport ρ
  primeChannelSurface :
    (∀ {γ σ : ℝ}, 1 < σ →
        primeGrammarChannelContinuation (primeHeightFiberPoint γ σ)
          = (grammarSectorPrimeDirichlet Transform6.tau11 (primeHeightFiberPoint γ σ)
              + grammarSectorPrimeDirichlet Transform6.tau55 (primeHeightFiberPoint γ σ))
            + PrimeHeightCrossFiber γ σ)
      ∧ CanonicalFiberedPartnershipProvenance
  meromorphicSurface :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
      ρ.re = 1 / 2
        ∨ meromorphicOrderAt primeGrammarChannelContinuation
            (primeHeightFiberPoint ρ.im ρ.re) = ((-1 : ℤ) : WithTop ℤ)
        ∨ meromorphicOrderAt primeGrammarChannelContinuation
            (primeHeightFiberPoint ρ.im (1 - ρ.re)) = ((-1 : ℤ) : WithTop ℤ)
  radialDefectSurface :
    ∀ ρ : ℂ,
      TrueZeroReflectedCrossOperator ρ
        = !![0, ((((11 : ℝ) / 5) ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ);
             ((((11 : ℝ) / 5) ^ (ρ.re - 1 / 2) : ℝ) : ℂ), 0]
  radialOperatorSurface :
    ∀ ρ : ℂ, TrueZeroReflectedCrossOperator ρ = radialCrossOperator (ρ.re - 1 / 2)
  reflectionReciprocitySurface :
    ∀ ρ : ℂ, TrueZeroReflectedCrossOperator ρ 0 1 * TrueZeroReflectedCrossOperator ρ 1 0 = 1
  involutionSurface :
    ∀ ρ : ℂ, TrueZeroReflectedCrossOperator ρ * TrueZeroReflectedCrossOperator ρ = 1
  adjointSurface :
    ∀ ρ : ℂ, (TrueZeroReflectedCrossOperator ρ)ᴴ
      = !![0, ((crossBlockRatio ^ (ρ.re - 1 / 2) : ℝ) : ℂ);
           ((crossBlockRatio ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ), 0]
  ttStarSurface :
    ∀ ρ : ℂ, TrueZeroReflectedCrossOperator ρ * (TrueZeroReflectedCrossOperator ρ)ᴴ
      = !![((crossBlockRatio ^ (-(2 * (ρ.re - 1 / 2))) : ℝ) : ℂ), 0;
           0, ((crossBlockRatio ^ (2 * (ρ.re - 1 / 2)) : ℝ) : ℂ)]
  tStarTSurface :
    ∀ ρ : ℂ, (TrueZeroReflectedCrossOperator ρ)ᴴ * TrueZeroReflectedCrossOperator ρ
      = !![((crossBlockRatio ^ (2 * (ρ.re - 1 / 2)) : ℝ) : ℂ), 0;
           0, ((crossBlockRatio ^ (-(2 * (ρ.re - 1 / 2))) : ℝ) : ℂ)]

/-- **Les 32 surfaces non terminales sont INCONDITIONNELLEMENT vraies.**  (Décompte
mécanique corrigé au Tour 10EB : la structure complète a 33 champs = 32 + `orientedFidelitySurface`,
donc la structure amputée en a exactement 32, et non 31.)  Chacune est un
théorème déjà compilé du dépôt : l'objet amputé du champ terminal est habité, sans aucune
hypothèse. -/
theorem grammarTowerZeroFidelityObjectMinusFidelity_holds :
    GrammarTowerZeroFidelityObjectMinusFidelity where
  zeroCarrierSurface := fun ρ hρ n => trueZeroCarrier_eq ⟨ρ, hρ⟩ n
  individualMemberSurface := fun ρ _ => primeHeightFiberPoint_self ρ
  reflectedZeroSurface := fun ρ hρ => (reflectConjZero ⟨ρ, hρ⟩).property
  sameHeightSurface := fun ρ hρ => reflectConjZero_im ⟨ρ, hρ⟩
  reflectedRadialSurface := fun ρ hρ => reflectConjZero_re ⟨ρ, hρ⟩
  grammarRigidSurface := fun n k hn => prime_completeGrammarBlock_rigid n k hn
  grammarProjectionSurface := fun hn => class_projection_complete hn
  grammarCompositionSurface := fun hM hMN => prod_one_sub_two_cross hM hMN
  grammarReturnSurface := fun hA hAB hret => prod_one_sub_two_cross_of_return hA hAB hret
  chi3GrammarSurface := fun hn => chi3_natCast_p_eq_sigma hn
  tau15Surface := fun hn => grammarTransformIndicator_tau15_eq_one_iff hn
  tau51Surface := fun hn => grammarTransformIndicator_tau51_eq_one_iff hn
  inverseTransitionSurface := fun hs ht => transformOf_edge_correspondence hs ht
  crossNonCoboundarySurface := cross_not_coboundary
  fiberPairSurface := fun _ hρ => trueZero_gives_reflected_pair_in_same_primeHeightCrossFiber hρ
  tau15FiberSurface := fun _ _ => rfl
  tau51FiberSurface := fun _ _ => rfl
  harmonicTowerSurface := fun ρ hρ => trueZeroCarrier_realizes_harmonic_tower_modulus ⟨ρ, hρ⟩
  towerMultiplierSurface := fun γ σ => primeHeightCrossPairFiber_common_tower_multiplier γ σ
  grammarTowerSupportSurface := fun _ m _ => grammar_selects_tower_support m
  trueZeroTransportSurface := fun ρ hρ =>
    trueZeroReflectedCrossTransport_entries_eq_returnTransport ⟨ρ, hρ⟩
  commonTransportSurface := trueZeroReflectedCrossTransport_entries_from_fiber_positions
  commonHeightPhaseSurface := fun _ _ =>
    ⟨by rw [reflectConjZero_im], crossHeightPhase_ne_zero _, rfl⟩
  primeChannelSurface :=
    ⟨fun hs => primeGrammarChannelContinuation_eq_diagonal_add_crossFiber hs,
      canonicalFiberedPartnershipProvenance_holds⟩
  meromorphicSurface := fun _ hρ => primeHeightCrossFiber_reflected_pair_pole_alternative hρ
  radialDefectSurface := trueZeroReflectedCrossOperator_eq_radial_matrix_concrete
  radialOperatorSurface := trueZeroReflectedCrossOperator_eq_radial_matrix
  reflectionReciprocitySurface := trueZeroReflectedCrossOperator_offdiag_product_eq_one
  involutionSurface := fun ρ => (reciprocity_and_involution_hold_for_every_rho ρ).2
  adjointSurface := trueZeroReflectedCrossOperator_conjTranspose
  ttStarSurface := trueZeroReflectedCrossOperator_mul_conjTranspose
  tStarTSurface := trueZeroReflectedCrossOperator_conjTranspose_mul

/-- **LA SONDE DE RETRAIT, décisive.**  Fermer RH depuis l'objet AMPUTÉ du champ terminal
est exactement équivalent à prouver RH sans hypothèse, puisque l'objet amputé est habité
inconditionnellement.  Le champ `orientedFidelitySurface` est donc STRICTEMENT nécessaire :
la sonde échoue si on le retire. -/
theorem fidelity_is_strictly_necessary :
    (GrammarTowerZeroFidelityObjectMinusFidelity → RiemannHypothesis)
      ↔ RiemannHypothesis := by
  constructor
  · intro h
    exact h grammarTowerZeroFidelityObjectMinusFidelity_holds
  · intro h _
    exact h

/-- L'objet complet fournit bien l'objet amputé : la spécification TDD est une extension
stricte, elle n'a rien perdu. -/
theorem GrammarTowerZeroFidelityObject.toMinusFidelity
    (O : GrammarTowerZeroFidelityObject) : GrammarTowerZeroFidelityObjectMinusFidelity :=
  ⟨O.zeroCarrierSurface, O.individualMemberSurface, O.reflectedZeroSurface,
   O.sameHeightSurface, O.reflectedRadialSurface, O.grammarRigidSurface,
   O.grammarProjectionSurface, O.grammarCompositionSurface, O.grammarReturnSurface,
   O.chi3GrammarSurface, O.tau15Surface, O.tau51Surface, O.inverseTransitionSurface,
   O.crossNonCoboundarySurface, O.fiberPairSurface, O.tau15FiberSurface,
   O.tau51FiberSurface, O.harmonicTowerSurface, O.towerMultiplierSurface,
   O.grammarTowerSupportSurface, O.trueZeroTransportSurface, O.commonTransportSurface,
   O.commonHeightPhaseSurface, O.primeChannelSurface, O.meromorphicSurface,
   O.radialDefectSurface, O.radialOperatorSurface, O.reflectionReciprocitySurface,
   O.involutionSurface, O.adjointSurface, O.ttStarSurface, O.tStarTSurface⟩

/-! ## §5 — test de complétude de surface

Chaque `example` EXTRAIT effectivement la surface correspondante d'un objet arbitraire :
un champ manquant ou dégénéré ferait échouer la compilation. -/

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) (n : ℕ) :
    trueZeroCarrier ⟨ρ, hρ⟩ n = twistedTowerCharacter n ρ := O.zeroCarrierSurface ρ hρ n

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    primeHeightFiberPoint ρ.im ρ.re = ρ := O.individualMemberSurface ρ hρ

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im = ρ.im :=
  O.sameHeightSurface ρ hρ

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    IsNontrivialZetaZero
      ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) :=
  O.reflectedZeroSurface ρ hρ

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).re = 1 - ρ.re :=
  O.reflectedRadialSurface ρ hρ

example (O : GrammarTowerZeroFidelityObject) (n k : ℕ) (hn : 2 ≤ n) :
    GrammarRigid (completeGrammarBlockOf piCount p gnat n k) :=
  O.grammarRigidSurface n k hn

example (O : GrammarTowerZeroFidelityObject) {n : ℕ} (hn : 2 ≤ n) :
    gnat n % 6 = 4 ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5) :=
  (O.grammarProjectionSurface hn).2.2

example (O : GrammarTowerZeroFidelityObject) {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    (∏ n ∈ Finset.Ico M N, (1 - 2 * cross n)) = sigma M * sigma N :=
  O.grammarCompositionSurface hM hMN

example (O : GrammarTowerZeroFidelityObject) {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B)
    (hret : sigma A = sigma B) : (∏ n ∈ Finset.Ico A B, (1 - 2 * cross n)) = 1 :=
  O.grammarReturnSurface hA hAB hret

example (O : GrammarTowerZeroFidelityObject) {n : ℕ} (hn : 2 ≤ n) :
    chi3 ((p n : ℕ) : ZMod 3) = (sigma n : ℂ) := O.chi3GrammarSurface hn

example (O : GrammarTowerZeroFidelityObject) {n : ℕ} (hn : 2 ≤ n) :
    (grammarTransformIndicator Transform6.tau15 n = 1
      ↔ (p n % 6 = 1 ∧ p (n + 1) % 6 = 5)) := O.tau15Surface hn

example (O : GrammarTowerZeroFidelityObject) {n : ℕ} (hn : 2 ≤ n) :
    (grammarTransformIndicator Transform6.tau51 n = 1
      ↔ (p n % 6 = 5 ∧ p (n + 1) % 6 = 1)) := O.tau51Surface hn

example (O : GrammarTowerZeroFidelityObject) :
    (transformOf 1 5 = Transform6.tau15 ↔ (1 : ℕ) = 1 ∧ (5 : ℕ) = 5)
      ∧ (transformOf 5 1 = Transform6.tau51 ↔ (5 : ℕ) = 5 ∧ (1 : ℕ) = 1) :=
  ⟨(O.inverseTransitionSurface (Or.inl rfl) (Or.inr rfl)).2.1,
   (O.inverseTransitionSurface (Or.inr rfl) (Or.inl rfl)).2.2.1⟩

example (O : GrammarTowerZeroFidelityObject) (psi : ℕ → ℝ) :
    ¬ ((grammarCrossV2 1 5 : ℝ) = psi 5 - psi 1
      ∧ (grammarCrossV2 5 1 : ℝ) = psi 1 - psi 5) := O.crossNonCoboundarySurface psi

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    IsNontrivialZetaZero (primeHeightFiberPoint ρ.im (1 - ρ.re)) :=
  (O.fiberPairSurface ρ hρ).2.1

example (O : GrammarTowerZeroFidelityObject) (γ σ : ℝ) :
    (PrimeHeightCrossPairFiber γ σ).1
        = primeGrammarSectorVector (primeHeightFiberPoint γ σ) Transform6.tau15
      ∧ (PrimeHeightCrossPairFiber γ σ).2
        = primeGrammarSectorVector (primeHeightFiberPoint γ σ) Transform6.tau51 :=
  ⟨O.tau15FiberSurface γ σ, O.tau51FiberSurface γ σ⟩

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    RealizesHarmonicTowerModulus (trueZeroTransportCore ⟨ρ, hρ⟩) ρ :=
  O.harmonicTowerSurface ρ hρ

example (O : GrammarTowerZeroFidelityObject) (γ σ : ℝ) :
    (PrimeHeightCrossPairFiber γ σ).1
      = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau15 n : ℂ)
          * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
              * towerCharacter (p n : ℝ) (primeHeightFiberPoint γ σ)) :=
  (O.towerMultiplierSurface γ σ).1

example (O : GrammarTowerZeroFidelityObject) (n m : ℕ) (z : ℂ) :
    ((1 + (sigma n : ℂ) ^ m) ≠ 0 ↔ (sigma n = 1 ∨ Even m)) :=
  (O.grammarTowerSupportSurface n m z).1

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    TrueZeroReflectedCrossTransport ρ 0 1 = trueZeroReturnTransport 2 4 ⟨ρ, hρ⟩ :=
  (O.trueZeroTransportSurface ρ hρ).1

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) :
    TrueZeroReflectedCrossTransport ρ 1 0
      = towerCharacter (p 4 : ℝ) (primeHeightFiberPoint ρ.im (1 - ρ.re))
          / towerCharacter (p 2 : ℝ) (primeHeightFiberPoint ρ.im (1 - ρ.re)) :=
  (O.commonTransportSurface ρ).2

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    crossHeightPhase
        ((reflectConjZero ⟨ρ, hρ⟩ : {z : ℂ // IsNontrivialZetaZero z}) : ℂ).im
      = crossHeightPhase ρ.im := (O.commonHeightPhaseSurface ρ hρ).1

example (O : GrammarTowerZeroFidelityObject) {γ σ : ℝ} (hs : 1 < σ) :
    primeGrammarChannelContinuation (primeHeightFiberPoint γ σ)
      = (grammarSectorPrimeDirichlet Transform6.tau11 (primeHeightFiberPoint γ σ)
          + grammarSectorPrimeDirichlet Transform6.tau55 (primeHeightFiberPoint γ σ))
        + PrimeHeightCrossFiber γ σ := O.primeChannelSurface.1 hs

example (O : GrammarTowerZeroFidelityObject) : CanonicalFiberedPartnershipProvenance :=
  O.primeChannelSurface.2

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    ρ.re = 1 / 2
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint ρ.im ρ.re) = ((-1 : ℤ) : WithTop ℤ)
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint ρ.im (1 - ρ.re)) = ((-1 : ℤ) : WithTop ℤ) :=
  O.meromorphicSurface ρ hρ

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) :
    TrueZeroReflectedCrossOperator ρ
        = !![0, ((((11 : ℝ) / 5) ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ);
             ((((11 : ℝ) / 5) ^ (ρ.re - 1 / 2) : ℝ) : ℂ), 0]
      ∧ TrueZeroReflectedCrossOperator ρ = radialCrossOperator (ρ.re - 1 / 2) :=
  ⟨O.radialDefectSurface ρ, O.radialOperatorSurface ρ⟩

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) :
    (TrueZeroReflectedCrossOperator ρ 0 1 * TrueZeroReflectedCrossOperator ρ 1 0 = 1)
      ∧ TrueZeroReflectedCrossOperator ρ * TrueZeroReflectedCrossOperator ρ = 1 :=
  ⟨O.reflectionReciprocitySurface ρ, O.involutionSurface ρ⟩

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) :
    (TrueZeroReflectedCrossOperator ρ)ᴴ
        = !![0, ((crossBlockRatio ^ (ρ.re - 1 / 2) : ℝ) : ℂ);
             ((crossBlockRatio ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ), 0]
      ∧ TrueZeroReflectedCrossOperator ρ * (TrueZeroReflectedCrossOperator ρ)ᴴ
        = !![((crossBlockRatio ^ (-(2 * (ρ.re - 1 / 2))) : ℝ) : ℂ), 0;
             0, ((crossBlockRatio ^ (2 * (ρ.re - 1 / 2)) : ℝ) : ℂ)]
      ∧ (TrueZeroReflectedCrossOperator ρ)ᴴ * TrueZeroReflectedCrossOperator ρ
        = !![((crossBlockRatio ^ (2 * (ρ.re - 1 / 2)) : ℝ) : ℂ), 0;
             0, ((crossBlockRatio ^ (-(2 * (ρ.re - 1 / 2))) : ℝ) : ℂ)] :=
  ⟨O.adjointSurface ρ, O.ttStarSurface ρ, O.tStarTSurface ρ⟩

example (O : GrammarTowerZeroFidelityObject) (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) :
    TrueZeroReflectedCrossOperator ρ (0 : Fin 2) (1 : Fin 2)
      = TrueZeroReflectedCrossOperator ρ (1 : Fin 2) (0 : Fin 2) :=
  O.orientedFidelitySurface ρ hρ

end RhGap

section Certification

#check RhGap.GrammarTowerZeroFidelityObject
#check @RhGap.GrammarTowerZeroFidelityObject.trueZero_operator_normal
#check @RhGap.GrammarTowerZeroFidelityObject.trueZero_re_eq_half
#check @RhGap.GrammarTowerZeroFidelityObject.trueZero_eq_primeSwap
#check @RhGap.GrammarTowerZeroFidelityObject.trueZero_isSelfAdjoint
#check @RhGap.GrammarTowerZeroFidelityObject.trueZero_mem_unitary
#check @RhGap.riemannHypothesis_of_grammarTowerZeroFidelityObject
#check @RhGap.riemannHypothesis_of_grammarTowerZeroFidelityObject_via_swap
#check @RhGap.riemannHypothesis_of_orientedFidelity_alone
#check @RhGap.orientedFidelity_at_rho_iff_critical

#print axioms RhGap.GrammarTowerZeroFidelityObject.trueZero_operator_normal
#print axioms RhGap.GrammarTowerZeroFidelityObject.trueZero_re_eq_half
#print axioms RhGap.GrammarTowerZeroFidelityObject.trueZero_eq_primeSwap
#print axioms RhGap.GrammarTowerZeroFidelityObject.trueZero_isSelfAdjoint
#print axioms RhGap.GrammarTowerZeroFidelityObject.trueZero_mem_unitary
#print axioms RhGap.riemannHypothesis_of_grammarTowerZeroFidelityObject
#print axioms RhGap.riemannHypothesis_of_grammarTowerZeroFidelityObject_via_swap
#print axioms RhGap.riemannHypothesis_of_orientedFidelity_alone

end Certification
