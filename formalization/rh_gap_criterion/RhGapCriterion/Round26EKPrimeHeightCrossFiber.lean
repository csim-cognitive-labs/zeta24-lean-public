/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26CUPrimeChannelCompletion
import RhGapCriterion.Round26CXTowerCarrierBridge
import RhGapCriterion.Round26B4ConstellationReflectionInvolution

/-!
# Tour 10DR / Round 26-EK — la fibre première à hauteur fixée `PrimeHeightCrossFiber`

Ce module construit un objet PREMIER, CONCRET et INCONDITIONNEL : la fibre à hauteur réelle
fixée `γ`, paramétrée par la coordonnée radiale `σ`, portant la composante `cross` ORIENTÉE
du canal grammatical premier continué.

```text
𝒞_γ(σ)  :=  crossComponent ( 𝒢 (σ + i γ) )
```

où `𝒢` est le vecteur des quatre secteurs grammaticaux `grammarSectorPrimeDirichlet`
(dont la somme globale est exactement `primeGrammarChannelContinuation` sur `Re s > 1`,
cf. `primeGrammarChannelContinuation_eq_fourGrammarSectors`), et `crossComponent` est
l'extracteur DÉJÀ EXISTANT `sectorCrossCoord v = v τ15 + v τ51`
(`Round26B4GrammarSpectralSectors.lean`).

## Ce que ce module fait

1. `primeHeightFiberPoint γ σ = (σ : ℂ) + I * γ` — le point de base de la fibre ;
2. `primeGrammarSectorVector s τ = grammarSectorPrimeDirichlet τ s` — le vecteur de secteurs ;
3. `PrimeHeightCrossFiber γ σ = sectorCrossCoord (primeGrammarSectorVector (…))` — la fibre ;
4. l'ancrage global : sur `Re s > 1`, `sectorGlobalCoord` du même vecteur EST
   `primeGrammarChannelContinuation` (§2) ;
5. le coefficient effectivement sommé par la fibre est EXACTEMENT `grammarCrossV2`, le
   même objet que celui du théorème d'obstruction orientée `cross_not_coboundary` (§3) ;
6. un vrai zéro `ρ = β + iγ` est LE point de base de `𝒞_γ` en position radiale `β`, et son
   réfléchi `ρ⋆ = 1 − conj ρ` est LE point de base de LA MÊME fibre `𝒞_γ` en position
   radiale `1 − β` (§4–§6) ;
7. la donnée méromorphe déjà compilée (`meromorphicOrderAt … = −1`) est transportée aux deux
   positions radiales, chacune sous sa propre condition de demi-plan, plus une alternative
   INCONDITIONNELLE (§5) ;
8. l'action de dilatation harmonique déjà compilée, restaurée sur les coordonnées
   `(β, γ)` de la fibre (§7).

## Ce que ce module NE fait PAS

* aucune norme `‖𝒞_γ(σ)‖` n'est prise comme représentation ; la composante `cross` reste
  COMPLEXE et ORIENTÉE ;
* aucun quotient radial, aucun `interfaceRatio`, aucun `LoopPowerBoundedAt`,
  aucun `UniformCarrierBound`, aucun nouveau `Prop` terminal ;
* la DÉFINITION de la fibre ne mentionne ni `IsNontrivialZetaZero`, ni `RiemannHypothesis`,
  ni `TrueZeroRightHalfPlane`, ni `PrimeHeightSquareBridge`, ni `ChebyshevExponentFamily` ;
* AUCUNE rigidité nouvelle n'est déduite : il n'est PAS affirmé que `β = 1 − β`, ni que
  `β = 1/2`. Le tour s'arrête à la GÉOMÉTRIE d'insertion.

`RIEMANN_HYPOTHESIS_PROVED` reste `false`.
-/

open Complex

noncomputable section

namespace RhGap

/-! ## §1 — le point de base de la fibre, et la fibre elle-même -/

/-- Point de base de la fibre de hauteur `γ` à la position radiale `σ`. -/
noncomputable def primeHeightFiberPoint (γ σ : ℝ) : ℂ :=
  (σ : ℂ) + Complex.I * (γ : ℂ)

@[simp] theorem primeHeightFiberPoint_re (γ σ : ℝ) :
    (primeHeightFiberPoint γ σ).re = σ := by
  simp [primeHeightFiberPoint]

@[simp] theorem primeHeightFiberPoint_im (γ σ : ℝ) :
    (primeHeightFiberPoint γ σ).im = γ := by
  simp [primeHeightFiberPoint]

/-- Le vecteur des quatre secteurs grammaticaux du canal premier, au point `s`.  C'est la
donnée `𝒢 s` : aucune information n'est perdue, les quatre coordonnées sont conservées. -/
noncomputable def primeGrammarSectorVector (s : ℂ) : Transform6 → ℂ :=
  fun τ => grammarSectorPrimeDirichlet τ s

@[simp] theorem primeGrammarSectorVector_apply (s : ℂ) (τ : Transform6) :
    primeGrammarSectorVector s τ = grammarSectorPrimeDirichlet τ s := rfl

/-- **L'objet du tour.**  La fibre première à hauteur fixée `γ`, de coordonnée radiale `σ`,
valeur = composante `cross` ORIENTÉE (complexe) du canal grammatical premier continué.

Définition INCONDITIONNELLE : calculable pour tous `γ σ : ℝ`, sans aucune hypothèse de
zéro, de RH ou de famille de Chebyshev. -/
noncomputable def PrimeHeightCrossFiber (γ σ : ℝ) : ℂ :=
  sectorCrossCoord (primeGrammarSectorVector (primeHeightFiberPoint γ σ))

/-- **§8 du cahier des charges — dépliage : la fibre est bien la composante `cross`.** -/
theorem primeHeightCrossFiber_eq_crossComponent (γ σ : ℝ) :
    PrimeHeightCrossFiber γ σ
      = sectorCrossCoord (primeGrammarSectorVector ((σ : ℂ) + Complex.I * (γ : ℂ))) := rfl

/-- Forme explicite : somme des deux secteurs orientés `τ15` et `τ51`. -/
theorem primeHeightCrossFiber_eq_sector_sum (γ σ : ℝ) :
    PrimeHeightCrossFiber γ σ
      = grammarSectorPrimeDirichlet Transform6.tau15 (primeHeightFiberPoint γ σ)
        + grammarSectorPrimeDirichlet Transform6.tau51 (primeHeightFiberPoint γ σ) := rfl

/-- La fibre n'est PAS l'objet global : sa coordonnée conjuguée orientée `τ15 − τ51`
(le cobord) est conservée séparément et n'est pas détruite par la construction. -/
theorem primeHeightCrossFiber_add_coboundaryCoord (γ σ : ℝ) :
    PrimeHeightCrossFiber γ σ
        + sectorCoboundaryCoord (primeGrammarSectorVector (primeHeightFiberPoint γ σ))
      = 2 * grammarSectorPrimeDirichlet Transform6.tau15 (primeHeightFiberPoint γ σ) := by
  simp [PrimeHeightCrossFiber, sectorCrossCoord, sectorCoboundaryCoord,
    primeGrammarSectorVector]
  ring

/-! ## §2 — ancrage : le vecteur de secteurs porte bien le canal premier continué -/

/-- Expansion de la somme sur les quatre transformations primitives. -/
theorem sum_transform6 (f : Transform6 → ℂ) :
    ∑ τ : Transform6, f τ
      = f Transform6.tau11 + f Transform6.tau15
        + f Transform6.tau51 + f Transform6.tau55 := by
  rw [show (Finset.univ : Finset Transform6)
      = {Transform6.tau11, Transform6.tau15, Transform6.tau51, Transform6.tau55} by decide]
  simp
  ring

/-- Sur `Re s > 1`, la coordonnée GLOBALE du même vecteur de secteurs est exactement le canal
grammatical premier continué.  La fibre `cross` est donc une coordonnée EXACTE de `𝒢`, pas un
nouvel observable. -/
theorem sectorGlobalCoord_primeGrammarSectorVector
    {s : ℂ} (hs : 1 < s.re) :
    sectorGlobalCoord (primeGrammarSectorVector s) = primeGrammarChannelContinuation s := by
  rw [primeGrammarChannelContinuation_eq_fourGrammarSectors hs, sum_transform6]
  simp [sectorGlobalCoord, primeGrammarSectorVector]

/-- Décomposition exacte diagonale + `cross` du canal premier continué sur `Re s > 1`. -/
theorem primeGrammarChannelContinuation_eq_diagonal_add_crossFiber
    {γ σ : ℝ} (hs : 1 < σ) :
    primeGrammarChannelContinuation (primeHeightFiberPoint γ σ)
      = (grammarSectorPrimeDirichlet Transform6.tau11 (primeHeightFiberPoint γ σ)
          + grammarSectorPrimeDirichlet Transform6.tau55 (primeHeightFiberPoint γ σ))
        + PrimeHeightCrossFiber γ σ := by
  have hre : 1 < (primeHeightFiberPoint γ σ).re := by
    rw [primeHeightFiberPoint_re]; exact hs
  rw [← sectorGlobalCoord_primeGrammarSectorVector hre]
  simp [sectorGlobalCoord, PrimeHeightCrossFiber, sectorCrossCoord, primeGrammarSectorVector]
  ring

/-! ## §3 — la signature `cross` : le coefficient sommé EST `grammarCrossV2` -/

/-- **Le coefficient de la fibre est exactement l'indicateur de croisement `grammarCrossV2`.**
Sur toute transition primitive `n ≥ 2`, la somme des indicateurs `τ15` et `τ51` — c'est-à-dire
le coefficient effectivement porté par `PrimeHeightCrossFiber` — coïncide avec l'entier
`grammarCrossV2 (p n % 6) (p (n+1) % 6)` de `ScaleRigidity.lean`. -/
theorem crossFiber_coefficient_eq_grammarCrossV2 {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
        + grammarTransformIndicator Transform6.tau51 n
      = ((grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℤ) : ℝ) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [grammarCrossV2, grammarTransformIndicator, transformOf, hs, ht]

/-- Représentation de Dirichlet de la fibre sur `Re s > 1`, contre le poids premier canonique,
avec le coefficient `cross`. -/
theorem primeHeightCrossFiber_eq_tsum {γ σ : ℝ} (hs : 1 < σ) :
    PrimeHeightCrossFiber γ σ
      = ∑' n : ℕ,
          (((grammarTransformIndicator Transform6.tau15 n
              + grammarTransformIndicator Transform6.tau51 n : ℝ)) : ℂ)
            * primeDirichletWeight (primeHeightFiberPoint γ σ) n := by
  have hre : 1 < (primeHeightFiberPoint γ σ).re := by
    rw [primeHeightFiberPoint_re]; exact hs
  have h15 : Summable (fun n : ℕ =>
      (grammarTransformIndicator Transform6.tau15 n : ℂ)
        * primeDirichletWeight (primeHeightFiberPoint γ σ) n) := by
    simpa [primeDirichletWeight, mul_assoc] using
      grammarSectorPrimeDirichlet_summable_re_gt_one Transform6.tau15 hre
  have h51 : Summable (fun n : ℕ =>
      (grammarTransformIndicator Transform6.tau51 n : ℂ)
        * primeDirichletWeight (primeHeightFiberPoint γ σ) n) := by
    simpa [primeDirichletWeight, mul_assoc] using
      grammarSectorPrimeDirichlet_summable_re_gt_one Transform6.tau51 hre
  rw [primeHeightCrossFiber_eq_sector_sum,
    grammarSectorPrimeDirichlet_eq_tsum_weight Transform6.tau15,
    grammarSectorPrimeDirichlet_eq_tsum_weight Transform6.tau51,
    ← h15.tsum_add h51]
  apply tsum_congr
  intro n
  push_cast
  ring

/-- **§9 du cahier des charges.** L'obstruction orientée exacte déjà compilée
(`cross_not_coboundary`) porte sur EXACTEMENT l'indicateur `grammarCrossV2` que
`crossFiber_coefficient_eq_grammarCrossV2` identifie comme coefficient de la fibre.
Aucune conséquence sur `Re ρ` n'est tirée ici. -/
theorem crossFiber_signature_not_coboundary (psi : ℕ → ℝ) :
    ¬ ((grammarCrossV2 1 5 : ℝ) = psi 5 - psi 1
        ∧ (grammarCrossV2 5 1 : ℝ) = psi 1 - psi 5) :=
  cross_not_coboundary psi

/-! ## §4 — un vrai zéro est le point de base de sa propre fibre de hauteur -/

/-- Le point de base de la fibre `𝒞_{Im ρ}` en position radiale `Re ρ` EST `ρ`. -/
theorem primeHeightFiberPoint_self (ρ : ℂ) :
    primeHeightFiberPoint ρ.im ρ.re = ρ := by
  apply Complex.ext <;> simp

/-- Le point de base de LA MÊME fibre `𝒞_{Im ρ}` en position radiale `1 − Re ρ` est
exactement le réfléchi `ρ⋆ = 1 − conj ρ`. -/
theorem primeHeightFiberPoint_reflected (ρ : ℂ) :
    primeHeightFiberPoint ρ.im (1 - ρ.re) = 1 - (starRingEnd ℂ) ρ := by
  apply Complex.ext <;> simp

/-- Le réfléchi a la MÊME hauteur : `γ(ρ⋆) = γ(ρ)`. -/
theorem reflected_same_height (ρ : ℂ) :
    (1 - (starRingEnd ℂ) ρ).im = ρ.im := by
  simp

/-- Le réfléchi a la position radiale complémentaire `1 − β`. -/
theorem reflected_radial_position (ρ : ℂ) :
    (1 - (starRingEnd ℂ) ρ).re = 1 - ρ.re := by
  simp

/-- **§5 du cahier des charges.**  Un vrai zéro `ρ` est le point de base de la fibre de sa
propre hauteur, en position radiale `Re ρ` : la donnée « vrai zéro » est présente dans
`𝒞_{Im ρ}` au point radial `β`. -/
theorem primeHeightCrossFiber_at_trueZero
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    IsNontrivialZetaZero (primeHeightFiberPoint ρ.im ρ.re) := by
  rw [primeHeightFiberPoint_self]
  exact hρ

/-- **§6 du cahier des charges.**  Le zéro RÉFLÉCHI est le point de base de LA MÊME fibre de
hauteur `Im ρ`, en position radiale `1 − Re ρ`. -/
theorem primeHeightCrossFiber_reflected_same_height
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    IsNontrivialZetaZero (primeHeightFiberPoint ρ.im (1 - ρ.re)) := by
  rw [primeHeightFiberPoint_reflected]
  exact (reflectConjZero ⟨ρ, hρ⟩).property

/-- **§7 du cahier des charges — la paire réfléchie vit dans UNE SEULE fibre.**

Pour tout vrai zéro `ρ = β + iγ`, les DEUX positions radiales `β` et `1 − β` sont des points
de base de la MÊME fibre première `𝒞_γ`, et chacune porte un vrai zéro.  Aucune égalité
`β = 1 − β` n'est affirmée. -/
theorem trueZero_gives_reflected_pair_in_same_primeHeightCrossFiber
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    IsNontrivialZetaZero (primeHeightFiberPoint ρ.im ρ.re)
      ∧ IsNontrivialZetaZero (primeHeightFiberPoint ρ.im (1 - ρ.re))
      ∧ (primeHeightFiberPoint ρ.im ρ.re).im = (primeHeightFiberPoint ρ.im (1 - ρ.re)).im :=
  ⟨primeHeightCrossFiber_at_trueZero hρ,
   primeHeightCrossFiber_reflected_same_height hρ,
   by simp⟩

/-- Version « fibre » explicite : les deux valeurs `𝒞_γ(β)` et `𝒞_γ(1−β)` sont deux lectures
du MÊME objet `PrimeHeightCrossFiber ρ.im`, évalué en deux positions radiales.  (Énoncé de
géométrie pure : c'est l'application partielle qui est commune.) -/
theorem primeHeightCrossFiber_reflected_pair_same_function (ρ : ℂ) :
    (fun σ : ℝ => PrimeHeightCrossFiber ρ.im σ) ρ.re
        = PrimeHeightCrossFiber ρ.im ρ.re
      ∧ (fun σ : ℝ => PrimeHeightCrossFiber ρ.im σ) (1 - ρ.re)
        = PrimeHeightCrossFiber ρ.im (1 - ρ.re) :=
  ⟨rfl, rfl⟩

/-! ## §5' — transport de la donnée méromorphe déjà compilée -/

/-- Au point de base `(γ, β)` d'un vrai zéro situé dans le demi-plan droit, le canal
grammatical premier continué a l'ordre méromorphe `−1`.  Transport direct de
`meromorphicOrderAt_primeGrammarChannelContinuation_zero` : aucune donnée n'est affaiblie. -/
theorem meromorphicOrderAt_primeGrammarChannel_at_fiberPoint
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicOrderAt primeGrammarChannelContinuation
        (primeHeightFiberPoint ρ.im ρ.re)
      = ((-1 : ℤ) : WithTop ℤ) := by
  rw [primeHeightFiberPoint_self]
  exact meromorphicOrderAt_primeGrammarChannelContinuation_zero hρ.1 hre

/-- Même énoncé à l'autre position radiale `1 − β` de LA MÊME fibre, lorsque c'est elle qui
tombe dans le demi-plan droit. -/
theorem meromorphicOrderAt_primeGrammarChannel_at_reflected_fiberPoint
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) (hre : (1 : ℝ) / 2 < 1 - ρ.re) :
    meromorphicOrderAt primeGrammarChannelContinuation
        (primeHeightFiberPoint ρ.im (1 - ρ.re))
      = ((-1 : ℤ) : WithTop ℤ) := by
  have hzero : riemannZeta (primeHeightFiberPoint ρ.im (1 - ρ.re)) = 0 :=
    (primeHeightCrossFiber_reflected_same_height hρ).1
  have hre' : (1 : ℝ) / 2 < (primeHeightFiberPoint ρ.im (1 - ρ.re)).re := by
    rw [primeHeightFiberPoint_re]; exact hre
  exact meromorphicOrderAt_primeGrammarChannelContinuation_zero hzero hre'

/-- **Alternative INCONDITIONNELLE.**  Pour tout vrai zéro, ou bien la position radiale est
exactement `1/2` (les deux points de base de la fibre coïncident), ou bien l'une des deux
positions radiales de la MÊME fibre porte le pôle simple du canal premier.

Ceci ne prouve rien sur `Re ρ` : c'est la trichotomie `<, =, >` mise à la coordonnée
radiale de la fibre. -/
theorem primeHeightCrossFiber_reflected_pair_pole_alternative
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ρ.re = 1 / 2
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint ρ.im ρ.re) = ((-1 : ℤ) : WithTop ℤ)
      ∨ meromorphicOrderAt primeGrammarChannelContinuation
          (primeHeightFiberPoint ρ.im (1 - ρ.re)) = ((-1 : ℤ) : WithTop ℤ) := by
  rcases lt_trichotomy ρ.re (1 / 2) with h | h | h
  · exact Or.inr (Or.inr
      (meromorphicOrderAt_primeGrammarChannel_at_reflected_fiberPoint hρ (by linarith)))
  · exact Or.inl h
  · exact Or.inr (Or.inl (meromorphicOrderAt_primeGrammarChannel_at_fiberPoint hρ h))

/-! ## §7' — l'action de dilatation harmonique sur les coordonnées de la fibre -/

/-- **§10 du cahier des charges.**  L'action de dilatation harmonique DÉJÀ COMPILÉE
(`towerMode_floor_eq_base_dilation`, Round 26-CX) s'exprime directement sur les deux
coordonnées `(β, γ)` du point de base de la fibre : l'étage `m` agit exactement comme la
dilatation `u ↦ u / m`.

Aucune conjecture nouvelle, aucune dimension radiale supplémentaire : restatement exact
sur les coordonnées de `PrimeHeightCrossFiber`, conforme aux résultats négatifs
Round26CZ/DG. -/
theorem primeHeightFiberPoint_tower_floor_eq_base_dilation
    (γ σ A phi : ℝ) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    towerMode A (primeHeightFiberPoint γ σ).re (primeHeightFiberPoint γ σ).im phi m u
      = towerMode A (primeHeightFiberPoint γ σ).re (primeHeightFiberPoint γ σ).im phi 1 (u / m) :=
  towerMode_floor_eq_base_dilation A _ _ phi hm u

/-! ## §12 — non-équivalence terminale : l'objet existe sans aucune hypothèse -/

/-- L'objet est construisible pour tous `γ σ : ℝ`, sans hypothèse. -/
example (γ σ : ℝ) : ℂ := PrimeHeightCrossFiber γ σ

/-- Témoin explicite d'existence inconditionnelle. -/
theorem primeHeightCrossFiber_exists_unconditionally :
    ∀ γ σ : ℝ, ∃ z : ℂ, PrimeHeightCrossFiber γ σ = z :=
  fun γ σ => ⟨PrimeHeightCrossFiber γ σ, rfl⟩

end RhGap

#check RhGap.primeHeightFiberPoint
#check RhGap.primeGrammarSectorVector
#check RhGap.PrimeHeightCrossFiber
#check RhGap.primeHeightCrossFiber_eq_crossComponent
#check RhGap.primeHeightCrossFiber_eq_sector_sum
#check RhGap.sectorGlobalCoord_primeGrammarSectorVector
#check RhGap.primeGrammarChannelContinuation_eq_diagonal_add_crossFiber
#check RhGap.crossFiber_coefficient_eq_grammarCrossV2
#check RhGap.primeHeightCrossFiber_eq_tsum
#check RhGap.crossFiber_signature_not_coboundary
#check RhGap.primeHeightCrossFiber_at_trueZero
#check RhGap.primeHeightCrossFiber_reflected_same_height
#check RhGap.trueZero_gives_reflected_pair_in_same_primeHeightCrossFiber
#check RhGap.meromorphicOrderAt_primeGrammarChannel_at_fiberPoint
#check RhGap.meromorphicOrderAt_primeGrammarChannel_at_reflected_fiberPoint
#check RhGap.primeHeightCrossFiber_reflected_pair_pole_alternative
#check RhGap.primeHeightFiberPoint_tower_floor_eq_base_dilation

#print axioms RhGap.primeHeightCrossFiber_eq_sector_sum
#print axioms RhGap.sectorGlobalCoord_primeGrammarSectorVector
#print axioms RhGap.primeGrammarChannelContinuation_eq_diagonal_add_crossFiber
#print axioms RhGap.crossFiber_coefficient_eq_grammarCrossV2
#print axioms RhGap.primeHeightCrossFiber_eq_tsum
#print axioms RhGap.crossFiber_signature_not_coboundary
#print axioms RhGap.primeHeightCrossFiber_at_trueZero
#print axioms RhGap.primeHeightCrossFiber_reflected_same_height
#print axioms RhGap.trueZero_gives_reflected_pair_in_same_primeHeightCrossFiber
#print axioms RhGap.meromorphicOrderAt_primeGrammarChannel_at_fiberPoint
#print axioms RhGap.meromorphicOrderAt_primeGrammarChannel_at_reflected_fiberPoint
#print axioms RhGap.primeHeightCrossFiber_reflected_pair_pole_alternative
#print axioms RhGap.primeHeightFiberPoint_tower_floor_eq_base_dilation
#print axioms RhGap.primeHeightCrossFiber_exists_unconditionally
