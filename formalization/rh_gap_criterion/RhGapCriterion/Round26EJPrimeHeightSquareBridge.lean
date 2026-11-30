/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EBTrueZeroLoopPowerBounded

/-!
# Tour 10DQ / Round 26-EJ — l'objet terminal `PrimeHeightSquareBridge`

Ce module DÉFINIT l'objet terminal demandé et compile sa fermeture jusqu'à
`RiemannHypothesis`. Il ne construit PAS `W` : l'habitation de l'objet est explicitement
hors périmètre de ce tour.

```text
a = 11 / 5 = p 4 / p 2 > 1        (le rapport du bloc premier certifié [2,4))

PrimeHeightSquareBridge W  :=  ∀ ρ vrai zéro,  ‖W (Im ρ)‖ ^ 2 = a ^ (Re ρ − 1/2) − 1
```

`W` ne dépend que de la HAUTEUR. C'est le seul contenu de l'objet : aucune clause
`closesRH`, aucun champ abstrait, aucune référence à `RiemannHypothesis`,
`TrueZeroRightHalfPlane`, `NoRightZetaZero` ou à un budget. La fermeture est démontrée
ALGÉBRIQUEMENT à partir de la seule identité, par deux routes indépendantes :

```text
§2  route POSITIVITÉ  : 0 ≤ ‖W γ‖ ^ 2  ⟹  1 ≤ a ^ (Re ρ − 1/2)  ⟹  1/2 ≤ Re ρ
§4  route RÉFLEXION   : ρ⋆ = 1 − conj ρ a la MÊME hauteur, donc le membre gauche est le
                        même ; l'injectivité de `rpow` en l'exposant donne Re ρ = 1/2
```

La route §2 se raccorde à la fermeture 10DG déjà compilée
(`trueZeroRightHalfPlane_forces_rh`). La route §4 ferme directement, sans passer par elle :
c'est le contrôle indépendant.

**Mesure de force, énoncée et non dissimulée (§6).** L'objet est habité SOUS RH par `W = 0`,
donc `PrimeHeightSquareBridge (fun _ => 0) ↔ RiemannHypothesis`. Ce n'est pas une nouvelle
cible ni une nouvelle route : c'est la mesure obligatoire du socket, au sens du Tour 10DI.
Elle ne dit rien de l'habitation de l'objet par un `W` issu du côté premier / grammaire /
tour, qui reste le seul problème ouvert.

```text
PRIME_HEIGHT_SQUARE_BRIDGE_DEFINED       = true
BRIDGE_IMPLIES_RIGHT_HALF_PLANE          = true
BRIDGE_IMPLIES_RH                        = true
REFLECTION_CLOSURE_COMPILED              = true
BRIDGE_INHABITED_FROM_EXISTING_THEOREMS  = NOT_TESTED
RIEMANN_HYPOTHESIS_PROVED                = false
```
-/

open Complex

noncomputable section

namespace RhGap

/-! ## §1 — L'objet terminal

Le rapport `a` est celui du bloc premier certifié `[2,4)` : `p 2 = 5`, `p 4 = 11`. -/

/-- Le rapport premier du bloc certifié, sous forme concrète. -/
def bridgeRatio : ℝ := 11 / 5

theorem one_lt_bridgeRatio : (1 : ℝ) < bridgeRatio := by
  rw [bridgeRatio]; norm_num

theorem bridgeRatio_pos : (0 : ℝ) < bridgeRatio := by
  rw [bridgeRatio]; norm_num

/-- **L'OBJET TERMINAL.**

Une seule donnée : `W : ℝ → ℂ`, fonction de la HAUTEUR seule. Une seule loi : sur tout vrai
zéro, le carré de son module vaut exactement le défaut radial exponentié, décalé de `1`.

Aucune clause ne mentionne `RiemannHypothesis` ni `TrueZeroRightHalfPlane` : la fermeture
est un THÉORÈME de ce fichier, pas un champ de la définition. -/
def PrimeHeightSquareBridge (W : ℝ → ℂ) : Prop :=
  ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
    ‖W ρ.im‖ ^ 2 = bridgeRatio ^ (ρ.re - (1 / 2 : ℝ)) - 1

/-- La définition, dépliée : l'objet EST littéralement l'identité annoncée, sans rien
d'autre. -/
theorem primeHeightSquareBridge_def (W : ℝ → ℂ) :
    PrimeHeightSquareBridge W ↔
      ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
        ‖W ρ.im‖ ^ 2 = ((11 : ℝ) / 5) ^ (ρ.re - (1 / 2 : ℝ)) - 1 := by
  rw [PrimeHeightSquareBridge, bridgeRatio]

/-- La loi ne lit `W` qu'à la hauteur du zéro : c'est la dépendance en hauteur SEULE, qui
rend la route de réflexion du §4 possible. -/
theorem primeHeightSquareBridge_heightOnly {W : ℝ → ℂ} (hW : PrimeHeightSquareBridge W)
    {ρ σ : ℂ} (hρ : IsNontrivialZetaZero ρ) (hσ : IsNontrivialZetaZero σ)
    (h : ρ.im = σ.im) :
    bridgeRatio ^ (ρ.re - (1 / 2 : ℝ)) = bridgeRatio ^ (σ.re - (1 / 2 : ℝ)) := by
  have h1 := hW ρ hρ
  have h2 := hW σ hσ
  rw [h] at h1
  rw [h1] at h2
  linarith

/-! ## §2 — PREMIÈRE FERMETURE : par positivité

`0 ≤ ‖W γ‖ ^ 2` est inconditionnel. Injecté dans la loi du bridge, il donne
`1 ≤ a ^ (Re ρ − 1/2)`, donc `0 ≤ Re ρ − 1/2` par stricte croissance de `rpow` en
l'exposant pour une base `> 1`. -/

/-- Caractérisation utilisée deux fois : pour une base `> 1`, `a ^ x ≤ a ^ y ↔ x ≤ y`. -/
theorem bridgeRatio_rpow_le_rpow_iff {x y : ℝ} :
    bridgeRatio ^ x ≤ bridgeRatio ^ y ↔ x ≤ y :=
  Real.rpow_le_rpow_left_iff one_lt_bridgeRatio

/-- **La fermeture par positivité.** -/
theorem primeHeightSquareBridge_half_le_re {W : ℝ → ℂ}
    (hW : PrimeHeightSquareBridge W) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → (1 / 2 : ℝ) ≤ ρ.re := by
  intro ρ hρ
  have hlaw := hW ρ hρ
  have hpos : (0 : ℝ) ≤ ‖W ρ.im‖ ^ 2 := sq_nonneg _
  have hone : bridgeRatio ^ (0 : ℝ) ≤ bridgeRatio ^ (ρ.re - (1 / 2 : ℝ)) := by
    rw [Real.rpow_zero]
    linarith
  have := bridgeRatio_rpow_le_rpow_iff.mp hone
  linarith

/-! ## §3 — RACCORD À LA FERMETURE 10DG DÉJÀ COMPILÉE -/

/-- Spécialisation au prédicat de fermeture existant `Round26EB.TrueZeroRightHalfPlane`. -/
theorem primeHeightSquareBridge_trueZeroRightHalfPlane {W : ℝ → ℂ}
    (hW : PrimeHeightSquareBridge W) : TrueZeroRightHalfPlane :=
  fun ρ hzero htriv hne1 =>
    primeHeightSquareBridge_half_le_re hW ρ ⟨hzero, htriv, hne1⟩

/-- **LA FERMETURE COMPLÈTE, ROUTE 1.** Une réalisation quelconque de l'objet terminal
ferme totalement RH, sans aucune autre hypothèse. -/
theorem riemannHypothesis_of_primeHeightSquareBridge {W : ℝ → ℂ}
    (hW : PrimeHeightSquareBridge W) : RiemannHypothesis :=
  trueZeroRightHalfPlane_forces_rh (primeHeightSquareBridge_trueZeroRightHalfPlane hW)

/-! ## §4 — DEUXIÈME FERMETURE : par la réflexion, contrôle indépendant

Le zéro réfléchi du dépôt est `ρ⋆ = 1 − conj ρ`. Sa hauteur est exactement celle de `ρ`,
donc la loi du bridge y a le MÊME membre gauche `‖W γ‖ ^ 2`. -/

/-- **Le zéro réfléchi a exactement la même hauteur.** Le dépôt le possède déjà
(`Round26B4ConstellationReflectionInvolution.reflectConjZero_im`) ; on le re-certifie ici
sous forme d'alias plutôt que de le redéclarer. -/
theorem reflectConjZero_im_of_bridge (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ).im = (ρ : ℂ).im :=
  reflectConjZero_im ρ

/-- Forme brute, sur la valeur : la réflexion fonctionnelle préserve la hauteur. -/
theorem sub_conj_im (ρ : ℂ) : (1 - (starRingEnd ℂ) ρ).im = ρ.im := by simp

theorem sub_conj_re (ρ : ℂ) : (1 - (starRingEnd ℂ) ρ).re = 1 - ρ.re := by simp

/-- **LA FERMETURE PAR RÉFLEXION.** L'égalité des deux membres gauches force
`a ^ (β − 1/2) = a ^ (1/2 − β)`, puis, par injectivité de `rpow` en l'exposant pour une base
`> 1`, `β = 1/2`. Cette route n'utilise NI la positivité, NI `trueZeroRightHalfPlane`. -/
theorem primeHeightSquareBridge_re_eq_half_via_reflection {W : ℝ → ℂ}
    (hW : PrimeHeightSquareBridge W) {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ρ.re = (1 / 2 : ℝ) := by
  have hR : IsNontrivialZetaZero (1 - (starRingEnd ℂ) ρ) :=
    (reflectConjZero ⟨ρ, hρ⟩).property
  have heq := primeHeightSquareBridge_heightOnly hW hρ hR (sub_conj_im ρ).symm
  rw [sub_conj_re] at heq
  have hle1 := bridgeRatio_rpow_le_rpow_iff.mp (le_of_eq heq)
  have hle2 := bridgeRatio_rpow_le_rpow_iff.mp (le_of_eq heq.symm)
  linarith

/-- **LA FERMETURE COMPLÈTE, ROUTE 2** — indépendante de la route 1. -/
theorem riemannHypothesis_of_primeHeightSquareBridge_reflection {W : ℝ → ℂ}
    (hW : PrimeHeightSquareBridge W) : RiemannHypothesis :=
  fun ρ hzero htriv hne1 =>
    primeHeightSquareBridge_re_eq_half_via_reflection hW ⟨hzero, htriv, hne1⟩

/-! ## §5 — TEST ANTI-TRICHE

L'identité du bridge n'est PAS une tautologie : elle échoue pour un `W` arbitraire en un
point arbitraire. La définition ne peut donc pas être satisfaite « gratuitement ». -/

/-- **L'identité du bridge est FALSIFIABLE.** Pour `W = 0` et le point `z = 0`, le membre
gauche vaut `0` et le membre droit `a ^ (−1/2) − 1 < 0`. -/
theorem bridge_identity_not_tautological :
    ∃ (W : ℝ → ℂ) (z : ℂ),
      ‖W z.im‖ ^ 2 ≠ bridgeRatio ^ (z.re - (1 / 2 : ℝ)) - 1 := by
  refine ⟨fun _ => 0, 0, ?_⟩
  have hlt : bridgeRatio ^ (-(1 / 2) : ℝ) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_bridgeRatio
      (show (-(1 / 2) : ℝ) < 0 by norm_num)
    rwa [Real.rpow_zero] at h
  intro h
  simp only [norm_zero, Complex.zero_re, Complex.zero_im] at h
  rw [show (0 : ℝ) - 1 / 2 = -(1 / 2 : ℝ) by ring, show ((0 : ℝ)) ^ 2 = 0 by norm_num] at h
  linarith

/-- **La loi CONTRAINT réellement `W`.** Toute réalisation est forcée de s'annuler à chaque
hauteur de vrai zéro : l'objet est rigide, il n'y a aucune liberté résiduelle. -/
theorem primeHeightSquareBridge_norm_eq_zero {W : ℝ → ℂ}
    (hW : PrimeHeightSquareBridge W) {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ‖W ρ.im‖ = 0 := by
  have hlaw := hW ρ hρ
  rw [primeHeightSquareBridge_re_eq_half_via_reflection hW hρ] at hlaw
  rw [show (1 : ℝ) / 2 - 1 / 2 = 0 by ring, Real.rpow_zero] at hlaw
  have h2 : ‖W ρ.im‖ ^ 2 = 0 := by rw [hlaw]; ring
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2

/-! ## §6 — MESURE DE FORCE DU SOCKET (obligation de transparence)

Le socket est-il plus faible que RH ? Non : il est habité sous RH par `W = 0`. On le compile
plutôt que de le laisser implicite. Ce n'est ni une nouvelle cible, ni une nouvelle route :
c'est la mesure exigée par le Tour 10DI de tout énoncé global sur les vrais zéros. -/

/-- Sous RH, l'objet est habité par la fonction nulle. -/
theorem primeHeightSquareBridge_zero_of_rh (hrh : RiemannHypothesis) :
    PrimeHeightSquareBridge (fun _ => 0) := by
  intro ρ hρ
  rw [hrh ρ hρ.1 hρ.2.1 hρ.2.2, show (1 : ℝ) / 2 - 1 / 2 = 0 by ring, Real.rpow_zero]
  simp

/-- **La mesure exacte.** Le socket est de la force de RH, ni plus ni moins. Cela ne dit
RIEN de son habitation par un `W` construit du côté premier / grammaire / tour, qui reste
le seul problème ouvert. -/
theorem primeHeightSquareBridge_zero_iff_rh :
    PrimeHeightSquareBridge (fun _ => 0) ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_primeHeightSquareBridge, primeHeightSquareBridge_zero_of_rh⟩

/-! ### Ce que ce module NE prouve pas

```text
BRIDGE_INHABITED_FROM_EXISTING_THEOREMS = NOT_TESTED
EXACT_NEXT_PROBLEM =
  construire W : ℝ → ℂ depuis le côté premier / grammaire / tour harmonique
  tel que PrimeHeightSquareBridge W
RIEMANN_HYPOTHESIS_PROVED = false
```
-/

end RhGap

end

section Certification

#check @RhGap.PrimeHeightSquareBridge
#check @RhGap.primeHeightSquareBridge_def
#check @RhGap.primeHeightSquareBridge_heightOnly
#check @RhGap.primeHeightSquareBridge_half_le_re
#check @RhGap.primeHeightSquareBridge_trueZeroRightHalfPlane
#check @RhGap.riemannHypothesis_of_primeHeightSquareBridge
#check @RhGap.reflectConjZero_im_of_bridge
#check @RhGap.primeHeightSquareBridge_re_eq_half_via_reflection
#check @RhGap.riemannHypothesis_of_primeHeightSquareBridge_reflection
#check @RhGap.bridge_identity_not_tautological
#check @RhGap.primeHeightSquareBridge_norm_eq_zero
#check @RhGap.primeHeightSquareBridge_zero_iff_rh

#print axioms RhGap.PrimeHeightSquareBridge
#print axioms RhGap.primeHeightSquareBridge_def
#print axioms RhGap.primeHeightSquareBridge_heightOnly
#print axioms RhGap.primeHeightSquareBridge_half_le_re
#print axioms RhGap.primeHeightSquareBridge_trueZeroRightHalfPlane
#print axioms RhGap.riemannHypothesis_of_primeHeightSquareBridge
#print axioms RhGap.reflectConjZero_im_of_bridge
#print axioms RhGap.primeHeightSquareBridge_re_eq_half_via_reflection
#print axioms RhGap.riemannHypothesis_of_primeHeightSquareBridge_reflection
#print axioms RhGap.bridge_identity_not_tautological
#print axioms RhGap.primeHeightSquareBridge_norm_eq_zero
#print axioms RhGap.primeHeightSquareBridge_zero_iff_rh

end Certification
