/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EKPrimeHeightCrossFiber
import RhGapCriterion.Round26EDTrueZeroFullRigidityIntegration

/-!
# Tour 10DS / Round 26-EL — le raffinement opératoriel `PrimeHeightCrossOperatorFiber`

Le Tour 10DR (`Round26EKPrimeHeightCrossFiber.lean`) a SOMMÉ les deux secteurs orientés
`τ15` et `τ51` via `sectorCrossCoord`. Ce module les GARDE SÉPARÉS et les promeut en
opérateurs `2 × 2`, afin de tester si la structure `*` de l'algèbre cross première est
réellement transportée par le vrai zéro réfléchi.

## Résultat scientifique du tour

```text
CAS B — la normalité n'est PAS dérivable des soudures actuelles.
```

et ce verdict est lui-même COMPILÉ, pas seulement constaté :

```text
trueZeroReflectedCrossOperator_normal_iff_critical :
  IsStarNormal (TrueZeroReflectedCrossOperator ρ) ↔ ρ.re = 1 / 2

trueZeroReflectedCrossOperator_eq_swap_iff_critical :
  TrueZeroReflectedCrossOperator ρ = PrimeCrossSwapOperator ↔ ρ.re = 1 / 2
```

Autrement dit toute hypothèse de `*`-compatibilité de la forme « `T_ρ` est normal » ou
« `T_ρ = S` » est une REFORMULATION EXACTE de RH au point `ρ` : la poser serait circulaire.
Conformément au cahier des charges, elle n'est donc posée nulle part.

## La flèche exactement manquante

Le couple réfléchi fournit INCONDITIONNELLEMENT le PRODUIT des deux entrées :

```text
trueZeroReflectedCrossOperator_offdiag_product_eq_one :
  T ρ 0 1 * T ρ 1 0 = 1                                   (P^(-d) · P^d = 1)
```

tandis que la `*`-structure exige leur ÉGALITÉ :

```text
trueZeroReflectedCrossOperator_normal_iff_offdiag_eq :
  IsStarNormal (T ρ) ↔ T ρ 0 1 = T ρ 1 0                  (P^(-d) = P^d)
```

La réflexion donne le PRODUIT, l'étoile demande le RAPPORT. Aucune soudure compilée du
dépôt ne franchit cet écart :

```text
FIRST_UNPROVED_ARROW =
  tau15_zero_transport = tau51_zero_transport
  (l'égalité des deux entrées hors-diagonale ; equivalently P^(-d) = P^(+d))
```

## Test anti-triche (§11 du cahier des charges)

La seule relation que le transport réfléchi est connu satisfaire est l'INVOLUTION, et elle
est satisfaite par TOUTE la famille à un paramètre :

```text
radialCrossOperator_sq_eq_one (d : ℝ) : (radialCrossOperator d) ^ 2 = 1
radialCrossOperator_injective                     (la famille ne dégénère pas)
radialCrossOperator_one_sq_eq_one ∧ ¬ IsStarNormal (radialCrossOperator 1)
```

donc :

```text
INVOLUTION_ALONE_FORCES_RH = false
STAR_STRUCTURE_IS_THE_DISCRIMINATING_RIGIDITY = true
```

Aucun nouvel axiome, aucun nouveau socket, aucun prédicat terminal.
`RIEMANN_HYPOTHESIS_PROVED` reste `false`.
-/

open Complex Matrix

noncomputable section

namespace RhGap

/-! ## §1 — la fibre cross ORIENTÉE : on ne somme plus `τ15` et `τ51`

Raffinement direct de `PrimeHeightCrossFiber` (10DR) : les deux directions orientées sont
conservées séparément.  Objet CONCRET (`ℂ × ℂ`), pas un `Prop`, et inconditionnel. -/

/-- **La fibre cross orientée à hauteur fixée.**  `(F₁₅(γ,σ), F₅₁(γ,σ))`. -/
noncomputable def PrimeHeightCrossPairFiber (γ σ : ℝ) : ℂ × ℂ :=
  (primeGrammarSectorVector (primeHeightFiberPoint γ σ) Transform6.tau15,
   primeGrammarSectorVector (primeHeightFiberPoint γ σ) Transform6.tau51)

@[simp] theorem primeHeightCrossPairFiber_fst (γ σ : ℝ) :
    (PrimeHeightCrossPairFiber γ σ).1
      = grammarSectorPrimeDirichlet Transform6.tau15 (primeHeightFiberPoint γ σ) := rfl

@[simp] theorem primeHeightCrossPairFiber_snd (γ σ : ℝ) :
    (PrimeHeightCrossPairFiber γ σ).2
      = grammarSectorPrimeDirichlet Transform6.tau51 (primeHeightFiberPoint γ σ) := rfl

/-- **Raccord exact au Tour 10DR.**  Sommer les deux composantes redonne la fibre cross :
le raffinement est une factorisation, pas un objet concurrent. -/
theorem primeHeightCrossPairFiber_sum_eq_crossFiber (γ σ : ℝ) :
    (PrimeHeightCrossPairFiber γ σ).1 + (PrimeHeightCrossPairFiber γ σ).2
      = PrimeHeightCrossFiber γ σ := rfl

/-! ## §2 — l'opérateur de swap PREMIER, issu de la seule algèbre `τ15 / τ51`

Les deux coefficients hors-diagonale sont LITTÉRALEMENT les deux valeurs orientées de
l'indicateur de croisement `grammarCrossV2` de `ScaleRigidity.lean` — celles-là mêmes que
`cross_not_coboundary` sépare de tout cobord.  Aucun zéro, aucun `ρ`. -/

/-- **L'opérateur de swap grammatical premier.**  Entrées : `grammarCrossV2 1 5` et
`grammarCrossV2 5 1`. -/
noncomputable def PrimeCrossSwapOperator : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, ((grammarCrossV2 1 5 : ℤ) : ℂ); ((grammarCrossV2 5 1 : ℤ) : ℂ), 0]

/-- Forme concrète : les deux transitions orientées valent `1`, donc `S` est le swap. -/
theorem primeCrossSwapOperator_eq : PrimeCrossSwapOperator = !![0, 1; 1, 0] := by
  rw [PrimeCrossSwapOperator]
  norm_num [grammarCrossV2]

theorem primeCrossSwapOperator_sq : PrimeCrossSwapOperator ^ 2 = 1 := by
  rw [primeCrossSwapOperator_eq, pow_two, Matrix.mul_fin_two]
  norm_num
  exact Matrix.one_fin_two.symm

theorem primeCrossSwapOperator_conjTranspose :
    PrimeCrossSwapOperatorᴴ = PrimeCrossSwapOperator := by
  rw [primeCrossSwapOperator_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem primeCrossSwapOperator_isSelfAdjoint : IsSelfAdjoint PrimeCrossSwapOperator :=
  primeCrossSwapOperator_conjTranspose

theorem primeCrossSwapOperator_mul_conjTranspose :
    PrimeCrossSwapOperator * PrimeCrossSwapOperatorᴴ = 1 := by
  rw [primeCrossSwapOperator_conjTranspose, ← pow_two]
  exact primeCrossSwapOperator_sq

theorem primeCrossSwapOperator_conjTranspose_mul :
    PrimeCrossSwapOperatorᴴ * PrimeCrossSwapOperator = 1 := by
  rw [primeCrossSwapOperator_conjTranspose, ← pow_two]
  exact primeCrossSwapOperator_sq

theorem primeCrossSwapOperator_mem_unitary :
    PrimeCrossSwapOperator ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨primeCrossSwapOperator_conjTranspose_mul, primeCrossSwapOperator_mul_conjTranspose⟩

instance primeCrossSwapOperator_isStarNormal : IsStarNormal PrimeCrossSwapOperator :=
  ⟨by
    rw [Commute, SemiconjBy]
    change PrimeCrossSwapOperatorᴴ * PrimeCrossSwapOperator
      = PrimeCrossSwapOperator * PrimeCrossSwapOperatorᴴ
    rw [primeCrossSwapOperator_conjTranspose_mul, primeCrossSwapOperator_mul_conjTranspose]⟩

/-! ## §3 — le rapport du bloc premier certifié `[2,4)` -/

/-- Le rapport du bloc premier certifié : `p 4 / p 2 = 11 / 5`. -/
noncomputable def crossBlockRatio : ℝ := (p 4 : ℝ) / (p 2 : ℝ)

theorem crossBlockRatio_eq : crossBlockRatio = 11 / 5 := by
  rw [crossBlockRatio, p_two, p_four]
  norm_num

theorem one_lt_crossBlockRatio : (1 : ℝ) < crossBlockRatio := by
  rw [crossBlockRatio_eq]; norm_num

theorem crossBlockRatio_pos : (0 : ℝ) < crossBlockRatio :=
  lt_trans zero_lt_one one_lt_crossBlockRatio

theorem crossBlockRatio_rpow_le_rpow_iff {x y : ℝ} :
    crossBlockRatio ^ x ≤ crossBlockRatio ^ y ↔ x ≤ y :=
  Real.rpow_le_rpow_left_iff one_lt_crossBlockRatio

theorem crossBlockRatio_rpow_inj {x y : ℝ} (h : crossBlockRatio ^ x = crossBlockRatio ^ y) :
    x = y :=
  le_antisymm (crossBlockRatio_rpow_le_rpow_iff.mp h.le)
    (crossBlockRatio_rpow_le_rpow_iff.mp h.ge)

theorem crossBlockRatio_rpow_pos (x : ℝ) : (0 : ℝ) < crossBlockRatio ^ x :=
  Real.rpow_pos_of_pos crossBlockRatio_pos x

theorem crossBlockRatio_rpow_neg_mul_self (d : ℝ) :
    crossBlockRatio ^ (-d) * crossBlockRatio ^ d = 1 := by
  rw [← Real.rpow_add crossBlockRatio_pos, neg_add_cancel, Real.rpow_zero]

/-! ## §4 — l'opérateur radial pur : algèbre, aucun zéro

`T_d = !![0, P^(-d); P^d, 0]`. -/

/-- **L'opérateur cross radial.**  Objet purement algébrique, défini pour tout `d : ℝ`. -/
noncomputable def radialCrossOperator (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, ((crossBlockRatio ^ (-d) : ℝ) : ℂ); ((crossBlockRatio ^ d : ℝ) : ℂ), 0]

/-- À défaut nul, l'opérateur radial EST le swap premier. -/
theorem radialCrossOperator_zero : radialCrossOperator 0 = PrimeCrossSwapOperator := by
  rw [radialCrossOperator, primeCrossSwapOperator_eq]
  norm_num

@[simp] theorem radialCrossOperator_apply_zero_one (d : ℝ) :
    radialCrossOperator d 0 1 = ((crossBlockRatio ^ (-d) : ℝ) : ℂ) := by
  simp [radialCrossOperator]

@[simp] theorem radialCrossOperator_apply_one_zero (d : ℝ) :
    radialCrossOperator d 1 0 = ((crossBlockRatio ^ d : ℝ) : ℂ) := by
  simp [radialCrossOperator]

/-- **§5 du cahier des charges — l'involution, pour TOUT `d`.**  Elle ne distingue rien. -/
theorem radialCrossOperator_sq_eq_one (d : ℝ) : (radialCrossOperator d) ^ 2 = 1 := by
  have hprod : crossBlockRatio ^ (-d) * crossBlockRatio ^ d = 1 :=
    crossBlockRatio_rpow_neg_mul_self d
  have hprod' : crossBlockRatio ^ d * crossBlockRatio ^ (-d) = 1 := by
    rw [mul_comm]; exact hprod
  rw [radialCrossOperator, pow_two, Matrix.mul_fin_two]
  rw [show ((crossBlockRatio ^ (-d) : ℝ) : ℂ) * ((crossBlockRatio ^ d : ℝ) : ℂ) = 1 by
    rw [← Complex.ofReal_mul, hprod]; norm_num]
  rw [show ((crossBlockRatio ^ d : ℝ) : ℂ) * ((crossBlockRatio ^ (-d) : ℝ) : ℂ) = 1 by
    rw [← Complex.ofReal_mul, hprod']; norm_num]
  norm_num
  exact Matrix.one_fin_two.symm

/-- **§6 du cahier des charges — l'adjoint.**  Les entrées sont réelles positives, donc
l'adjoint est la transposée : `T_d† = !![0, P^d; P^(-d), 0]`. -/
theorem radialCrossOperator_conjTranspose (d : ℝ) :
    (radialCrossOperator d)ᴴ
      = !![0, ((crossBlockRatio ^ d : ℝ) : ℂ); ((crossBlockRatio ^ (-d) : ℝ) : ℂ), 0] := by
  rw [radialCrossOperator]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `T_d T_d† = diag(P^(-2d), P^(2d))`. -/
theorem radialCrossOperator_mul_conjTranspose (d : ℝ) :
    radialCrossOperator d * (radialCrossOperator d)ᴴ
      = !![((crossBlockRatio ^ (-(2 * d)) : ℝ) : ℂ), 0;
           0, ((crossBlockRatio ^ (2 * d) : ℝ) : ℂ)] := by
  have h1 : crossBlockRatio ^ (-d) * crossBlockRatio ^ (-d)
      = crossBlockRatio ^ (-(2 * d)) := by
    rw [← Real.rpow_add crossBlockRatio_pos]; ring_nf
  have h2 : crossBlockRatio ^ d * crossBlockRatio ^ d = crossBlockRatio ^ (2 * d) := by
    rw [← Real.rpow_add crossBlockRatio_pos]; ring_nf
  rw [radialCrossOperator_conjTranspose, radialCrossOperator, Matrix.mul_fin_two]
  norm_num
  constructor
  · rw [← Complex.ofReal_mul, h1]
  · rw [← Complex.ofReal_mul, h2]

/-- `T_d† T_d = diag(P^(2d), P^(-2d))` — l'ordre est INVERSÉ par rapport au précédent. -/
theorem radialCrossOperator_conjTranspose_mul (d : ℝ) :
    (radialCrossOperator d)ᴴ * radialCrossOperator d
      = !![((crossBlockRatio ^ (2 * d) : ℝ) : ℂ), 0;
           0, ((crossBlockRatio ^ (-(2 * d)) : ℝ) : ℂ)] := by
  have h1 : crossBlockRatio ^ d * crossBlockRatio ^ d = crossBlockRatio ^ (2 * d) := by
    rw [← Real.rpow_add crossBlockRatio_pos]; ring_nf
  have h2 : crossBlockRatio ^ (-d) * crossBlockRatio ^ (-d)
      = crossBlockRatio ^ (-(2 * d)) := by
    rw [← Real.rpow_add crossBlockRatio_pos]; ring_nf
  rw [radialCrossOperator_conjTranspose, radialCrossOperator, Matrix.mul_fin_two]
  norm_num
  constructor
  · rw [← Complex.ofReal_mul, h1]
  · rw [← Complex.ofReal_mul, h2]

/-! ## §5 — le théorème algébrique terminal : normalité ⟺ défaut nul -/

/-- **§7 du cahier des charges — CIBLE PRINCIPALE.**  Sans aucun zéro, sans RH :
`T_d` est normal si et seulement si `d = 0`. -/
theorem radialCrossOperator_normal_iff_zero_defect (d : ℝ) :
    IsStarNormal (radialCrossOperator d) ↔ d = 0 := by
  constructor
  · intro h
    have hcomm : (radialCrossOperator d)ᴴ * radialCrossOperator d
        = radialCrossOperator d * (radialCrossOperator d)ᴴ := h.star_comm_self
    rw [radialCrossOperator_conjTranspose_mul, radialCrossOperator_mul_conjTranspose] at hcomm
    have hentry := congrFun (congrFun hcomm 0) 0
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      ofReal_inj] at hentry
    have hreal : crossBlockRatio ^ (2 * d) = crossBlockRatio ^ (-(2 * d)) := by
      exact_mod_cast hentry
    have := crossBlockRatio_rpow_inj hreal
    linarith
  · intro h
    subst h
    rw [radialCrossOperator_zero]
    exact primeCrossSwapOperator_isStarNormal

/-- Variante auto-adjointe : `T_d† = T_d` ⟺ `d = 0`. -/
theorem radialCrossOperator_selfAdjoint_iff_zero_defect (d : ℝ) :
    IsSelfAdjoint (radialCrossOperator d) ↔ d = 0 := by
  constructor
  · intro h
    have hH : (radialCrossOperator d)ᴴ = radialCrossOperator d := h
    have hentry := congrFun (congrFun hH 0) 1
    rw [radialCrossOperator_conjTranspose] at hentry
    simp only [Fin.isValue, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
      radialCrossOperator_apply_zero_one, ofReal_inj] at hentry
    have hreal : crossBlockRatio ^ d = crossBlockRatio ^ (-d) := by exact_mod_cast hentry
    have := crossBlockRatio_rpow_inj hreal
    linarith
  · intro h
    subst h
    rw [radialCrossOperator_zero]
    exact primeCrossSwapOperator_isSelfAdjoint

/-- Variante unitaire : `T_d ∈ U(2)` ⟺ `d = 0`. -/
theorem radialCrossOperator_unitary_iff_zero_defect (d : ℝ) :
    radialCrossOperator d ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ↔ d = 0 := by
  constructor
  · intro h
    have h1 : star (radialCrossOperator d) * radialCrossOperator d = 1 := h.1
    have h2 : radialCrossOperator d * star (radialCrossOperator d) = 1 := h.2
    have hcomm : (radialCrossOperator d)ᴴ * radialCrossOperator d
        = radialCrossOperator d * (radialCrossOperator d)ᴴ := by
      rw [← Matrix.star_eq_conjTranspose, h1, h2]
    exact (radialCrossOperator_normal_iff_zero_defect d).mp ⟨hcomm⟩
  · intro h
    subst h
    rw [radialCrossOperator_zero]
    exact primeCrossSwapOperator_mem_unitary

/-- La famille radiale ne dégénère pas : `d ↦ T_d` est injective.  Elle contient donc une
infinité d'involutions distinctes, dont une seule est normale. -/
theorem radialCrossOperator_injective : Function.Injective radialCrossOperator := by
  intro d d' h
  have hentry := congrFun (congrFun h 1) 0
  simp only [radialCrossOperator_apply_one_zero] at hentry
  have hreal : crossBlockRatio ^ d = crossBlockRatio ^ d' := by exact_mod_cast hentry
  exact crossBlockRatio_rpow_inj hreal

/-! ### §11 du cahier des charges — TEST ANTI-TRICHE

L'involution est vraie pour un `d ≠ 0`, donc elle ne peut pas fermer RH. -/

theorem radialCrossOperator_one_sq_eq_one : (radialCrossOperator 1) ^ 2 = 1 :=
  radialCrossOperator_sq_eq_one 1

theorem radialCrossOperator_one_not_normal : ¬ IsStarNormal (radialCrossOperator 1) := by
  intro h
  have := (radialCrossOperator_normal_iff_zero_defect 1).mp h
  norm_num at this

/-- **`INVOLUTION_ALONE_FORCES_RH = false`, compilé.**  Il existe un défaut non nul dont
l'opérateur satisfait TOUTES les relations d'involution du swap premier tout en n'étant ni
normal, ni égal au swap. -/
theorem involution_alone_does_not_force_zero_defect :
    ∃ d : ℝ, d ≠ 0 ∧ (radialCrossOperator d) ^ 2 = 1
      ∧ ¬ IsStarNormal (radialCrossOperator d)
      ∧ radialCrossOperator d ≠ PrimeCrossSwapOperator := by
  refine ⟨1, one_ne_zero, radialCrossOperator_one_sq_eq_one,
    radialCrossOperator_one_not_normal, ?_⟩
  intro h
  rw [← radialCrossOperator_zero] at h
  exact one_ne_zero (radialCrossOperator_injective h)

/-! ## §6 — le VRAI opérateur réfléchi, construit sur les transports déjà compilés -/

/-- La phase commune de hauteur : elle ne dépend QUE de `γ`, donc — par
`Round26EK.reflected_same_height` — elle est LA MÊME pour `ρ` et pour `ρ⋆`.  Son retrait
est canonique, pas un choix. -/
noncomputable def crossHeightPhase (γ : ℝ) : ℂ :=
  Complex.exp (-(γ * Real.log crossBlockRatio) * Complex.I)

theorem crossHeightPhase_ne_zero (γ : ℝ) : crossHeightPhase γ ≠ 0 :=
  Complex.exp_ne_zero _

/-- **Le transport cross réfléchi brut.**  Une direction transporte `ρ`, l'autre transporte
son réfléchi `ρ⋆ = 1 − conj ρ`.  Aucune propriété de `Re ρ` n'est utilisée. -/
noncomputable def TrueZeroReflectedCrossTransport (ρ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, towerCharacter crossBlockRatio ρ;
     towerCharacter crossBlockRatio (1 - (starRingEnd ℂ) ρ), 0]

/-- **L'OPÉRATEUR DU TOUR.**  Le transport réfléchi, débarrassé de la phase commune de
hauteur.  `d` n'apparaît PAS dans la définition : sa forme radiale est un théorème. -/
noncomputable def TrueZeroReflectedCrossOperator (ρ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (crossHeightPhase ρ.im)⁻¹ • TrueZeroReflectedCrossTransport ρ

/-- **Soudure aux objets déjà compilés (Round26ED).**  Les deux directions de l'opérateur
sont EXACTEMENT les quotients de retour du vrai zéro et de son réfléchi, sur le bloc premier
certifié `[2,4)`. -/
theorem trueZeroReflectedCrossTransport_entries_eq_returnTransport
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    TrueZeroReflectedCrossTransport (ρ : ℂ) 0 1 = trueZeroReturnTransport 2 4 ρ
      ∧ TrueZeroReflectedCrossTransport (ρ : ℂ) 1 0
          = trueZeroReturnTransport 2 4 (reflectConjZero ρ) := by
  constructor
  · rw [TrueZeroReflectedCrossTransport, trueZeroReturnTransport_eq, crossBlockRatio]
    simp
  · rw [TrueZeroReflectedCrossTransport, trueZeroReturnTransport_eq, crossBlockRatio,
      reflectConjZero_coe]
    simp

/-- Le module du caractère de tour au zéro réfléchi : l'exposant change de signe.  C'est le
SEUL apport de la réflexion, et il est exact. -/
theorem towerCharacter_reflected_eq (ρ : ℂ) :
    towerCharacter crossBlockRatio (1 - (starRingEnd ℂ) ρ)
      = ((crossBlockRatio ^ (ρ.re - 1 / 2) : ℝ) : ℂ) * crossHeightPhase ρ.im := by
  rw [towerCharacter_eq_modulus_mul_phase crossBlockRatio_pos, crossHeightPhase]
  congr 2
  · congr 1
    rw [show (1 - (starRingEnd ℂ) ρ).re = 1 - ρ.re by simp]
    ring
  · rw [show (1 - (starRingEnd ℂ) ρ).im = ρ.im by simp]

theorem towerCharacter_self_eq (ρ : ℂ) :
    towerCharacter crossBlockRatio ρ
      = ((crossBlockRatio ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ) * crossHeightPhase ρ.im := by
  rw [towerCharacter_eq_modulus_mul_phase crossBlockRatio_pos, crossHeightPhase]

/-- **§4 du cahier des charges — LA FORME RADIALE, comme THÉORÈME.**

Après retrait de la phase commune de hauteur (légitime : `ρ` et `ρ⋆` ont la MÊME hauteur),
l'opérateur du vrai zéro réfléchi est exactement

```text
T_ρ = !![0, P^(-d); P^d, 0]        avec   d = Re ρ − 1/2,  P = 11/5.
```
-/
theorem trueZeroReflectedCrossOperator_eq_radial_matrix (ρ : ℂ) :
    TrueZeroReflectedCrossOperator ρ = radialCrossOperator (ρ.re - 1 / 2) := by
  have hphase : crossHeightPhase ρ.im ≠ 0 := crossHeightPhase_ne_zero ρ.im
  rw [TrueZeroReflectedCrossOperator, TrueZeroReflectedCrossTransport,
    towerCharacter_self_eq, towerCharacter_reflected_eq, radialCrossOperator]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply] <;>
    field_simp

/-- Forme concrète avec `P = 11/5` explicite. -/
theorem trueZeroReflectedCrossOperator_eq_radial_matrix_concrete (ρ : ℂ) :
    TrueZeroReflectedCrossOperator ρ
      = !![0, ((((11 : ℝ) / 5) ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ);
           ((((11 : ℝ) / 5) ^ (ρ.re - 1 / 2) : ℝ) : ℂ), 0] := by
  rw [trueZeroReflectedCrossOperator_eq_radial_matrix, radialCrossOperator, crossBlockRatio_eq]

/-! ## §7 — involution, adjoint, et la fermeture ponctuelle -/

/-- **§5 du cahier des charges.**  `T_ρ² = I` pour TOUT `ρ`, sans aucune hypothèse : la
seule involution ne ferme donc rien. -/
theorem trueZeroReflectedCrossOperator_sq_eq_one (ρ : ℂ) :
    (TrueZeroReflectedCrossOperator ρ) ^ 2 = 1 := by
  rw [trueZeroReflectedCrossOperator_eq_radial_matrix]
  exact radialCrossOperator_sq_eq_one _

theorem trueZeroReflectedCrossOperator_conjTranspose (ρ : ℂ) :
    (TrueZeroReflectedCrossOperator ρ)ᴴ
      = !![0, ((crossBlockRatio ^ (ρ.re - 1 / 2) : ℝ) : ℂ);
           ((crossBlockRatio ^ (-(ρ.re - 1 / 2)) : ℝ) : ℂ), 0] := by
  rw [trueZeroReflectedCrossOperator_eq_radial_matrix]
  exact radialCrossOperator_conjTranspose _

theorem trueZeroReflectedCrossOperator_mul_conjTranspose (ρ : ℂ) :
    TrueZeroReflectedCrossOperator ρ * (TrueZeroReflectedCrossOperator ρ)ᴴ
      = !![((crossBlockRatio ^ (-(2 * (ρ.re - 1 / 2))) : ℝ) : ℂ), 0;
           0, ((crossBlockRatio ^ (2 * (ρ.re - 1 / 2)) : ℝ) : ℂ)] := by
  rw [trueZeroReflectedCrossOperator_eq_radial_matrix]
  exact radialCrossOperator_mul_conjTranspose _

theorem trueZeroReflectedCrossOperator_conjTranspose_mul (ρ : ℂ) :
    (TrueZeroReflectedCrossOperator ρ)ᴴ * TrueZeroReflectedCrossOperator ρ
      = !![((crossBlockRatio ^ (2 * (ρ.re - 1 / 2)) : ℝ) : ℂ), 0;
           0, ((crossBlockRatio ^ (-(2 * (ρ.re - 1 / 2))) : ℝ) : ℂ)] := by
  rw [trueZeroReflectedCrossOperator_eq_radial_matrix]
  exact radialCrossOperator_conjTranspose_mul _

/-- **§8 du cahier des charges — LA FERMETURE PONCTUELLE.**  La normalité seule force
`Re ρ = 1/2`, sans aucune autre hypothèse et sans même utiliser la zerohood. -/
theorem trueZeroReflectedCrossOperator_normal_iff_critical (ρ : ℂ) :
    IsStarNormal (TrueZeroReflectedCrossOperator ρ) ↔ ρ.re = 1 / 2 := by
  rw [trueZeroReflectedCrossOperator_eq_radial_matrix,
    radialCrossOperator_normal_iff_zero_defect]
  constructor <;> intro h <;> linarith

theorem trueZeroReflectedCrossOperator_normal_forces_critical {ρ : ℂ}
    (hnormal : IsStarNormal (TrueZeroReflectedCrossOperator ρ)) : ρ.re = 1 / 2 :=
  (trueZeroReflectedCrossOperator_normal_iff_critical ρ).mp hnormal

/-- La `*`-compatibilité « l'opérateur du zéro EST le swap premier » est, elle aussi,
exactement `Re ρ = 1/2`. -/
theorem trueZeroReflectedCrossOperator_eq_swap_iff_critical (ρ : ℂ) :
    TrueZeroReflectedCrossOperator ρ = PrimeCrossSwapOperator ↔ ρ.re = 1 / 2 := by
  rw [trueZeroReflectedCrossOperator_eq_radial_matrix, ← radialCrossOperator_zero]
  constructor
  · intro h
    have := radialCrossOperator_injective h
    linarith
  · intro h
    congr 1
    linarith

/-! ## §8 — LE POINT DÉCISIF : la normalité est-elle DÉRIVABLE ?

Ce qui suit est le résultat scientifique du tour.  Aucune hypothèse de normalité, de
compatibilité, ni aucun prédicat terminal n'est introduit. -/

/-- **Ce que la réflexion donne INCONDITIONNELLEMENT : le PRODUIT des deux entrées.**

`P^(-d) · P^(+d) = 1`.  C'est la totalité du contenu du couple réfléchi au niveau
opératoriel. -/
theorem trueZeroReflectedCrossOperator_offdiag_product_eq_one (ρ : ℂ) :
    TrueZeroReflectedCrossOperator ρ 0 1 * TrueZeroReflectedCrossOperator ρ 1 0 = 1 := by
  rw [trueZeroReflectedCrossOperator_eq_radial_matrix, radialCrossOperator_apply_zero_one,
    radialCrossOperator_apply_one_zero, ← Complex.ofReal_mul,
    crossBlockRatio_rpow_neg_mul_self]
  norm_num

/-- **Ce que l'étoile exige : l'ÉGALITÉ des deux entrées.**

Énoncé sans aucune norme : la normalité de `T_ρ` équivaut exactement à
`T_ρ(0,1) = T_ρ(1,0)`. -/
theorem trueZeroReflectedCrossOperator_normal_iff_offdiag_eq (ρ : ℂ) :
    IsStarNormal (TrueZeroReflectedCrossOperator ρ)
      ↔ TrueZeroReflectedCrossOperator ρ 0 1 = TrueZeroReflectedCrossOperator ρ 1 0 := by
  rw [trueZeroReflectedCrossOperator_normal_iff_critical,
    trueZeroReflectedCrossOperator_eq_radial_matrix, radialCrossOperator_apply_zero_one,
    radialCrossOperator_apply_one_zero]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have hreal : crossBlockRatio ^ (-(ρ.re - 1 / 2)) = crossBlockRatio ^ (ρ.re - 1 / 2) := by
      exact_mod_cast h
    have := crossBlockRatio_rpow_inj hreal
    linarith

/-- **L'ÉCART EXACT, compilé.**  Le produit vaut `1` inconditionnellement ; l'égalité des
deux entrées est équivalente à `Re ρ = 1/2`.  Produit et rapport sont indépendants : la
réflexion ne livre que le premier. -/
theorem reflection_gives_product_star_needs_ratio (ρ : ℂ) :
    (TrueZeroReflectedCrossOperator ρ 0 1 * TrueZeroReflectedCrossOperator ρ 1 0 = 1)
      ∧ (TrueZeroReflectedCrossOperator ρ 0 1 = TrueZeroReflectedCrossOperator ρ 1 0
          ↔ ρ.re = 1 / 2) :=
  ⟨trueZeroReflectedCrossOperator_offdiag_product_eq_one ρ,
   (trueZeroReflectedCrossOperator_normal_iff_offdiag_eq ρ).symm.trans
     (trueZeroReflectedCrossOperator_normal_iff_critical ρ)⟩

/-- **MESURE DE SOCKET (doctrine du Tour 10DI), obligatoire.**  L'énoncé global de
`*`-compatibilité est une REFORMULATION EXACTE de RH : le poser en hypothèse serait
circulaire.  C'est pourquoi il n'est posé nulle part dans ce module. -/
theorem all_trueZero_cross_operators_normal_iff_rh :
    (∀ ρ : ℂ, IsNontrivialZetaZero ρ → IsStarNormal (TrueZeroReflectedCrossOperator ρ))
      ↔ RiemannHypothesis := by
  constructor
  · intro h ρ hzero htriv hne1
    exact trueZeroReflectedCrossOperator_normal_forces_critical
      (h ρ ⟨hzero, htriv, hne1⟩)
  · intro hrh ρ hρ
    exact (trueZeroReflectedCrossOperator_normal_iff_critical ρ).mpr
      (hrh ρ hρ.1 hρ.2.1 hρ.2.2)

/-- Même mesure pour la variante « l'opérateur du zéro est le swap premier ». -/
theorem all_trueZero_cross_operators_eq_swap_iff_rh :
    (∀ ρ : ℂ, IsNontrivialZetaZero ρ → TrueZeroReflectedCrossOperator ρ = PrimeCrossSwapOperator)
      ↔ RiemannHypothesis := by
  constructor
  · intro h ρ hzero htriv hne1
    exact (trueZeroReflectedCrossOperator_eq_swap_iff_critical ρ).mp (h ρ ⟨hzero, htriv, hne1⟩)
  · intro hrh ρ hρ
    exact (trueZeroReflectedCrossOperator_eq_swap_iff_critical ρ).mpr
      (hrh ρ hρ.1 hρ.2.1 hρ.2.2)

/-! ## §9 — LA TENTATIVE DE DÉRIVATION, MENÉE PUIS DIAGNOSTIQUÉE

Ce qui suit est la tentative réelle de dériver la normalité des seules soudures compilées.
Elle établit d'abord un raccord POSITIF (la géométrie est bien là), puis exhibe l'endroit
exact où elle s'arrête. -/

/-- **RACCORD POSITIF — les deux entrées se lisent dans LA MÊME fibre du Tour 10DR.**

L'entrée `(0,1)` est le transport lu à la position radiale `β`, l'entrée `(1,0)` est le
MÊME transport lu à la position radiale `1 − β` de la MÊME fibre de hauteur `γ = Im ρ`
(`Round26EK.primeHeightFiberPoint_self` / `_reflected`).  La géométrie d'insertion du Tour
10DR est donc effectivement transportée au niveau opératoriel. -/
theorem trueZeroReflectedCrossTransport_entries_from_fiber_positions (ρ : ℂ) :
    TrueZeroReflectedCrossTransport ρ 0 1
        = towerCharacter (p 4 : ℝ) (primeHeightFiberPoint ρ.im ρ.re)
            / towerCharacter (p 2 : ℝ) (primeHeightFiberPoint ρ.im ρ.re)
      ∧ TrueZeroReflectedCrossTransport ρ 1 0
        = towerCharacter (p 4 : ℝ) (primeHeightFiberPoint ρ.im (1 - ρ.re))
            / towerCharacter (p 2 : ℝ) (primeHeightFiberPoint ρ.im (1 - ρ.re)) := by
  constructor
  · rw [primeHeightFiberPoint_self, ← towerCharacter_div (p_pos_real 4) (p_pos_real 2),
      ← crossBlockRatio]
    simp [TrueZeroReflectedCrossTransport]
  · rw [primeHeightFiberPoint_reflected, ← towerCharacter_div (p_pos_real 4) (p_pos_real 2),
      ← crossBlockRatio]
    simp [TrueZeroReflectedCrossTransport]

/-- **LE MULTIPLICATEUR EST COMMUN (Round26DH).**  Les deux directions orientées de la
fibre paire portent LITTÉRALEMENT le même multiplicateur spectral `towerCharacter (p n)` ;
elles ne diffèrent que par leur INDICATEUR DE SUPPORT, qui ne dépend pas de `ρ`. -/
theorem primeHeightCrossPairFiber_common_tower_multiplier (γ σ : ℝ) :
    (PrimeHeightCrossPairFiber γ σ).1
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau15 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ) (primeHeightFiberPoint γ σ))
      ∧ (PrimeHeightCrossPairFiber γ σ).2
        = ∑' n : ℕ, (grammarTransformIndicator Transform6.tau51 n : ℂ)
            * (((Real.log (p n : ℝ) * ((p n : ℝ) ^ (-(1 / 2) : ℝ)) : ℝ) : ℂ)
                * towerCharacter (p n : ℝ) (primeHeightFiberPoint γ σ)) :=
  ⟨grammarSectorPrimeDirichlet_eq_tsum_towerCharacter _ _,
   grammarSectorPrimeDirichlet_eq_tsum_towerCharacter _ _⟩

/-- **POURQUOI LE CÔTÉ PREMIER NE PEUT PAS FOURNIR LE RAPPORT.**  Les supports de `τ15` et
`τ51` sont DISJOINTS : la symétrie première `grammarCrossV2 1 5 = grammarCrossV2 5 1` est une
symétrie du GRAPHE à deux états, jamais une égalité des deux séries orientées. -/
theorem grammarTransformIndicator_tau15_mul_tau51 (n : ℕ) :
    grammarTransformIndicator Transform6.tau15 n
        * grammarTransformIndicator Transform6.tau51 n = 0 := by
  unfold grammarTransformIndicator
  by_cases h : transformOf (p n % 6) (p (n + 1) % 6) = Transform6.tau15
  · rw [h]
    simp
  · rw [if_neg h]; ring

/-- La symétrie première, explicite : elle est ENTIÈREMENT libre de `ρ`. -/
theorem primeCrossSwapOperator_offdiag_symmetric :
    ((grammarCrossV2 1 5 : ℤ) : ℂ) = ((grammarCrossV2 5 1 : ℤ) : ℂ) := by
  norm_num [grammarCrossV2]

/-- **LE DIAGNOSTIC EXACT DU TOUR, en un seul énoncé compilé.**

1. le côté premier fournit une symétrie, mais elle est libre de `ρ` ;
2. le couple réfléchi fournit inconditionnellement le PRODUIT des deux entrées ;
3. la `*`-structure exige leur ÉGALITÉ, qui est exactement `Re ρ = 1/2`.

Il n'existe donc aucune façon de composer (1) et (2) pour obtenir (3) : la première flèche
non démontrée est l'égalité des deux entrées hors-diagonale. -/
theorem star_compatibility_exact_gap (ρ : ℂ) :
    ((grammarCrossV2 1 5 : ℤ) : ℂ) = ((grammarCrossV2 5 1 : ℤ) : ℂ)
      ∧ TrueZeroReflectedCrossOperator ρ 0 1 * TrueZeroReflectedCrossOperator ρ 1 0 = 1
      ∧ (TrueZeroReflectedCrossOperator ρ 0 1 = TrueZeroReflectedCrossOperator ρ 1 0
          ↔ ρ.re = 1 / 2) :=
  ⟨primeCrossSwapOperator_offdiag_symmetric,
   trueZeroReflectedCrossOperator_offdiag_product_eq_one ρ,
   (reflection_gives_product_star_needs_ratio ρ).2⟩

/-! ### Conclusion du tour, énoncée sans complaisance

```text
ZEROHOOD_IMPLIES_OPERATOR_NORMAL = false (non dérivé ; l'énoncé global EST RH)
STAR_COMPATIBILITY_DERIVED_WITHOUT_NEW_HYPOTHESIS = false
FIRST_UNPROVED_ARROW = tau15_zero_transport = tau51_zero_transport
RIEMANN_HYPOTHESIS_PROVED = false
```

La structure première (`PrimeCrossSwapOperator`) est une CONSTANTE : elle ne dépend
d'aucun `ρ`.  Le transport du vrai zéro réfléchi parcourt au contraire la famille injective
`radialCrossOperator` tout entière.  Aucune identité entre une constante et un membre
générique d'une famille injective ne peut être obtenue par transport ; il faudrait un
apport analytique qui fixe `d`, et cet apport est exactement ce qui manque. -/

end RhGap

#check RhGap.PrimeHeightCrossPairFiber
#check RhGap.primeHeightCrossPairFiber_sum_eq_crossFiber
#check RhGap.PrimeCrossSwapOperator
#check RhGap.primeCrossSwapOperator_eq
#check RhGap.primeCrossSwapOperator_isSelfAdjoint
#check RhGap.primeCrossSwapOperator_mem_unitary
#check RhGap.crossBlockRatio_eq
#check RhGap.radialCrossOperator
#check RhGap.radialCrossOperator_sq_eq_one
#check RhGap.radialCrossOperator_conjTranspose
#check RhGap.radialCrossOperator_mul_conjTranspose
#check RhGap.radialCrossOperator_conjTranspose_mul
#check RhGap.radialCrossOperator_normal_iff_zero_defect
#check RhGap.radialCrossOperator_selfAdjoint_iff_zero_defect
#check RhGap.radialCrossOperator_unitary_iff_zero_defect
#check RhGap.involution_alone_does_not_force_zero_defect
#check RhGap.TrueZeroReflectedCrossOperator
#check RhGap.trueZeroReflectedCrossTransport_entries_eq_returnTransport
#check RhGap.trueZeroReflectedCrossOperator_eq_radial_matrix
#check RhGap.trueZeroReflectedCrossOperator_eq_radial_matrix_concrete
#check RhGap.trueZeroReflectedCrossOperator_sq_eq_one
#check RhGap.trueZeroReflectedCrossOperator_normal_iff_critical
#check RhGap.trueZeroReflectedCrossOperator_normal_forces_critical
#check RhGap.trueZeroReflectedCrossOperator_eq_swap_iff_critical
#check RhGap.trueZeroReflectedCrossOperator_offdiag_product_eq_one
#check RhGap.trueZeroReflectedCrossOperator_normal_iff_offdiag_eq
#check RhGap.reflection_gives_product_star_needs_ratio
#check RhGap.all_trueZero_cross_operators_normal_iff_rh
#check RhGap.all_trueZero_cross_operators_eq_swap_iff_rh
#check RhGap.trueZeroReflectedCrossTransport_entries_from_fiber_positions
#check RhGap.primeHeightCrossPairFiber_common_tower_multiplier
#check RhGap.grammarTransformIndicator_tau15_mul_tau51
#check RhGap.star_compatibility_exact_gap

#print axioms RhGap.primeCrossSwapOperator_eq
#print axioms RhGap.primeCrossSwapOperator_isSelfAdjoint
#print axioms RhGap.primeCrossSwapOperator_mem_unitary
#print axioms RhGap.radialCrossOperator_sq_eq_one
#print axioms RhGap.radialCrossOperator_conjTranspose
#print axioms RhGap.radialCrossOperator_mul_conjTranspose
#print axioms RhGap.radialCrossOperator_conjTranspose_mul
#print axioms RhGap.radialCrossOperator_normal_iff_zero_defect
#print axioms RhGap.radialCrossOperator_selfAdjoint_iff_zero_defect
#print axioms RhGap.radialCrossOperator_unitary_iff_zero_defect
#print axioms RhGap.involution_alone_does_not_force_zero_defect
#print axioms RhGap.trueZeroReflectedCrossTransport_entries_eq_returnTransport
#print axioms RhGap.trueZeroReflectedCrossOperator_eq_radial_matrix
#print axioms RhGap.trueZeroReflectedCrossOperator_sq_eq_one
#print axioms RhGap.trueZeroReflectedCrossOperator_normal_iff_critical
#print axioms RhGap.trueZeroReflectedCrossOperator_eq_swap_iff_critical
#print axioms RhGap.trueZeroReflectedCrossOperator_offdiag_product_eq_one
#print axioms RhGap.trueZeroReflectedCrossOperator_normal_iff_offdiag_eq
#print axioms RhGap.reflection_gives_product_star_needs_ratio
#print axioms RhGap.all_trueZero_cross_operators_normal_iff_rh
#print axioms RhGap.all_trueZero_cross_operators_eq_swap_iff_rh
#print axioms RhGap.trueZeroReflectedCrossTransport_entries_from_fiber_positions
#print axioms RhGap.primeHeightCrossPairFiber_common_tower_multiplier
#print axioms RhGap.grammarTransformIndicator_tau15_mul_tau51
#print axioms RhGap.star_compatibility_exact_gap
