/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FCGlobalLaurentProvenance
import RhGapCriterion.Round26EXCanonicalTrueZeroCarrier
import RhGapCriterion.Round26EQCoboundaryLocalUniform

/-!
# Tour 10EC / Round 26-FD — réalisation Perron exacte des holonomies du carrier

Ce module remplace le `CommonFactorWeldAt` abstrait par un raccord calculé depuis des objets
déjà présents dans le dépôt.

Pour un vrai zéro `ρ` et une échelle positive `P`, le terme
`nontrivialZeroResidueTerm P ρ` est définitionnellement le résidu de l'intégrande de Perron en
`ρ`. Le Tour 10DV/10DW a déjà prouvé qu'après la normalisation canonique de l'étage `1`, ce
terme EST `rawZeroPrimeSignature ρ P`.

On obtient donc la chaîne exacte

```text
résidu Perron vrai-zéro
  -> résidu Perron centré par P^(1/2)
  = rawZeroPrimeSignature
  -> quotient entre deux échelles
  = crossScaleSignature
  = transformedZeroScaleCocycle
  = holonomie du carrier.
```

Sur le bloc certifié `[2,4)`, les deux quotients de résidus centrés, lus en `ρ` et en son
réfléchi, sont exactement les deux entrées du `TrueZeroReflectedCrossTransport`. Après retrait
de la phase commune de hauteur, ils sont exactement les deux entrées du
`TrueZeroReflectedCrossOperator`.

Aucune égalité entre ces deux quotients n'est posée : cette égalité reste précisément la 33e
surface à dériver. Aucun scalaire libre, aucune normalité, aucune ligne critique, aucun RH.
-/

open Complex

noncomputable section

namespace RhGap

/-- **Le terme individuel déjà utilisé par la formule explicite EST le résidu de Perron du vrai
zéro.**  C'est une simple identification entre deux objets existants : les deux côtés sont
`-m(ρ) * Perron.f P ρ`. -/
theorem residue_perronZetaIntegrand_zero_eq_nontrivialZeroResidueTerm
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) {P : ℝ} (hP : 0 < P) :
    residue (fun s : ℂ => -logDeriv riemannZeta s * Perron.f P s) (ρ : ℂ)
      = nontrivialZeroResidueTerm P ρ := by
  rw [residue_perronZetaIntegrand_zero hP ρ.property.1]
  rfl

/-- **Résidu Perron centré sur la ligne de l'étage 1.**

Le dénominateur est exactement celui de `floorNormalizedZeroRow ρ 1 (log P)` ; aucune
nouvelle normalisation n'est introduite. -/
noncomputable def centeredPerronResidueSignature
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (P : ℝ) : ℂ :=
  residue (fun s : ℂ => -logDeriv riemannZeta s * Perron.f P s) (ρ : ℂ)
    / ((Real.exp (Real.log P / 2) : ℝ) : ℂ)

/-- **RACCORD DE PROVENANCE EXACT : le résidu centré EST la signature brute du carrier.** -/
theorem centeredPerronResidueSignature_eq_rawZeroPrimeSignature
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) {P : ℝ} (hP : 0 < P) :
    centeredPerronResidueSignature ρ P = rawZeroPrimeSignature ρ P := by
  calc
    centeredPerronResidueSignature ρ P
        = floorNormalizedZeroRow ρ 1 (Real.log P) := by
            rw [centeredPerronResidueSignature,
              residue_perronZetaIntegrand_zero_eq_nontrivialZeroResidueTerm ρ hP]
            unfold floorNormalizedZeroRow
            norm_num
            rw [Real.exp_log hP]
    _ = rawZeroPrimeSignature ρ P := by
          simpa using
            (rawZeroPrimeSignature_eq_floorNormalizedZeroRow
              ρ hP (m := 1) (by norm_num : 0 < (1 : ℕ)))

/-- **Le quotient de deux résidus Perron centrés est exactement la signature inter-échelles.** -/
theorem centeredPerronResidueSignature_ratio_eq_crossScaleSignature
    (ρ : {z : ℂ // IsNontrivialZetaZero z})
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    centeredPerronResidueSignature ρ P / centeredPerronResidueSignature ρ Q
      = crossScaleSignature ρ P Q := by
  rw [centeredPerronResidueSignature_eq_rawZeroPrimeSignature ρ hP,
    centeredPerronResidueSignature_eq_rawZeroPrimeSignature ρ hQ]
  rfl

/-- **Le même quotient est le cocycle transformé du carrier.** -/
theorem centeredPerronResidueSignature_ratio_eq_transformedZeroScaleCocycle
    (ρ : {z : ℂ // IsNontrivialZetaZero z})
    {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    centeredPerronResidueSignature ρ P / centeredPerronResidueSignature ρ Q
      = transformedZeroScaleCocycle (ρ : ℂ) P Q := by
  rw [centeredPerronResidueSignature_ratio_eq_crossScaleSignature ρ hP hQ,
    crossScaleSignature_eq_transformedZeroScaleCocycle ρ hP hQ]

/-- **RACCORD LAURENT -> HOLONOMIE, sans facteur libre.**

Sur tout bloc `M ≤ N`, l'holonomie du carrier est exactement le quotient des deux résidus
Perron centrés aux extrémités premières du bloc. -/
theorem centeredPerronResidueSignature_ratio_eq_carrier_holonomy
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) {M N : ℕ} (hMN : M ≤ N) :
    centeredPerronResidueSignature ρ (p M : ℝ)
        / centeredPerronResidueSignature ρ (p N : ℝ)
      = (canonicalCarrier ρ).toBlockHolonomy M N := by
  calc
    centeredPerronResidueSignature ρ (p M : ℝ)
          / centeredPerronResidueSignature ρ (p N : ℝ)
        = transformedZeroScaleCocycle (ρ : ℂ) (p M : ℝ) (p N : ℝ) :=
          centeredPerronResidueSignature_ratio_eq_transformedZeroScaleCocycle
            ρ (p_pos_real M) (p_pos_real N)
    _ = (canonicalCarrier ρ).toBlockHolonomy M N := by
          rw [transformedZeroScaleCocycle_eq_towerCharacter_ratio
                (ρ : ℂ) (p_pos_real M) (p_pos_real N),
            canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio ρ hMN]

/-- **Sur `[2,4)`, le quotient de résidus du point de base est l'entrée `(0,1)` du transport
réfléchi.** -/
theorem centeredPerronResidueSignature_ratio_eq_crossTransport_zero_one
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    centeredPerronResidueSignature ρ (p 2 : ℝ)
        / centeredPerronResidueSignature ρ (p 4 : ℝ)
      = TrueZeroReflectedCrossTransport (ρ : ℂ) 0 1 := by
  rw [centeredPerronResidueSignature_ratio_eq_carrier_holonomy ρ (by norm_num),
    canonicalCarrier_toBlockHolonomy_eq_crossTransport_zero_one]

/-- **Sur le même bloc, le quotient de résidus du point réfléchi est l'entrée `(1,0)` du
transport réfléchi.** -/
theorem centeredPerronResidueSignature_reflect_ratio_eq_crossTransport_one_zero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    centeredPerronResidueSignature (reflectConjZero ρ) (p 2 : ℝ)
        / centeredPerronResidueSignature (reflectConjZero ρ) (p 4 : ℝ)
      = TrueZeroReflectedCrossTransport (ρ : ℂ) 1 0 := by
  rw [centeredPerronResidueSignature_ratio_eq_carrier_holonomy
        (reflectConjZero ρ) (by norm_num),
    canonicalCarrier_reflected_toBlockHolonomy_eq_crossTransport_one_zero]

/-- **Réalisation résiduelle exacte de l'entrée `(0,1)` de l'opérateur terminal.**

Le seul facteur supplémentaire est l'inverse de la phase commune de hauteur déjà retirée dans
la définition de `TrueZeroReflectedCrossOperator`. -/
theorem trueZeroReflectedCrossOperator_zero_one_eq_perron_ratio
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    TrueZeroReflectedCrossOperator (ρ : ℂ) 0 1
      = (crossHeightPhase (ρ : ℂ).im)⁻¹
          * (centeredPerronResidueSignature ρ (p 2 : ℝ)
              / centeredPerronResidueSignature ρ (p 4 : ℝ)) := by
  rw [TrueZeroReflectedCrossOperator, Matrix.smul_apply,
    centeredPerronResidueSignature_ratio_eq_crossTransport_zero_one]
  rfl

/-- **Réalisation résiduelle exacte de l'entrée `(1,0)` de l'opérateur terminal.** -/
theorem trueZeroReflectedCrossOperator_one_zero_eq_reflected_perron_ratio
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    TrueZeroReflectedCrossOperator (ρ : ℂ) 1 0
      = (crossHeightPhase (ρ : ℂ).im)⁻¹
          * (centeredPerronResidueSignature (reflectConjZero ρ) (p 2 : ℝ)
              / centeredPerronResidueSignature (reflectConjZero ρ) (p 4 : ℝ)) := by
  rw [TrueZeroReflectedCrossOperator, Matrix.smul_apply,
    centeredPerronResidueSignature_reflect_ratio_eq_crossTransport_one_zero]
  rfl

/-- **La 33e surface est désormais réduite à une égalité de deux quotients de résidus de
Perron du même vrai couple réfléchi.**

Ceci est une ÉQUIVALENCE de lecture, pas une hypothèse : aucun sens de l'implication n'est
utilisé comme prémisse. Le facteur de phase commun est non nul et se cancelle. -/
theorem orientedFidelity_at_rho_iff_centeredPerronResidue_ratio_eq
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    (TrueZeroReflectedCrossOperator (ρ : ℂ) 0 1
        = TrueZeroReflectedCrossOperator (ρ : ℂ) 1 0)
      ↔
    (centeredPerronResidueSignature ρ (p 2 : ℝ)
        / centeredPerronResidueSignature ρ (p 4 : ℝ)
      = centeredPerronResidueSignature (reflectConjZero ρ) (p 2 : ℝ)
        / centeredPerronResidueSignature (reflectConjZero ρ) (p 4 : ℝ)) := by
  rw [trueZeroReflectedCrossOperator_zero_one_eq_perron_ratio,
    trueZeroReflectedCrossOperator_one_zero_eq_reflected_perron_ratio]
  exact mul_right_inj' (inv_ne_zero (crossHeightPhase_ne_zero (ρ : ℂ).im))

end RhGap

#check @RhGap.residue_perronZetaIntegrand_zero_eq_nontrivialZeroResidueTerm
#check @RhGap.centeredPerronResidueSignature_eq_rawZeroPrimeSignature
#check @RhGap.centeredPerronResidueSignature_ratio_eq_carrier_holonomy
#check @RhGap.centeredPerronResidueSignature_ratio_eq_crossTransport_zero_one
#check @RhGap.centeredPerronResidueSignature_reflect_ratio_eq_crossTransport_one_zero
#check @RhGap.trueZeroReflectedCrossOperator_zero_one_eq_perron_ratio
#check @RhGap.trueZeroReflectedCrossOperator_one_zero_eq_reflected_perron_ratio
#check @RhGap.orientedFidelity_at_rho_iff_centeredPerronResidue_ratio_eq

#print axioms RhGap.residue_perronZetaIntegrand_zero_eq_nontrivialZeroResidueTerm
#print axioms RhGap.centeredPerronResidueSignature_eq_rawZeroPrimeSignature
#print axioms RhGap.centeredPerronResidueSignature_ratio_eq_carrier_holonomy
#print axioms RhGap.centeredPerronResidueSignature_ratio_eq_crossTransport_zero_one
#print axioms RhGap.centeredPerronResidueSignature_reflect_ratio_eq_crossTransport_one_zero
#print axioms RhGap.trueZeroReflectedCrossOperator_zero_one_eq_perron_ratio
#print axioms RhGap.trueZeroReflectedCrossOperator_one_zero_eq_reflected_perron_ratio
#print axioms RhGap.orientedFidelity_at_rho_iff_centeredPerronResidue_ratio_eq
