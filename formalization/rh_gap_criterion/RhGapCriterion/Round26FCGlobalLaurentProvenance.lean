/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FBReflectedSourceAudit
import RhGapCriterion.Round26ETCrossTrueZeroPole
import RhGapCriterion.ZetaPerronResidueInterface

/-!
# Tour 10EB / Round 26-FC — provenance de Laurent du canal premier

Ce module ferme un sous-gap précis entre le canal premier continué et le carrier canonique.
Il ne construit PAS la 33e surface et ne suppose aucun weld.

Sur un vrai zéro situé strictement à droite de `Re s = 1/2`, le terme prime-power retiré dans
`primeGrammarChannelContinuation` est analytique. Il ne contribue donc pas au coefficient de
`(s-ρ)⁻¹`. On prouve directement, au niveau de la limite épointée utilisée par le port Perron,
que

```text
(s-ρ) * primeGrammarChannelContinuation(s)  --->  -m(ρ).
```

Conséquences :

* le résidu du canal premier continué est exactement `-zetaZeroMultiplicity ρ` ;
* ce résidu est exactement la source vrai-zéro du carrier multipliée par `ρ(ρ+1)` ;
* il est non nul ;
* le résidu global de `-ζ'/ζ` est identique aux deux points de la fibre réfléchie, puisque la
  multiplicité est conservée par `reflectConjZero` ;
* au point droit, le résidu du canal premier est donc exactement le même invariant singulier
  que le résidu global au point réfléchi.

La donnée singulière globale est ainsi raccordée par THÉORÈME à la provenance du carrier et à
la fibre vraie-zéro. Il reste distinctement à raccorder cette donnée au coefficient dominant
des deux canaux orientés transformés puis aux deux holonomies opératorielles. Aucun de ces
raccords terminaux n'est supposé ici.
-/

open Complex Filter
open scoped Topology

noncomputable section

namespace RhGap

/-- **Limite de Laurent exacte du canal premier continué en un zéro à droite.**

La correction prime-power est analytique sur `Re s > 1/2`; multipliée par `s-ρ`, sa
contribution tend vers zéro. Le résidu restant est donc exactement celui de `-ζ'/ζ`, à savoir
`-m(ρ)` sans hypothèse de zéro simple. -/
theorem tendsto_mul_primeGrammarChannelContinuation_zero
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    Tendsto (fun w : ℂ => (w - ρ) * primeGrammarChannelContinuation w) (𝓝[≠] ρ)
      (𝓝 (-(zetaZeroMultiplicity ρ : ℂ))) := by
  have hmain := tendsto_mul_neg_logDeriv_riemannZeta_zero hρ
  have hcorr_cont : ContinuousAt (fun z : ℂ => z * primePowerCorrectionMellin z) ρ :=
    (analyticAt_primePowerCorrectionTerm (s := ρ) hre).continuousAt
  have hfactor : Tendsto (fun w : ℂ => w - ρ) (𝓝[≠] ρ) (𝓝 0) := by
    have hnhds : Tendsto (fun w : ℂ => w - ρ) (𝓝 ρ) (𝓝 (ρ - ρ)) :=
      ((continuous_id.sub continuous_const).tendsto ρ)
    simpa using hnhds.mono_left nhdsWithin_le_nhds
  have hcorr_zero :
      Tendsto (fun w : ℂ => (w - ρ) * (w * primePowerCorrectionMellin w)) (𝓝[≠] ρ)
        (𝓝 0) := by
    have h := hfactor.mul (hcorr_cont.tendsto.mono_left nhdsWithin_le_nhds)
    simpa using h
  have hsub := hmain.sub hcorr_zero
  have heq :
      (fun w : ℂ => (w - ρ) * primeGrammarChannelContinuation w)
        = fun w : ℂ =>
            (w - ρ) * (-logDeriv riemannZeta w)
              - (w - ρ) * (w * primePowerCorrectionMellin w) := by
    funext w
    rw [primeGrammarChannelContinuation_eq]
    change (w - ρ) * ((-logDeriv riemannZeta w) - w * primePowerCorrectionMellin w)
      = (w - ρ) * (-logDeriv riemannZeta w)
          - (w - ρ) * (w * primePowerCorrectionMellin w)
    ring
  rw [heq]
  simpa using hsub

/-- **Résidu exact du canal premier continué en un zéro à droite : `-m(ρ)`.** -/
theorem residue_primeGrammarChannelContinuation_zero
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    residue primeGrammarChannelContinuation ρ = -(zetaZeroMultiplicity ρ : ℂ) :=
  residue_eq_of_tendsto (tendsto_mul_primeGrammarChannelContinuation_zero hρ hre)

/-- **Invariance du résidu global sur la fibre réfléchie.**

C'est une conséquence exacte de la conservation de multiplicité : les deux vrais zéros
`ρ` et `ρ⋆` portent le même résidu `-m` de `-ζ'/ζ`. Aucune hypothèse de ligne critique ni de
zéro simple. -/
theorem residue_negLogDeriv_reflectConj_eq
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
    residue (fun s : ℂ => -logDeriv riemannZeta s)
        (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ)
      = residue (fun s : ℂ => -logDeriv riemannZeta s) (ρ : ℂ) := by
  rw [residue_neg_logDeriv_riemannZeta_zero (reflectConjZero ρ).property.1,
    residue_neg_logDeriv_riemannZeta_zero ρ.property.1,
    carrier_reflected_multiplicity ρ]

/-- **Le résidu du canal premier au point droit est le même invariant singulier que le résidu
global au point réfléchi.**

Cette égalité ne prolonge PAS `primeGrammarChannelContinuation` dans le demi-plan gauche : elle
compare son résidu au point droit au résidu global de `-ζ'/ζ`, qui est méromorphe partout, au
point réfléchi. -/
theorem residue_primeGrammarChannelContinuation_eq_reflected_global
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    residue primeGrammarChannelContinuation (ρ : ℂ)
      = residue (fun s : ℂ => -logDeriv riemannZeta s)
          (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ) := by
  rw [residue_primeGrammarChannelContinuation_zero ρ.property.1 hre,
    residue_neg_logDeriv_riemannZeta_zero (reflectConjZero ρ).property.1,
    carrier_reflected_multiplicity ρ]

/-- **Raccord exact résidu ↔ source du carrier.**

Pour un vrai zéro à droite, la donnée singulière globale du canal premier est la source
canonique `reflectedRowCoeff ρ` multipliée par le facteur Perron `ρ(ρ+1)`. Aucune donnée libre
n'intervient. -/
theorem residue_primeGrammarChannelContinuation_eq_carrier_source_mul
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    residue primeGrammarChannelContinuation (ρ : ℂ)
      = (canonicalCarrier ρ).source * ((ρ : ℂ) * ((ρ : ℂ) + 1)) := by
  rw [residue_primeGrammarChannelContinuation_zero ρ.property.1 hre,
    canonicalCarrier_source, reflectedRowCoeff]
  have hden : (ρ : ℂ) * ((ρ : ℂ) + 1) ≠ 0 :=
    mul_ne_zero (nontrivialZero_ne_zero ρ) (nontrivialZero_add_one_ne_zero ρ)
  rw [div_mul_cancel₀ _ hden]

/-- **La donnée singulière globale raccordée au carrier est non nulle.** -/
theorem residue_primeGrammarChannelContinuation_ne_zero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    residue primeGrammarChannelContinuation (ρ : ℂ) ≠ 0 := by
  rw [residue_primeGrammarChannelContinuation_eq_carrier_source_mul ρ hre]
  exact mul_ne_zero (canonicalCarrier_source_ne_zero ρ)
    (mul_ne_zero (nontrivialZero_ne_zero ρ) (nontrivialZero_add_one_ne_zero ρ))

/-- **Le même invariant singulier est non nul au point réfléchi.** -/
theorem residue_negLogDeriv_reflected_ne_zero
    (ρ : {z : ℂ // IsNontrivialZetaZero z}) (hre : (1 : ℝ) / 2 < ((ρ : ℂ)).re) :
    residue (fun s : ℂ => -logDeriv riemannZeta s)
        (((reflectConjZero ρ : {z : ℂ // IsNontrivialZetaZero z})) : ℂ) ≠ 0 := by
  rw [← residue_primeGrammarChannelContinuation_eq_reflected_global ρ hre]
  exact residue_primeGrammarChannelContinuation_ne_zero ρ hre

end RhGap

#check @RhGap.tendsto_mul_primeGrammarChannelContinuation_zero
#check @RhGap.residue_primeGrammarChannelContinuation_zero
#check @RhGap.residue_negLogDeriv_reflectConj_eq
#check @RhGap.residue_primeGrammarChannelContinuation_eq_reflected_global
#check @RhGap.residue_primeGrammarChannelContinuation_eq_carrier_source_mul
#check @RhGap.residue_primeGrammarChannelContinuation_ne_zero
#check @RhGap.residue_negLogDeriv_reflected_ne_zero

#print axioms RhGap.tendsto_mul_primeGrammarChannelContinuation_zero
#print axioms RhGap.residue_primeGrammarChannelContinuation_zero
#print axioms RhGap.residue_negLogDeriv_reflectConj_eq
#print axioms RhGap.residue_primeGrammarChannelContinuation_eq_reflected_global
#print axioms RhGap.residue_primeGrammarChannelContinuation_eq_carrier_source_mul
#print axioms RhGap.residue_primeGrammarChannelContinuation_ne_zero
#print axioms RhGap.residue_negLogDeriv_reflected_ne_zero
