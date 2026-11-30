/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DWResidueThresholdBridge

/-!
# Tour 10DC / Round 26-DX — UN SEUL verrou, trois formulations, et sa provenance candidate

## Le recadrage, vérifié

La seule flèche encore non démontrée est :

```text
ζ(ρ) = 0  ⟹  le transport harmonique est contrôlé par l'isométrie partielle
              grammaticale première.
```

Elle a été écrite sous trois formes :

```text
OPÉRATEUR   A_MN(ρ) A_MN(ρ)* A_MN(ρ) = A_MN(ρ)
ÉNERGIE     l'énergie radiale réfléchie est contrôlée par le canal premier
DS          la réalisation de la tour hérite d'une couronne première uniforme
```

Ce module **prouve** que ce sont bien trois formulations du MÊME verrou, et non trois
pistes : elles sont mutuellement équivalentes, pour chaque `ρ` pris séparément
(`single_lock_three_formulations`). Le programme n'a donc qu'une cible, et tout travail sur
l'une se transporte sur les deux autres.

## Conséquence de méthode, à ne pas perdre

Puisque les trois formes équivalent à `Re ρ = 1/2`, la flèche `ζ(ρ)=0 ⟹ [forme]` **EST**
RH en ce point — ce n'est pas un lemme intermédiaire vers RH.

Ce n'est PAS une disqualification : le §17 de `docs/RH_Hypotheses.md` a établi, par
contre-modèle compilé, qu'une conclusion équivalente à `Re ρ = 1/2` peut parfaitement être
obtenue depuis `ζ(ρ) = 0`. La seule question légitime reste la PROVENANCE.

## La provenance candidate, et ce qu'elle vaut

`chebyshev_delivers_the_single_lock` compile que la source de Chebyshev livre la flèche,
dans les trois formes simultanément :

```text
ChebyshevErrorExponent (1/2)  +  le pont  +  équation fonctionnelle
   ⟹  ζ(ρ)=0 → couronne de tour ∧ énergie première bornée ∧ isométrie partielle.
```

Les routes `P1`–`P4` du Tour 10DC ne sont donc pas des alternatives au verrou : ce sont des
candidats de PROVENANCE pour l'unique flèche.

## Classification

```text
primeChannelEnergyBounded_iff_critical    DETECTOR_EQUIVALENCE (les deux sens)
towerTransportBounded_iff_critical        DETECTOR_EQUIVALENCE (les deux sens)
single_lock_three_formulations            IDENTITY_LEMMA  ← le recadrage, prouvé
chebyshev_delivers_the_single_lock        THEOREM_CONSTRAINT (conditionnel au pont)
rh_claimed = false
```
-/

open Complex Filter Topology Matrix

noncomputable section

namespace RhGap

/-! ## §1 — Les deux réciproques manquantes -/

/-- Forme ÉNERGIE, les deux sens. `Round26DR` compilait déjà `→` ; voici `←`, qui rend
l'équivalence complète : sur la ligne, chaque terme d'énergie est nul, donc la borne
uniforme est réalisée par `C = 0`. -/
theorem primeChannelEnergyBounded_iff_critical (ρ : ℂ) :
    PrimeChannelEnergyBounded ρ ↔ ρ.re = 1 / 2 := by
  refine ⟨primeChannelEnergyBounded_imp_critical, fun h => ⟨0, fun S => ?_⟩⟩
  have : totalReflectedPairEnergy S ρ = 0 :=
    Finset.sum_eq_zero fun n _ => (reflectedPairEnergy_eq_zero_iff n ρ).mpr h
  exact le_of_eq this

/-- Forme DS (couronne), les deux sens. `Round26DS` compilait déjà `→` ; voici `←` : sur la
ligne tous les rayons valent `1`, donc la couronne `[1,1]` convient. -/
theorem towerTransportBounded_iff_critical (ρ : ℂ) :
    TowerTransportBounded (fun n => twistedTowerCharacter n ρ) ↔ ρ.re = 1 / 2 := by
  refine ⟨boundedTransport_forces_critical_line, fun h => ⟨1, one_pos, fun n => ?_⟩⟩
  rw [(norm_twistedTowerCharacter_eq_one_iff (one_lt_p_nat n) ρ).mpr h]
  exact ⟨le_refl 1, by norm_num⟩

/-! ## §2 — Le recadrage, prouvé : un seul verrou -/

/-- **LES TROIS FORMULATIONS SONT LE MÊME VERROU.**

Pour un `ρ` fixé, la forme opérateur (isométrie partielle du bloc réalisé), la forme énergie
(canal premier borné) et la forme DS (couronne de tour uniforme) sont mutuellement
équivalentes.

Le programme n'a donc qu'UNE cible. Tout travail accompli sur l'une se transporte
immédiatement sur les deux autres — et, symétriquement, aucune des trois n'offre de
raccourci par rapport aux autres. -/
theorem single_lock_three_formulations
    {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : Matrix ι ι ℂ} (hτ : τ ≠ 0)
    (hpi : τ * τᴴ * τ = τ) {M N : ℕ} (hMN : M < N) (ρ : ℂ) :
    (((twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ)
        * ((twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ)ᴴ
        * ((twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ)
      = (twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ)
    ↔ (PrimeChannelEnergyBounded ρ
        ∧ TowerTransportBounded (fun n => twistedTowerCharacter n ρ)) := by
  rw [scalarBlock_partialIsometry_iff_critical hτ hpi hMN ρ]
  constructor
  · intro h
    exact ⟨(primeChannelEnergyBounded_iff_critical ρ).mpr h,
      (towerTransportBounded_iff_critical ρ).mpr h⟩
  · rintro ⟨h, -⟩
    exact (primeChannelEnergyBounded_iff_critical ρ).mp h

/-! ## §3 — La provenance candidate : ce que la source de Chebyshev livrerait -/

/-- **La source de Chebyshev livre la flèche, dans les trois formes à la fois.**

C'est le sens exact dans lequel `P1`–`P4` ne sont pas des routes concurrentes au verrou :
ce sont des candidats de PROVENANCE pour l'unique flèche
`ζ(ρ)=0 ⟹ transport contrôlé par la grammaire première`.

Les deux ingrédients de LOCK-H y sont consommés séparément : produit eulérien dans le pont,
équation fonctionnelle dans `riemannZeta_zetaReflect_eq_zero`. -/
theorem chebyshev_delivers_the_single_lock
    (hbridge : ChebyshevExponentGivesLogDerivBound (1 / 2))
    (hsrc : ChebyshevErrorExponent (1 / 2)) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : 0 < ρ.re)
    (h1 : ρ ≠ 1) (h1' : (1 : ℂ) - ρ ≠ 1) :
    PrimeChannelEnergyBounded ρ
      ∧ TowerTransportBounded (fun n => twistedTowerCharacter n ρ) := by
  have hcrit : ρ.re = 1 / 2 := chebyshevHalf_forces_critical_line hbridge hsrc hρ hre h1 h1'
  exact ⟨(primeChannelEnergyBounded_iff_critical ρ).mpr hcrit,
    (towerTransportBounded_iff_critical ρ).mpr hcrit⟩

/-- Et la même chose sous la forme opérateur : la réalisation du bloc devient une isométrie
partielle exacte. -/
theorem chebyshev_delivers_partial_isometry
    {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : Matrix ι ι ℂ} (hτ : τ ≠ 0)
    (hpi : τ * τᴴ * τ = τ) {M N : ℕ} (hMN : M < N)
    (hbridge : ChebyshevExponentGivesLogDerivBound (1 / 2))
    (hsrc : ChebyshevErrorExponent (1 / 2)) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : 0 < ρ.re)
    (h1 : ρ ≠ 1) (h1' : (1 : ℂ) - ρ ≠ 1) :
    ((twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ)
        * ((twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ)ᴴ
        * ((twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ)
      = (twistedTowerCharacter N ρ / twistedTowerCharacter M ρ) • τ :=
  (scalarBlock_partialIsometry_iff_critical hτ hpi hMN ρ).mpr
    (chebyshevHalf_forces_critical_line hbridge hsrc hρ hre h1 h1')

end RhGap

end

section Certification

#check @RhGap.primeChannelEnergyBounded_iff_critical
#check @RhGap.towerTransportBounded_iff_critical
#check @RhGap.single_lock_three_formulations
#check @RhGap.chebyshev_delivers_the_single_lock
#check @RhGap.chebyshev_delivers_partial_isometry

#print axioms RhGap.primeChannelEnergyBounded_iff_critical
#print axioms RhGap.towerTransportBounded_iff_critical
#print axioms RhGap.single_lock_three_formulations
#print axioms RhGap.chebyshev_delivers_the_single_lock
#print axioms RhGap.chebyshev_delivers_partial_isometry

end Certification
