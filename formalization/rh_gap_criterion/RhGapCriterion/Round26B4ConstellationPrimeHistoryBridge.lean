/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 NeuroSymbolicModel contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
import RhGapCriterion.Round26B4ConstellationRefinementTable
import RhGapCriterion.ZetaNontrivialZeroResidueSeriesP4_5
import RhGapCriterion.ZetaSmoothedZeroFormulaP5
import RhGapCriterion.ZetaPerronLineIdentity
import RhGapCriterion.Basic

/-!
# Pont histoire des nombres premiers — constellation et `zeroPrimeStepContribution`

`zeroPrimeStepContribution` vit aujourd'hui dans une île : cet objet n'est utilisé que par les
modules de constellation et n'a jamais été relié à la formule explicite lissée déjà compilée.
Ce module construit exactement ce pont manquant.

## Ce qui EST prouvé ici

Pour deux indices de nombres premiers consécutifs `p (n + k)` et `p (n + k + 1)`, la somme, sur
TOUS les zéros non triviaux de zêta, de `zeroPrimeStepContribution ρ n k` est égale exactement à
l'incrément de l'histoire des nombres premiers canonique (`smoothedVonMangoldtSum`) entre ces deux
points, à l'incrément du fond spectral (`smoothedZeroBackground`) près. C'est une identité
EXACTE, sans hypothèse RH, sans sous-exponentialité, sans B4, et sans aucune prémisse de
non-annulation. Elle repose uniquement sur :

* la sommabilité déjà prouvée de la série des résidus non triviaux
  (`nontrivial_zero_residue_series_summable`) ;
* la formule explicite lissée déjà compilée
  (`smoothedZeroFormula_eq_smoothedVonMangoldtSum`, `smoothedZeroFormula_sub_background`).

## Ce qui N'EST PAS prouvé ici

Ce module ne prouve AUCUNE borne, AUCUNE inégalité, et ne dit RIEN sur la contribution d'un zéro
individuel. L'identité porte exclusivement sur la somme totale sur l'ensemble des zéros non
triviaux. Aucune conclusion sur RH, sur B4, ou sur une constellation particulière ne peut être
tirée de ce pont seul.
-/

open Complex BigOperators

noncomputable section

namespace RhGap

/-- Le cast réel d'un nombre premier canonique est strictement supérieur à `1`, condition
d'entrée de la formule explicite lissée. -/
theorem one_lt_prime_cast (j : ℕ) : (1 : ℝ) < (p j : ℝ) := by
  have h2 : (2 : ℕ) ≤ p j := two_le_p j
  have h2' : (2 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast h2
  linarith

/-- La contribution d'étape entre deux nombres premiers consécutifs canoniques, sommée sur les
zéros non triviaux, est une famille sommable en `ρ`. -/
theorem summable_zeroPrimeStepContribution (n k : ℕ) :
    Summable
      (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} => zeroPrimeStepContribution ρ n k) := by
  unfold zeroPrimeStepContribution
  exact
    (nontrivial_zero_residue_series_summable
        (x := ((p (n + k + 1) : ℕ) : ℝ)) (one_lt_prime_cast (n + k + 1))).sub
      (nontrivial_zero_residue_series_summable
        (x := ((p (n + k) : ℕ) : ℝ)) (one_lt_prime_cast (n + k)))

/-- La somme totale, sur tous les zéros non triviaux, de la contribution d'étape entre deux
nombres premiers canoniques consécutifs se décompose exactement comme la différence des deux
sommes de résidus non triviaux (le canal zéro pur, à chaque nombre premier). -/
theorem tsum_zeroPrimeStepContribution_eq_zero_channel_increment (n k : ℕ) :
    (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, zeroPrimeStepContribution ρ n k)
      = (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
            nontrivialZeroResidueTerm ((p (n + k + 1) : ℕ) : ℝ) ρ)
        - (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
            nontrivialZeroResidueTerm ((p (n + k) : ℕ) : ℝ) ρ) := by
  unfold zeroPrimeStepContribution
  exact
    Summable.tsum_sub
      (nontrivial_zero_residue_series_summable
        (x := ((p (n + k + 1) : ℕ) : ℝ)) (one_lt_prime_cast (n + k + 1)))
      (nontrivial_zero_residue_series_summable
        (x := ((p (n + k) : ℕ) : ℝ)) (one_lt_prime_cast (n + k)))

/-- LE PONT. La somme totale, sur tous les zéros non triviaux de zêta, de la contribution
d'étape entre deux nombres premiers canoniques consécutifs `p (n + k)` et `p (n + k + 1)` est
égale exactement à l'incrément de l'histoire des nombres premiers canonique
(`smoothedVonMangoldtSum`), à l'incrément du fond spectral (`smoothedZeroBackground`) près.
Identité exacte : aucune borne, aucun zéro individuel isolé. -/
theorem tsum_zeroPrimeStepContribution_eq_prime_history_increment (n k : ℕ) :
    (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, zeroPrimeStepContribution ρ n k)
      = (smoothedVonMangoldtSum ((p (n + k + 1) : ℕ) : ℝ)
          - smoothedZeroBackground ((p (n + k + 1) : ℕ) : ℝ))
        - (smoothedVonMangoldtSum ((p (n + k) : ℕ) : ℝ)
          - smoothedZeroBackground ((p (n + k) : ℕ) : ℝ)) := by
  rw [tsum_zeroPrimeStepContribution_eq_zero_channel_increment]
  have hkp1 :
      (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
          nontrivialZeroResidueTerm ((p (n + k + 1) : ℕ) : ℝ) ρ)
        = smoothedVonMangoldtSum ((p (n + k + 1) : ℕ) : ℝ)
          - smoothedZeroBackground ((p (n + k + 1) : ℕ) : ℝ) := by
    rw [← smoothedZeroFormula_sub_background (one_lt_prime_cast (n + k + 1)),
      smoothedZeroFormula_eq_smoothedVonMangoldtSum (one_lt_prime_cast (n + k + 1))]
  have hk :
      (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
          nontrivialZeroResidueTerm ((p (n + k) : ℕ) : ℝ) ρ)
        = smoothedVonMangoldtSum ((p (n + k) : ℕ) : ℝ)
          - smoothedZeroBackground ((p (n + k) : ℕ) : ℝ) := by
    rw [← smoothedZeroFormula_sub_background (one_lt_prime_cast (n + k)),
      smoothedZeroFormula_eq_smoothedVonMangoldtSum (one_lt_prime_cast (n + k))]
  rw [hkp1, hk]

/-- Réarrangement algébrique du pont : l'incrément de l'histoire des nombres premiers canonique
entre deux nombres premiers consécutifs se décompose exactement comme la somme totale de la
contribution d'étape des zéros non triviaux, plus l'incrément du fond spectral. -/
theorem prime_history_increment_eq_tsum_zeroPrimeStepContribution_add_background (n k : ℕ) :
    smoothedVonMangoldtSum ((p (n + k + 1) : ℕ) : ℝ)
        - smoothedVonMangoldtSum ((p (n + k) : ℕ) : ℝ)
      = (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, zeroPrimeStepContribution ρ n k)
        + (smoothedZeroBackground ((p (n + k + 1) : ℕ) : ℝ)
            - smoothedZeroBackground ((p (n + k) : ℕ) : ℝ)) := by
  rw [tsum_zeroPrimeStepContribution_eq_prime_history_increment]
  ring

#print axioms one_lt_prime_cast
#print axioms summable_zeroPrimeStepContribution
#print axioms tsum_zeroPrimeStepContribution_eq_zero_channel_increment
#print axioms tsum_zeroPrimeStepContribution_eq_prime_history_increment
#print axioms prime_history_increment_eq_tsum_zeroPrimeStepContribution_add_background

end RhGap
