/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4DiscreteVariationIdentity

/-!
# Tour 26-B4 — la véritable identité d'Abel : sommes partielles de la variation, pas des
coefficients

`grammarVoiceRow_norm_le_trivial_size` (`Round26B4DiscreteVariationIdentity.lean`) majore la
somme intérieure de `grammarVoiceRow_linear_form` en appliquant l'inégalité triangulaire terme à
terme : chaque coefficient `grammarVariation n i` est majoré par `2`
(`grammarVariation_abs_le_two`), ce qui produit une borne proportionnelle au NOMBRE de
colonnes, `(2K+2)*M`. Ce module reprend la
MÊME somme intérieure et lui applique une VRAIE sommation par parties (Abel), au niveau du
coefficient `grammarVariation` lui-même, pour faire apparaître non pas les coefficients mais
leurs SOMMES PARTIELLES — l'objet que `grammarVariation_partial_sum_abs_le` majore
UNIFORMÉMENT par `2`, indépendamment du nombre de colonnes. C'est cette majoration, jusqu'ici
compilée mais inutilisée, que ce module met effectivement au travail.

Contenu :

* (§1) l'identité de sommation par parties EXACTE de la somme intérieure, obtenue via
  `Finset.sum_range_by_parts` de Mathlib en instanciant `f` sur les termes individuels de Perron
  et `g` sur le coefficient de variation `grammarVariation` (casté en `ℂ`) — car dans
  `Finset.sum_range_by_parts f g n`, ce sont les sommes partielles de `g`, pas de `f`, qui
  apparaissent au membre de droite ;
* (§2) l'identification EXACTE de chaque différence d'Abel `f (i+1) - f i` à l'objet déjà
  canonique `zeroPrimeStepContribution`, sans nouvelle définition ;
* (§3) la majoration en norme qui en résulte, où le facteur `2` multiplie désormais une VARIATION
  TOTALE (une somme de `‖zeroPrimeStepContribution ρ n (i+1)‖`), pas le nombre de colonnes ;
* (§4) la même majoration recombinée avec `grammarVoiceRow_linear_form` pour couvrir la ligne
  `grammarVoiceRow` complète.

Ce que ce module NE prouve PAS : que cette nouvelle majoration est meilleure que la taille
triviale `(2K+2)*M` de `grammarVoiceRow_norm_le_trivial_size`. Comparer une variation totale
`∑ ‖zeroPrimeStepContribution ρ n (i+1)‖` à `K*M` est un problème OUVERT, non tranché ici, dans
un sens ou dans l'autre. Aucun énoncé ici ne prouve de borne sur `B4`, ne fixe de région sans
zéro, ni ne suppose `Re ρ = 1/2` ou la simplicité des zéros. Aucun paramètre libre.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-! ## 1. La sommation par parties EXACTE, exposant les sommes partielles de la variation -/

/-- **(§1)** Sommation par parties exacte de la somme intérieure de
`grammarVoiceRow_linear_form`, obtenue en instanciant `Finset.sum_range_by_parts` avec
`f i := nontrivialZeroResidueTerm (p (n+i+1)) ρ` (les termes individuels, NON sommés par
parties) et `g i := (grammarVariation n i : ℂ)` (le coefficient, dont ce sont les sommes
partielles qui apparaissent au membre de droite). Convention d'indices : `N - 1` est la
soustraction tronquée de `ℕ`, exactement celle produite par `Finset.sum_range_by_parts` ;
l'identité tient pour tout `N`, y compris `N = 0`, SANS hypothèse. -/
theorem grammarVoiceRow_inner_sum_by_parts
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n N : ℕ) :
    ∑ i ∈ Finset.range N,
        (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ
      = nontrivialZeroResidueTerm (p (n + (N - 1) + 1)) ρ
          * (∑ j ∈ Finset.range N, (grammarVariation n j : ℂ))
        - ∑ i ∈ Finset.range (N - 1),
            (nontrivialZeroResidueTerm (p (n + (i + 1) + 1)) ρ
                - nontrivialZeroResidueTerm (p (n + i + 1)) ρ)
              * (∑ j ∈ Finset.range (i + 1), (grammarVariation n j : ℂ)) := by
  have h := Finset.sum_range_by_parts
    (fun i => nontrivialZeroResidueTerm (p (n + i + 1)) ρ)
    (fun i => (grammarVariation n i : ℂ)) N
  simp only [smul_eq_mul] at h
  rw [show (∑ i ∈ Finset.range N,
        (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ)
      = ∑ i ∈ Finset.range N,
          nontrivialZeroResidueTerm (p (n + i + 1)) ρ * (grammarVariation n i : ℂ) from
    Finset.sum_congr rfl (fun i _ => mul_comm _ _)]
  exact h

/-- **(§1, N = 0)** Cas dégénéré `N = 0` : les deux membres sont nuls, sans hypothèse. -/
theorem grammarVoiceRow_inner_sum_by_parts_zero
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) :
    ∑ i ∈ Finset.range 0,
        (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ
      = nontrivialZeroResidueTerm (p (n + (0 - 1) + 1)) ρ
          * (∑ j ∈ Finset.range 0, (grammarVariation n j : ℂ))
        - ∑ i ∈ Finset.range (0 - 1),
            (nontrivialZeroResidueTerm (p (n + (i + 1) + 1)) ρ
                - nontrivialZeroResidueTerm (p (n + i + 1)) ρ)
              * (∑ j ∈ Finset.range (i + 1), (grammarVariation n j : ℂ)) :=
  grammarVoiceRow_inner_sum_by_parts ρ n 0

/-- **(§1, N = 1)** Cas `N = 1` : sans hypothèse. -/
theorem grammarVoiceRow_inner_sum_by_parts_one
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) :
    ∑ i ∈ Finset.range 1,
        (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ
      = nontrivialZeroResidueTerm (p (n + (1 - 1) + 1)) ρ
          * (∑ j ∈ Finset.range 1, (grammarVariation n j : ℂ))
        - ∑ i ∈ Finset.range (1 - 1),
            (nontrivialZeroResidueTerm (p (n + (i + 1) + 1)) ρ
                - nontrivialZeroResidueTerm (p (n + i + 1)) ρ)
              * (∑ j ∈ Finset.range (i + 1), (grammarVariation n j : ℂ)) :=
  grammarVoiceRow_inner_sum_by_parts ρ n 1

/-! ## 2. Les différences d'Abel sont exactement `zeroPrimeStepContribution` -/

/-- **(§2)** Chaque différence d'Abel apparue dans `grammarVoiceRow_inner_sum_by_parts` est
EXACTEMENT l'objet canonique `zeroPrimeStepContribution` — aucune nouvelle définition. -/
theorem abel_difference_eq_zeroPrimeStepContribution
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n i : ℕ) :
    nontrivialZeroResidueTerm (p (n + (i + 1) + 1)) ρ
        - nontrivialZeroResidueTerm (p (n + i + 1)) ρ
      = zeroPrimeStepContribution ρ n (i + 1) := by
  unfold zeroPrimeStepContribution
  congr 2

/-- **(§2)** Version substituée de `grammarVoiceRow_inner_sum_by_parts`, avec les différences
d'Abel réexprimées via `zeroPrimeStepContribution`. -/
theorem grammarVoiceRow_inner_sum_by_parts_step
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n N : ℕ) :
    ∑ i ∈ Finset.range N,
        (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ
      = nontrivialZeroResidueTerm (p (n + (N - 1) + 1)) ρ
          * (∑ j ∈ Finset.range N, (grammarVariation n j : ℂ))
        - ∑ i ∈ Finset.range (N - 1),
            zeroPrimeStepContribution ρ n (i + 1)
              * (∑ j ∈ Finset.range (i + 1), (grammarVariation n j : ℂ)) := by
  rw [grammarVoiceRow_inner_sum_by_parts]
  simp only [abel_difference_eq_zeroPrimeStepContribution]

/-! ## 3. La majoration en norme : le `2` multiplie une variation totale -/

/-- Les sommes partielles de `grammarVariation`, casté en `ℂ`, sont majorées en norme par `2` —
transcription complexe de `grammarVariation_partial_sum_abs_le`. -/
private theorem grammarVariation_partial_sum_norm_le
    (n m : ℕ) : ‖(∑ j ∈ Finset.range m, (grammarVariation n j : ℂ))‖ ≤ 2 := by
  have hcast : (∑ j ∈ Finset.range m, (grammarVariation n j : ℂ))
      = ((∑ j ∈ Finset.range m, grammarVariation n j : ℤ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_intCast]
  exact_mod_cast grammarVariation_partial_sum_abs_le n m

/-- **(§3) — la véritable majoration d'Abel.** La somme intérieure est majorée par `2` fois une
VARIATION TOTALE (une somme de `‖zeroPrimeStepContribution ρ n (i+1)‖`), et non par `2` fois le
nombre de colonnes multiplié par une taille uniforme : c'est le contraste exact avec
`grammarVoiceRow_norm_le_trivial_size`. Aucune comparaison n'est faite ici entre cette variation
totale et la taille triviale `K*M` : c'est un problème OUVERT. -/
theorem grammarVoiceRow_inner_sum_norm_le
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n N : ℕ) :
    ‖∑ i ∈ Finset.range N,
        (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ‖
      ≤ 2 * ‖nontrivialZeroResidueTerm (p (n + (N - 1) + 1)) ρ‖
          + 2 * ∑ i ∈ Finset.range (N - 1), ‖zeroPrimeStepContribution ρ n (i + 1)‖ := by
  rw [grammarVoiceRow_inner_sum_by_parts_step]
  set A : ℂ := nontrivialZeroResidueTerm (p (n + (N - 1) + 1)) ρ with hA
  set GN : ℂ := ∑ j ∈ Finset.range N, (grammarVariation n j : ℂ) with hGN
  set B : ℂ := ∑ i ∈ Finset.range (N - 1),
      zeroPrimeStepContribution ρ n (i + 1)
        * (∑ j ∈ Finset.range (i + 1), (grammarVariation n j : ℂ)) with hB
  have e1 : ‖A * GN‖ ≤ 2 * ‖A‖ := by
    rw [norm_mul]
    have hGNb : ‖GN‖ ≤ 2 := grammarVariation_partial_sum_norm_le n N
    calc ‖A‖ * ‖GN‖ ≤ ‖A‖ * 2 := mul_le_mul_of_nonneg_left hGNb (norm_nonneg _)
      _ = 2 * ‖A‖ := by ring
  have e2 : ‖B‖ ≤ 2 * ∑ i ∈ Finset.range (N - 1), ‖zeroPrimeStepContribution ρ n (i + 1)‖ := by
    rw [hB]
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [norm_mul]
    have hGib : ‖(∑ j ∈ Finset.range (i + 1), (grammarVariation n j : ℂ))‖ ≤ 2 :=
      grammarVariation_partial_sum_norm_le n (i + 1)
    calc ‖zeroPrimeStepContribution ρ n (i + 1)‖
          * ‖(∑ j ∈ Finset.range (i + 1), (grammarVariation n j : ℂ))‖
        ≤ ‖zeroPrimeStepContribution ρ n (i + 1)‖ * 2 :=
          mul_le_mul_of_nonneg_left hGib (norm_nonneg _)
      _ = 2 * ‖zeroPrimeStepContribution ρ n (i + 1)‖ := by ring
  have t : ‖A * GN - B‖ ≤ ‖A * GN‖ + ‖B‖ := norm_sub_le _ _
  linarith

/-! ## 4. Recombinaison avec la ligne complète -/

/-- Majoration de `‖(grammarWeight n k : ℂ) * z‖` par `‖z‖`, réutilisée pour les deux termes de
bord — même contenu que le lemme privé de `Round26B4DiscreteVariationIdentity.lean`, inaccessible
depuis ce fichier. -/
private theorem weight_term_norm_le (n k : ℕ) (z : ℂ) :
    ‖(grammarWeight n k : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_intCast]
  have h1 : |(grammarWeight n k : ℝ)| ≤ 1 := by
    rcases grammarWeight_mem_neg_one_zero_one n k with h | h | h <;>
      simp [h]
  calc |(grammarWeight n k : ℝ)| * ‖z‖ ≤ 1 * ‖z‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖z‖ := one_mul _

/-- **(§4) — la véritable majoration d'Abel pour la ligne complète.** Recombine
`grammarVoiceRow_linear_form` avec `grammarVoiceRow_inner_sum_norm_le` : la somme intérieure de la
ligne complète est majorée par une variation totale plutôt que par le nombre de colonnes. Les
deux termes de bord restent majorés comme dans `grammarVoiceRow_norm_le`. Aucune comparaison
n'est faite ici avec la taille triviale : c'est un problème OUVERT. -/
theorem grammarVoiceRow_norm_le_true_abel
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    ‖grammarVoiceRow ρ n K‖
      ≤ ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖
        + (2 * ‖nontrivialZeroResidueTerm (p (n + (K - 1 - 1) + 1)) ρ‖
            + 2 * ∑ i ∈ Finset.range (K - 1 - 1), ‖zeroPrimeStepContribution ρ n (i + 1)‖)
        + ‖nontrivialZeroResidueTerm (p n) ρ‖ := by
  rw [grammarVoiceRow_linear_form]
  have e1 : ‖(grammarWeight n (K - 1) : ℂ) * nontrivialZeroResidueTerm (p (n + K)) ρ‖
      ≤ ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖ := weight_term_norm_le n (K - 1) _
  have e2 : ‖∑ i ∈ Finset.range (K - 1),
        (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ‖
      ≤ 2 * ‖nontrivialZeroResidueTerm (p (n + (K - 1 - 1) + 1)) ρ‖
          + 2 * ∑ i ∈ Finset.range (K - 1 - 1), ‖zeroPrimeStepContribution ρ n (i + 1)‖ :=
    grammarVoiceRow_inner_sum_norm_le ρ n (K - 1)
  have e3 : ‖(grammarWeight n 0 : ℂ) * nontrivialZeroResidueTerm (p n) ρ‖
      ≤ ‖nontrivialZeroResidueTerm (p n) ρ‖ := weight_term_norm_le n 0 _
  set A : ℂ := (grammarWeight n (K - 1) : ℂ) * nontrivialZeroResidueTerm (p (n + K)) ρ
  set B : ℂ := ∑ i ∈ Finset.range (K - 1),
      (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ
  set C : ℂ := (grammarWeight n 0 : ℂ) * nontrivialZeroResidueTerm (p n) ρ
  have t1 : ‖A - B - C‖ ≤ ‖A - B‖ + ‖C‖ := norm_sub_le (A - B) C
  have t2 : ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
  linarith

end RhGap
