/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4GrammarVoiceRow

/-!
# Tour 26-B4 — identité de variation discrète et portée exacte de la majoration triangulaire

Ce module poursuit `Round26B4GrammarVoiceRow.lean`. Il compile trois choses :

* (Partie 1) le coefficient de variation discrète du poids grammatical, `grammarVariation`, et
  le fait que ses sommes partielles sont bornées par `2`, UNIFORMÉMENT en `m` et `n` — un simple
  télescopage, conséquence directe de `grammarWeight_mem_neg_one_zero_one` ;
* (Partie 2) la forme linéaire explicite de `grammarVoiceRow`, obtenue à partir de
  `grammarVoiceRow_summation_by_parts` en substituant la définition de `blockZeroContribution`
  et en réidentifiant la somme des variations via le télescopage de la partie 1 ;
* (Partie 3) la majoration triangulaire (Abel) qui en découle, et le constat NÉGATIF qu'elle
  est de la taille triviale : proportionnelle au nombre de colonnes. Rien ici ne bat cette
  taille triviale ; obtenir un gain est un problème OUVERT.

Aucun énoncé ici ne prouve de borne sur `B4`, ne fixe de région sans zéro, ni ne suppose
`Re ρ = 1/2` ou la simplicité des zéros. Aucun paramètre libre.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-! ## 1. Le coefficient de variation discrète et ses sommes partielles bornées -/

/-- Coefficient de variation discrète : différence première du poids grammatical. -/
def grammarVariation (n i : ℕ) : ℤ := grammarWeight n (i + 1) - grammarWeight n i

/-- **(1a)** Télescopage pur des sommes partielles de la variation. -/
theorem grammarVariation_partial_sum (n m : ℕ) :
    ∑ i ∈ Finset.range m, grammarVariation n i = grammarWeight n m - grammarWeight n 0 :=
  Finset.sum_range_sub (fun i => grammarWeight n i) m

/-- **(1b)** Les sommes partielles de la variation sont bornées par `2`, UNIFORMÉMENT en `m` et
`n` — c'est le seul énoncé de contrôle que la partie 1 fournit ; il ne dit rien sur la taille
individuelle de la ligne `grammarVoiceRow` (voir partie 3). -/
theorem grammarVariation_partial_sum_abs_le (n m : ℕ) :
    |∑ i ∈ Finset.range m, grammarVariation n i| ≤ 2 := by
  rw [grammarVariation_partial_sum]
  rcases grammarWeight_mem_neg_one_zero_one n m with hm | hm | hm <;>
    rcases grammarWeight_mem_neg_one_zero_one n 0 with h0 | h0 | h0 <;>
      simp [hm, h0]

/-- **(1c)** Chaque variation individuelle est bornée par `2`. -/
theorem grammarVariation_abs_le_two (n i : ℕ) : |grammarVariation n i| ≤ 2 := by
  unfold grammarVariation
  rcases grammarWeight_mem_neg_one_zero_one n (i + 1) with h1 | h1 | h1 <;>
    rcases grammarWeight_mem_neg_one_zero_one n i with h0 | h0 | h0 <;>
      simp [h1, h0]

/-! ## 2. La forme linéaire explicite de la ligne grammaire-voix -/

/-- **(2)** Forme linéaire explicite de `grammarVoiceRow` : un terme de bord de sortie
(pondéré par le poids en `K - 1`), moins une somme de termes intérieurs pondérés par la
variation discrète, moins un terme de bord d'entrée (pondéré par le poids en `0`). Obtenue
purement algébriquement à partir de `grammarVoiceRow_summation_by_parts`, sans hypothèse `1 ≤
K` : elle tient aussi en `K = 0` et `K = 1` (`K - 1` est la soustraction tronquée de `ℕ`, et
`grammarVariation_partial_sum` est elle-même valable pour tout `m`, y compris `m = 0`). -/
theorem grammarVoiceRow_linear_form
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    grammarVoiceRow ρ n K
      = (grammarWeight n (K - 1) : ℂ) * nontrivialZeroResidueTerm (p (n + K)) ρ
        - ∑ i ∈ Finset.range (K - 1),
            (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ
        - (grammarWeight n 0 : ℂ) * nontrivialZeroResidueTerm (p n) ρ := by
  have h := grammarVoiceRow_summation_by_parts ρ n K
  unfold blockZeroContribution at h
  have hvar : ∀ i : ℕ,
      (grammarVariation n i : ℂ) = (grammarWeight n (i + 1) : ℂ) - (grammarWeight n i : ℂ) := by
    intro i; unfold grammarVariation; push_cast; ring
  have hsplit :
      ∑ i ∈ Finset.range (K - 1),
        ((grammarWeight n (i + 1) : ℂ) - (grammarWeight n i : ℂ))
          * (nontrivialZeroResidueTerm (p (n + (i + 1))) ρ
              - nontrivialZeroResidueTerm (p n) ρ)
      = (∑ i ∈ Finset.range (K - 1),
            (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ)
        - (∑ i ∈ Finset.range (K - 1), (grammarVariation n i : ℂ))
            * nontrivialZeroResidueTerm (p n) ρ := by
    have step1 :
        ∑ i ∈ Finset.range (K - 1),
          ((grammarWeight n (i + 1) : ℂ) - (grammarWeight n i : ℂ))
            * (nontrivialZeroResidueTerm (p (n + (i + 1))) ρ
                - nontrivialZeroResidueTerm (p n) ρ)
        = ∑ i ∈ Finset.range (K - 1),
            ((grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ
              - (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p n) ρ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hvar i, mul_sub]
      rfl
    rw [step1, Finset.sum_sub_distrib, Finset.sum_mul]
  have hpartial : (∑ i ∈ Finset.range (K - 1), (grammarVariation n i : ℤ))
      = grammarWeight n (K - 1) - grammarWeight n 0 := grammarVariation_partial_sum n (K - 1)
  have hpartialC : (∑ i ∈ Finset.range (K - 1), (grammarVariation n i : ℂ))
      = (grammarWeight n (K - 1) : ℂ) - (grammarWeight n 0 : ℂ) := by
    have hcast := congrArg (fun z : ℤ => (z : ℂ)) hpartial
    push_cast at hcast
    exact hcast
  rw [h, hsplit, hpartialC]
  ring

/-! ## 3. La majoration triangulaire (Abel) et sa portée exacte -/

/-- Majoration en valeur absolue du poids grammatical, comme entier. -/
private theorem grammarWeight_abs_le_one (n k : ℕ) : |grammarWeight n k| ≤ 1 := by
  rcases grammarWeight_mem_neg_one_zero_one n k with h | h | h <;> simp [h]

/-- **(3a)** Majoration triangulaire de la forme linéaire : borne d'Abel obtenue en appliquant
l'inégalité triangulaire terme à terme à `grammarVoiceRow_linear_form`. -/
theorem grammarVoiceRow_norm_le
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    ‖grammarVoiceRow ρ n K‖
      ≤ ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖
        + (∑ i ∈ Finset.range (K - 1),
             2 * ‖nontrivialZeroResidueTerm (p (n + i + 1)) ρ‖)
        + ‖nontrivialZeroResidueTerm (p n) ρ‖ := by
  rw [grammarVoiceRow_linear_form]
  set A : ℂ := (grammarWeight n (K - 1) : ℂ) * nontrivialZeroResidueTerm (p (n + K)) ρ with hA
  set B : ℂ := ∑ i ∈ Finset.range (K - 1),
      (grammarVariation n i : ℂ) * nontrivialZeroResidueTerm (p (n + i + 1)) ρ with hB
  set C : ℂ := (grammarWeight n 0 : ℂ) * nontrivialZeroResidueTerm (p n) ρ with hC
  have e1 : ‖A‖ ≤ ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖ := by
    rw [hA, norm_mul, Complex.norm_intCast]
    have h1 : |(grammarWeight n (K - 1) : ℝ)| ≤ 1 := by
      exact_mod_cast grammarWeight_abs_le_one n (K - 1)
    calc |(grammarWeight n (K - 1) : ℝ)| * ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖
        ≤ 1 * ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖ := one_mul _
  have e2 : ‖B‖
      ≤ ∑ i ∈ Finset.range (K - 1), 2 * ‖nontrivialZeroResidueTerm (p (n + i + 1)) ρ‖ := by
    rw [hB]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_mul, Complex.norm_intCast]
    have h2 : |(grammarVariation n i : ℝ)| ≤ 2 := by
      exact_mod_cast grammarVariation_abs_le_two n i
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have e3 : ‖C‖ ≤ ‖nontrivialZeroResidueTerm (p n) ρ‖ := by
    rw [hC, norm_mul, Complex.norm_intCast]
    have h0 : |(grammarWeight n 0 : ℝ)| ≤ 1 := by
      exact_mod_cast grammarWeight_abs_le_one n 0
    calc |(grammarWeight n 0 : ℝ)| * ‖nontrivialZeroResidueTerm (p n) ρ‖
        ≤ 1 * ‖nontrivialZeroResidueTerm (p n) ρ‖ :=
          mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
      _ = ‖nontrivialZeroResidueTerm (p n) ρ‖ := one_mul _
  have t1 : ‖A - B - C‖ ≤ ‖A - B‖ + ‖C‖ := norm_sub_le (A - B) C
  have t2 : ‖A - B‖ ≤ ‖A‖ + ‖B‖ := norm_sub_le A B
  linarith

/-- **(3b) — Portée exacte de la majoration.** La borne triangulaire ci-dessus est
proportionnelle au NOMBRE de colonnes : si tous les termes individuels sont majorés par `M`,
elle vaut au plus `(2*K + 2) * M`. Elle n'apporte donc AUCUN gain par rapport à la taille
triviale de la ligne (une somme de `K` termes chacun majoré par `2*M`), et ne peut PAS fournir
de borne `B4`. Les sommes partielles bornées par `2` de la partie 1 (uniformes en `m` et `n`)
ne changent rien à ce constat : elles bornent le COEFFICIENT de variation, pas le nombre de
colonnes qui apparaissent dans la somme d'Abel. Obtenir une majoration meilleure que cette
taille triviale reste un problème OUVERT ; ce module ne l'atteint pas. -/
theorem grammarVoiceRow_norm_le_trivial_size
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) (M : ℝ)
    (hM : ∀ m ≤ K, ‖nontrivialZeroResidueTerm (p (n + m)) ρ‖ ≤ M) :
    ‖grammarVoiceRow ρ n K‖ ≤ (2 * K + 2) * M := by
  have hMnonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Nat.zero_le K))
  have hbound := grammarVoiceRow_norm_le ρ n K
  have hK : ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖ ≤ M := hM K le_rfl
  have h0 : ‖nontrivialZeroResidueTerm (p n) ρ‖ ≤ M := by
    have := hM 0 (Nat.zero_le K); simpa using this
  have hsum :
      (∑ i ∈ Finset.range (K - 1), 2 * ‖nontrivialZeroResidueTerm (p (n + i + 1)) ρ‖)
        ≤ ∑ _i ∈ Finset.range (K - 1), 2 * M := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hiK : i + 1 ≤ K := by
      have := Finset.mem_range.mp hi
      omega
    have hle : n + i + 1 = n + (i + 1) := by omega
    rw [hle]
    exact mul_le_mul_of_nonneg_left (hM (i + 1) hiK) (by norm_num)
  have hsum' : (∑ _i ∈ Finset.range (K - 1), (2 : ℝ) * M) = (K - 1 : ℕ) * (2 * M) := by
    rw [Finset.sum_const, Finset.card_range]
    ring
  have hcard : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
    have : (K - 1 : ℕ) ≤ K := Nat.sub_le K 1
    exact_mod_cast this
  calc ‖grammarVoiceRow ρ n K‖
      ≤ ‖nontrivialZeroResidueTerm (p (n + K)) ρ‖
          + (∑ i ∈ Finset.range (K - 1), 2 * ‖nontrivialZeroResidueTerm (p (n + i + 1)) ρ‖)
          + ‖nontrivialZeroResidueTerm (p n) ρ‖ := hbound
    _ ≤ M + (∑ _i ∈ Finset.range (K - 1), (2 : ℝ) * M) + M := by
        gcongr
    _ = M + (K - 1 : ℕ) * (2 * M) + M := by rw [hsum']
    _ ≤ M + (K : ℝ) * (2 * M) + M := by
        gcongr
    _ = (2 * K + 2) * M := by ring

end RhGap
