/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26B4OrderedConstellationView
import RhGapCriterion.Round26B4RealOrderedBlockCarrier

/-!
# Tour 26-B4 — première fonctionnelle grammaire-voix sur les lignes complexes individuelles

Ce module définit la PREMIÈRE fonctionnelle canonique couplant la grammaire compilée
(`stateWeight`, `signed_change_eq` de `Round26B4RealOrderedBlockCarrier.lean`) à la voix
individuelle d'un zéro (`zeroPrimeStepContribution` de
`Round26B4ConstellationRefinementTable.lean`), sur les LIGNES COMPLEXES ÉTIQUETÉES — pas sur
une projection collective. On établit son comportement algébrique EXACT :

* (A) le poids grammatical canonique par colonne, ré-exprimé via `signed_change_eq`, et sa
  plage de valeurs `{-1, 0, 1}` ;
* (B) la fonctionnelle `grammarVoiceRow` sur une ligne complexe individuelle et sa récursion ;
* (C) sa loi de conjugaison EXACTE : `grammarVoiceRow` est conjugate-ÉQUIVARIANTE, ce qui ne
  rend PAS la ligne réelle et n'identifie PAS `ρ` à son conjugué ;
* (D) le contre-test par permutation de colonnes à MARGINALES CONSERVÉES (même multiset de
  poids, même multiset d'incréments, seul l'appariement change) ;
* (E) l'identité algébrique EXACTE de la différence sous transposition de deux colonnes — le
  cœur du contre-test — et ses deux classifications exactes (différence non nulle si poids ET
  incréments diffèrent tous deux ; égalité si l'un des deux coïncide) ;
* (F) la non-constance EFFECTIVE du poids grammatical sur des colonnes canoniques réelles,
  ce qui rend l'hypothèse de poids de (E) satisfiable — SANS jamais prouver la non-constance
  des incréments, laissée en hypothèse ;
* (G) une sommation par parties EXACTE qui montre que le poids CONSTANT fait dégénérer la
  fonctionnelle en une pure différence de bord.

Aucun énoncé ici ne prouve de borne sur `B4`, aucune sensibilité à l'ordre n'est établie SANS
hypothèse supplémentaire, et rien ici ne concerne RH. Aucun paramètre libre, aucune nouvelle
grammaire, aucune hypothèse `Re ρ = 1/2`, aucune hypothèse de simplicité des zéros.
-/

noncomputable section

open Complex Finset

namespace RhGap

/-! ## A. Le poids grammatical canonique -/

/-- Poids grammatical canonique de la colonne `k` du bloc commençant en `n` : le changement
signé d'état de bord au pas réel `p (n+k) → p (n+k+1)`. Aucun paramètre libre. -/
def grammarWeight (n k : ℕ) : ℤ :=
  stateWeight (p (n + k + 1) % 6) - stateWeight (p (n + k) % 6)

/-- **(A1)** Le poids grammatical coïncide, dès que `2 ≤ n + k`, avec la différence indicatrice
de familles `4`/`2` fournie par `signed_change_eq`. -/
theorem grammarWeight_eq_family_signed (n k : ℕ) (h : 2 ≤ n + k) :
    grammarWeight n k
      = (if gnat (n + k) % 6 = 4 then (1 : ℤ) else 0)
        - (if gnat (n + k) % 6 = 2 then (1 : ℤ) else 0) := by
  unfold grammarWeight
  exact signed_change_eq (n + k) h

/-- **(A2)** Le poids grammatical prend toujours l'une des trois valeurs `-1`, `0`, `1`. -/
theorem grammarWeight_mem_neg_one_zero_one (n k : ℕ) :
    grammarWeight n k = -1 ∨ grammarWeight n k = 0 ∨ grammarWeight n k = 1 := by
  unfold grammarWeight stateWeight
  split_ifs <;> omega

/-! ## B. La fonctionnelle sur les lignes complexes individuelles -/

/-- Terme de colonne `k` de la voix grammaticale : le poids grammatical (réel, entier) contre
la contribution individuelle exacte du zéro `ρ` sur la transition première `p(n+k) →
p(n+k+1)`. -/
noncomputable def grammarVoiceStep
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) : ℂ :=
  (grammarWeight n k : ℂ) * zeroPrimeStepContribution ρ n k

/-- La fonctionnelle grammaire-voix sur la ligne individuelle complexe de `ρ` : somme des
termes de colonne sur les `K` premières transitions du bloc commençant en `n`. -/
noncomputable def grammarVoiceRow
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) : ℂ :=
  ∑ k ∈ Finset.range K, grammarVoiceStep ρ n k

/-- **(B1)** Ligne vide : somme nulle. -/
theorem grammarVoiceRow_zero (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n : ℕ) :
    grammarVoiceRow ρ n 0 = 0 := by
  unfold grammarVoiceRow
  simp

/-- **(B2)** Récursion de la ligne : un pas de plus ajoute exactement un terme de colonne. -/
theorem grammarVoiceRow_succ (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    grammarVoiceRow ρ n (K + 1) = grammarVoiceRow ρ n K + grammarVoiceStep ρ n K := by
  unfold grammarVoiceRow
  rw [Finset.sum_range_succ]

/-! ## C. Loi de conjugaison exacte — ÉQUIVARIANCE, pas réalité

Les trois théorèmes suivants prouvent que `grammarVoiceRow` se CONJUGUE exactement quand `ρ`
est remplacé par `conjugateMate ρ`. C'est une équivariance sous conjugaison, PAS un énoncé de
réalité de la ligne individuelle : `grammarVoiceRow ρ n K` n'est en général pas réel, et
`ρ ≠ conjugateMate ρ` (`conjugateMate_ne_self`) reste vrai — les deux lignes restent deux objets
complexes distincts, liés par conjugaison, non identifiés. -/

/-- **(C1)** La contribution individuelle de colonne se conjugue exactement sous
`conjugateMate`. -/
theorem zeroPrimeStepContribution_conjugateMate
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) :
    zeroPrimeStepContribution (conjugateMate ρ) n k
      = (starRingEnd ℂ) (zeroPrimeStepContribution ρ n k) := by
  have hx1 : (0 : ℝ) < (p (n + k + 1) : ℝ) :=
    by exact_mod_cast lt_of_lt_of_le (by norm_num) (two_le_p (n + k + 1))
  have hx0 : (0 : ℝ) < (p (n + k) : ℝ) :=
    by exact_mod_cast lt_of_lt_of_le (by norm_num) (two_le_p (n + k))
  unfold zeroPrimeStepContribution
  rw [nontrivialZeroResidueTerm_conjugateMate hx1 ρ,
      nontrivialZeroResidueTerm_conjugateMate hx0 ρ, map_sub]

/-- **(C2)** Le terme de colonne de la voix grammaticale se conjugue exactement sous
`conjugateMate` : le poids grammatical, cast entier, est fixé par la conjugaison. -/
theorem grammarVoiceStep_conjugateMate
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) :
    grammarVoiceStep (conjugateMate ρ) n k
      = (starRingEnd ℂ) (grammarVoiceStep ρ n k) := by
  unfold grammarVoiceStep
  rw [zeroPrimeStepContribution_conjugateMate ρ n k, map_mul, map_intCast]

/-- **(C3)** La ligne complète de la voix grammaticale se conjugue exactement sous
`conjugateMate` : équivariance sous conjugaison, PAS réalité de la ligne individuelle, et PAS
identification de `ρ` à `conjugateMate ρ`. -/
theorem grammarVoiceRow_conjugateMate
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    grammarVoiceRow (conjugateMate ρ) n K = (starRingEnd ℂ) (grammarVoiceRow ρ n K) := by
  unfold grammarVoiceRow
  rw [map_sum]
  exact Finset.sum_congr rfl (fun k _ => grammarVoiceStep_conjugateMate ρ n k)

/-! ## D. Version `Fin K` et permutation de colonnes à marginales conservées -/

/-- Présentation de la ligne sur `Fin K` (utile pour parler de permutations). -/
noncomputable def grammarVoiceRowFin
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) : ℂ :=
  ∑ k : Fin K, (grammarWeight n k.1 : ℂ) * zeroPrimeStepContribution ρ n k.1

/-- Ligne permutée : le poids reste attaché à sa colonne `k`, mais la contribution
individuelle qui lui est appariée provient de la colonne `σ k`. Même ensemble de colonnes,
même multiset de poids, même multiset d'incréments — seul l'appariement change. -/
noncomputable def grammarVoiceRowPerm
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) (σ : Equiv.Perm (Fin K)) : ℂ :=
  ∑ k : Fin K, (grammarWeight n k.1 : ℂ) * zeroPrimeStepContribution ρ n (σ k).1

/-- **(D1)** La présentation `Fin K` coïncide avec la ligne `grammarVoiceRow` sur `range K`. -/
theorem grammarVoiceRowFin_eq_grammarVoiceRow
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    grammarVoiceRowFin ρ n K = grammarVoiceRow ρ n K := by
  unfold grammarVoiceRowFin grammarVoiceRow grammarVoiceStep
  exact Fin.sum_univ_eq_sum_range
    (fun k => (grammarWeight n k : ℂ) * zeroPrimeStepContribution ρ n k) K

/-- **(D2)** La permutation identité restitue exactement la ligne non permutée. -/
theorem grammarVoiceRowPerm_id
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    grammarVoiceRowPerm ρ n K (Equiv.refl (Fin K)) = grammarVoiceRowFin ρ n K := by
  unfold grammarVoiceRowPerm grammarVoiceRowFin
  rfl

/-- **(D3a)** Marginale conservée : le multiset des incréments individuels par colonne, sommé,
est inchangé par n'importe quelle permutation des colonnes. -/
theorem perm_preserves_increment_multiset_sum
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) (σ : Equiv.Perm (Fin K)) :
    ∑ k : Fin K, zeroPrimeStepContribution ρ n (σ k).1
      = ∑ k : Fin K, zeroPrimeStepContribution ρ n k.1 :=
  Equiv.sum_comp σ (fun k : Fin K => zeroPrimeStepContribution ρ n k.1)

/-- **(D3b)** Marginale conservée : le multiset des poids grammaticaux, sommé sur les colonnes,
est inchangé par n'importe quelle permutation des colonnes (car les poids ne sont pas
eux-mêmes déplacés — cette identité est ici la marginale triviale, incluse pour compléter le
constat de conservation des deux marginales). -/
theorem perm_preserves_weight_multiset_sum
    (n K : ℕ) (σ : Equiv.Perm (Fin K)) :
    ∑ k : Fin K, grammarWeight n (σ k).1 = ∑ k : Fin K, grammarWeight n k.1 :=
  Equiv.sum_comp σ (fun k : Fin K => grammarWeight n k.1)

/-! ## E. L'identité exacte de transposition de deux colonnes -/

/-- **(E1) — le cœur du contre-test.** La différence entre la ligne non permutée et la ligne
permutée par la transposition `swap i j` est EXACTEMENT le produit de la différence des deux
poids par la différence des deux incréments. Énoncé algébrique pur, sans aucune interprétation
supplémentaire. -/
theorem grammarVoiceRow_swap_diff
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) (i j : Fin K) (hij : i ≠ j) :
    grammarVoiceRowFin ρ n K - grammarVoiceRowPerm ρ n K (Equiv.swap i j)
      = ((grammarWeight n i.1 : ℂ) - (grammarWeight n j.1 : ℂ))
        * (zeroPrimeStepContribution ρ n i.1 - zeroPrimeStepContribution ρ n j.1) := by
  unfold grammarVoiceRowFin grammarVoiceRowPerm
  rw [← Finset.sum_sub_distrib]
  have hsupp :
      ∑ k : Fin K, ((grammarWeight n k.1 : ℂ) * zeroPrimeStepContribution ρ n k.1
        - (grammarWeight n k.1 : ℂ) * zeroPrimeStepContribution ρ n (Equiv.swap i j k).1)
        = ∑ k ∈ ({i, j} : Finset (Fin K)),
            ((grammarWeight n k.1 : ℂ) * zeroPrimeStepContribution ρ n k.1
              - (grammarWeight n k.1 : ℂ)
                * zeroPrimeStepContribution ρ n (Equiv.swap i j k).1) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    push Not at hk
    rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
    ring
  rw [hsupp, Finset.sum_pair hij]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- **(E2)** Classification exacte : si les deux poids diffèrent ET les deux incréments
diffèrent, la ligne n'est PAS invariante par la transposition. -/
theorem grammarVoiceRow_swap_ne_of_weights_and_increments_ne
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) (i j : Fin K) (hij : i ≠ j)
    (hw : grammarWeight n i.1 ≠ grammarWeight n j.1)
    (hd : zeroPrimeStepContribution ρ n i.1 ≠ zeroPrimeStepContribution ρ n j.1) :
    grammarVoiceRowFin ρ n K ≠ grammarVoiceRowPerm ρ n K (Equiv.swap i j) := by
  intro heq
  have hdiff := grammarVoiceRow_swap_diff ρ n K i j hij
  rw [heq, sub_self] at hdiff
  have hwc : (grammarWeight n i.1 : ℂ) - (grammarWeight n j.1 : ℂ) ≠ 0 := by
    intro h
    exact hw (by exact_mod_cast sub_eq_zero.mp h)
  have hdc : zeroPrimeStepContribution ρ n i.1 - zeroPrimeStepContribution ρ n j.1 ≠ 0 :=
    sub_ne_zero.mpr hd
  exact (mul_ne_zero hwc hdc) hdiff.symm

/-- **(E3)** Classification exacte : si les deux poids coïncident OU les deux incréments
coïncident, la ligne EST invariante par la transposition. -/
theorem grammarVoiceRow_swap_eq_of_weights_eq_or_increments_eq
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) (i j : Fin K)
    (h : grammarWeight n i.1 = grammarWeight n j.1
      ∨ zeroPrimeStepContribution ρ n i.1 = zeroPrimeStepContribution ρ n j.1) :
    grammarVoiceRowFin ρ n K = grammarVoiceRowPerm ρ n K (Equiv.swap i j) := by
  rcases eq_or_ne i j with hij | hij
  · subst hij
    rw [Equiv.swap_self]
    exact (grammarVoiceRowPerm_id ρ n K).symm
  · have hdiff := grammarVoiceRow_swap_diff ρ n K i j hij
    rcases h with hw | hd
    · rw [hw, sub_self, zero_mul] at hdiff
      exact sub_eq_zero.mp hdiff
    · rw [hd, sub_self, mul_zero] at hdiff
      exact sub_eq_zero.mp hdiff

/-! ## F. Non-constance effective du poids sur des colonnes canoniques réelles -/

/-- **(F1)** Valeur explicite du poids en `(n, k) = (2, 0)`, calculée à partir des vrais
premiers `p 2 = 5`, `p 3 = 7`. -/
theorem grammarWeight_two_zero : grammarWeight 2 0 = -1 := by
  unfold grammarWeight stateWeight
  norm_num [p_two, p_three]

/-- **(F2)** Valeur explicite du poids en `(n, k) = (2, 1)`, calculée à partir des vrais
premiers `p 3 = 7`, `p 4 = 11`. -/
theorem grammarWeight_two_one : grammarWeight 2 1 = 1 := by
  unfold grammarWeight stateWeight
  norm_num [p_three, p_four]

/-- **(F3)** Le poids grammatical n'est PAS constant : il existe des colonnes canoniques
réelles où il prend des valeurs distinctes. Ceci rend l'hypothèse de poids `hw` de (E2)
satisfiable par de vraies colonnes. **L'hypothèse d'incréments `hd` de (E2) n'est PAS prouvée
ici et reste une hypothèse.** -/
theorem grammarWeight_not_constant : ∃ n i j : ℕ, grammarWeight n i ≠ grammarWeight n j :=
  ⟨2, 0, 1, by rw [grammarWeight_two_zero, grammarWeight_two_one]; norm_num⟩

/-! ## G. Sommation par parties — diagnostic de dégénérescence -/

/-- **(G1)** Sommation par parties EXACTE de la ligne grammaire-voix : forme obtenue via
`Finset.sum_range_by_parts` de Mathlib (convention `zsmul`, convertie via `zsmul_eq_mul`), avec
les sommes partielles de `zeroPrimeStepContribution` réidentifiées à `blockZeroContribution`
par `row_telescoping`. -/
theorem grammarVoiceRow_summation_by_parts
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    grammarVoiceRow ρ n K
      = (grammarWeight n (K - 1) : ℂ) * blockZeroContribution ρ n K
        - ∑ i ∈ Finset.range (K - 1),
            ((grammarWeight n (i + 1) : ℂ) - (grammarWeight n i : ℂ))
              * blockZeroContribution ρ n (i + 1) := by
  have h := Finset.sum_range_by_parts (fun i => grammarWeight n i)
    (fun i => zeroPrimeStepContribution ρ n i) K
  simp only [zsmul_eq_mul, Int.cast_sub] at h
  have hlhs : grammarVoiceRow ρ n K
      = ∑ i ∈ Finset.range K, (grammarWeight n i : ℂ) * zeroPrimeStepContribution ρ n i := rfl
  rw [hlhs, h]
  simp only [row_telescoping]

/-- **(G2) Corollaire de dégénérescence.** Un poids grammatical CONSTANT sur toutes les
colonnes `k < K` fait collapser la fonctionnelle en une pure différence de bord : les valeurs
intérieures `blockZeroContribution ρ n (i+1)` n'apparaissent qu'à travers les différences
premières du poids, qui s'annulent toutes. Ceci montre ce que l'identité (G1) donne dans ce
cas, sans affirmation sur l'existence ou non d'une borne nouvelle. -/
theorem grammarVoiceRow_boundary_only_of_constant_weight
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) (c : ℤ)
    (hconst : ∀ k < K, grammarWeight n k = c) :
    grammarVoiceRow ρ n K = (c : ℂ) * blockZeroContribution ρ n K := by
  induction K with
  | zero =>
      rw [grammarVoiceRow_zero]
      have h0 : blockZeroContribution ρ n 0 = 0 := by unfold blockZeroContribution; simp
      rw [h0]; ring
  | succ K ih =>
      have hK : grammarWeight n K = c := hconst K (Nat.lt_succ_self K)
      have hprev : ∀ k < K, grammarWeight n k = c := fun k hk => hconst k (by omega)
      rw [grammarVoiceRow_succ, ih hprev]
      unfold grammarVoiceStep
      rw [hK]
      have heq : blockZeroContribution ρ n (K + 1)
          = blockZeroContribution ρ n K + zeroPrimeStepContribution ρ n K := by
        have hs := blockZeroContribution_step ρ n K
        have hstep : zeroPrimeStepContribution ρ n K
            = nontrivialZeroResidueTerm (p (n + K + 1)) ρ
              - nontrivialZeroResidueTerm (p (n + K)) ρ := rfl
        rw [hstep]
        linear_combination hs
      rw [heq]
      ring

end RhGap
