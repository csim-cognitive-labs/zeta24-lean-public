/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DLChi3CharacterBridge
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Tour 10CV / Round 26-DM — `Z + X` comme théorème, et la sélection de parité du caractère

`Round26DK` obtient le pôle simple du canal combiné en travaillant directement sur
`logDeriv (ζ · L)`.  Ce module démontre que ce canal EST bien la somme `Z + X` annoncée, et
qu'il est la série de Dirichlet de von Mangoldt tordue additivement par `χ₃` :

```text
grammarCombinedChannel s = -ζ'/ζ (s)  +  -L'/L (s, χ₃)          Re s > 1
                         = Σ_n Λ(n) (1 + χ₃(n)) n^(-s)
```

Le mécanisme de la tour devient alors une propriété du caractère seul :

```text
χ₃(p) =  1   ⇒  1 + χ₃(p^m) = 2   pour tout m       tous les étages survivent
χ₃(p) = -1   ⇒  1 + χ₃(p^m) = 0   pour m impair     l'étage m = 1 est supprimé
```

Combiné au pont `Round26DL.chi3_natCast_p_eq_sigma`, cela dit exactement : l'étage `m = 1`
du canal combiné ne charge que les premiers d'état `1 mod 6`, c'est-à-dire les secteurs
`τ11 + τ15 = (G + C₃)/2`.

Reste NON démontré et utilisé nulle part : l'analyticité de la partie `m ≥ 2` du canal
combiné sur `Re s > 1/2`, sans laquelle la localisation du pôle de `Round26DK` dans
l'étage `m = 1` n'est pas encore un théorème analytique.
-/

open Complex ArithmeticFunction
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ### Le canal combiné est bien `Z + X` -/

/-- `ζ` et `L(·,χ₃)` sont non nulles et dérivables pour `Re s > 1`, donc la dérivée
logarithmique du produit se scinde. -/
theorem grammarCombinedChannel_eq_sum_logDeriv {s : ℂ} (hs : 1 < s.re) :
    grammarCombinedChannel s
      = -logDeriv riemannZeta s + -logDeriv (DirichletCharacter.LFunction chi3) s := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hL : DirichletCharacter.LFunction chi3 s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re chi3 (.inl chi3_ne_one) hs.le
  have hdζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hdL : DifferentiableAt ℂ (DirichletCharacter.LFunction chi3) s :=
    (DirichletCharacter.differentiable_LFunction chi3_ne_one) s
  unfold grammarCombinedChannel
  rw [logDeriv_mul s hζ hL hdζ hdL]
  ring

/-! ### Sélection de parité au niveau du caractère -/

/-- Si le caractère vaut `1` en `a`, tous les étages de la tour survivent. -/
theorem one_add_chi3_pow_of_one {a : ZMod 3} (ha : chi3 a = 1) (m : ℕ) :
    1 + chi3 (a ^ m) = 2 := by
  rw [map_pow, ha, one_pow]
  norm_num

/-- **Suppression de l'étage impair.**  Si le caractère vaut `-1` en `a`, tous les étages
IMPAIRS de la tour sont exactement supprimés — en particulier l'étage `m = 1`. -/
theorem one_add_chi3_pow_eq_zero_of_neg_one {a : ZMod 3} (ha : chi3 a = -1)
    {m : ℕ} (hm : Odd m) :
    1 + chi3 (a ^ m) = 0 := by
  rw [map_pow, ha, hm.neg_one_pow]
  norm_num

/-- Les étages pairs survivent avec le poids plein, quel que soit le caractère non nul. -/
theorem one_add_chi3_pow_of_neg_one_even {a : ZMod 3} (ha : chi3 a = -1)
    {m : ℕ} (hm : Even m) :
    1 + chi3 (a ^ m) = 2 := by
  rw [map_pow, ha, hm.neg_one_pow]
  norm_num

/-! ### Traduction sur les premiers canoniques -/

/-- **L'étage `m = 1` ne charge que l'état `1 mod 6`.**  Sur un premier canonique d'état
`5 mod 6`, le poids combiné de tout étage impair est nul. -/
theorem one_add_chi3_p_pow_eq_zero_of_state_five
    {n : ℕ} (hn : 2 ≤ n) (h5 : p n % 6 = 5) {m : ℕ} (hm : Odd m) :
    1 + chi3 ((((p n : ℕ) : ZMod 3)) ^ m) = 0 := by
  refine one_add_chi3_pow_eq_zero_of_neg_one ?_ hm
  rw [chi3_natCast_p_eq_sigma hn]
  have : sigma n = -1 := by
    unfold sigma phi grammarPotentialV2
    simp [h5]
    norm_num
  rw [this]
  norm_num

/-- Sur un premier canonique d'état `1 mod 6`, tous les étages portent le poids plein. -/
theorem one_add_chi3_p_pow_of_state_one
    {n : ℕ} (hn : 2 ≤ n) (h1 : p n % 6 = 1) (m : ℕ) :
    1 + chi3 ((((p n : ℕ) : ZMod 3)) ^ m) = 2 := by
  refine one_add_chi3_pow_of_one ?_ m
  rw [chi3_natCast_p_eq_sigma hn]
  have : sigma n = 1 := by
    unfold sigma phi grammarPotentialV2
    have h5 : p n % 6 ≠ 5 := by omega
    simp [h5]
  rw [this]
  norm_num

/-- **Le poids combiné d'étage `1` est exactement le double du poids des secteurs d'état
source `1`.**  Version quantitative de `Round26DL.combinedChannel_m_one_weight_eq_source_one_sectors`
au niveau du caractère de Dirichlet lui-même. -/
theorem one_add_chi3_p_eq_two_mul_source_one_weight {n : ℕ} (hn : 2 ≤ n) :
    1 + chi3 (((p n : ℕ) : ZMod 3))
      = 2 * ((grammarTransformIndicator Transform6.tau11 n : ℂ)
              + (grammarTransformIndicator Transform6.tau15 n : ℂ)) := by
  rw [chi3_natCast_p_eq_sigma hn]
  have h := combinedChannel_m_one_weight_eq_source_one_sectors hn
  have hC : ((1 + sigma n) / 2 : ℝ)
      = ((grammarTransformIndicator Transform6.tau11 n : ℝ)
          + (grammarTransformIndicator Transform6.tau15 n : ℝ)) := h
  have := congrArg (fun x : ℝ => (x : ℂ)) hC
  push_cast at this
  linear_combination 2 * this

/-! ### Localisation du pôle dans l'étage `m = 1`

Le théorème suivant est la reprise exacte de l'argument de `Round26CP` sur le canal
combiné.  L'entrée analytique manquante n'est PAS cachée : elle est portée par les
hypothèses `hsplit` et `hTail`, qui nomment précisément ce qui reste à construire — une
décomposition du canal combiné en son étage `m = 1` et une queue `m ≥ 2` analytique en `ρ`.
C'est l'analogue tordu de ce que `Round26CO` compile pour le canal non tordu.  Tant que
cette décomposition n'est pas construite, la localisation reste conditionnelle. -/

/-- **Localisation conditionnelle.**  Si le canal combiné se décompose en un étage `m = 1`
et une queue `m ≥ 2` analytique en `ρ`, alors en tout zéro de `ζ` c'est l'étage `m = 1` qui
porte le pôle simple, quelle que soit la multiplicité du zéro et qu'il y ait ou non un zéro
simultané de `L(·,χ₃)`. -/
theorem meromorphicOrderAt_combined_m_one_level_eq_neg_one
    {ρ : ℂ} (hρ : riemannZeta ρ = 0)
    {level tail : ℂ → ℂ}
    (hsplit : ∀ s, grammarCombinedChannel s = level s + tail s)
    (hTail : AnalyticAt ℂ tail ρ) :
    meromorphicOrderAt level ρ = ((-1 : ℤ) : WithTop ℤ) := by
  have hcomb : meromorphicOrderAt grammarCombinedChannel ρ = ((-1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_grammarCombinedChannel_zero hρ
  have htailord : 0 ≤ meromorphicOrderAt (fun z => -tail z) ρ :=
    hTail.neg.meromorphicOrderAt_nonneg
  have hlt : meromorphicOrderAt grammarCombinedChannel ρ
      < meromorphicOrderAt (fun z => -tail z) ρ := by
    rw [hcomb]
    exact lt_of_lt_of_le (by decide) htailord
  have hadd :=
    meromorphicOrderAt_add_eq_left_of_lt
      (f₁ := grammarCombinedChannel) (f₂ := fun z : ℂ => -tail z)
      hTail.neg.meromorphicAt hlt
  have hfun : (grammarCombinedChannel + fun z : ℂ => -tail z) = level := by
    funext z
    show grammarCombinedChannel z + -tail z = level z
    rw [hsplit z]
    ring
  rw [hfun] at hadd
  exact hadd.trans hcomb

end RhGap
