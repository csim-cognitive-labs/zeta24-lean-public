/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DKCombinedChannelNoCancellation
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Tour 10CV / Round 26-DL — `χ₃` concret, pont grammatical, et sélection de parité

Ce module ferme le dernier maillon algébrique entre la grammaire `1/5 mod 6` et le canal
différentiel de Dirichlet.

* `chi3` est le caractère quadratique modulo `3` à valeurs complexes, c'est-à-dire un
  `DirichletCharacter ℂ 3` non trivial construit depuis `quadraticChar (ZMod 3)`.
* `chi3_natCast_p_eq_sigma` est le pont : sur les premiers canoniques `p n` avec `2 ≤ n`,
  le caractère de Dirichlet coïncide EXACTEMENT avec le signe grammatical `sigma n` de
  `Round26DF`.  Les deux objets, construits indépendamment dans le dépôt et jamais reliés,
  sont le même.
* `combined_parity_selection` est le mécanisme de la tour : le poids `(1 + χ(p)^m)/2` du
  canal combiné vaut `1` pour tous les étages quand `χ(p) = 1`, mais s'annule sur les
  étages IMPAIRS quand `χ(p) = -1`.  L'étage `m = 1` disparaît donc exactement sur l'état
  `5 mod 6`.
* `sourceOneSectors_eq_half_global_add_chi3` et
  `combinedChannel_m_one_weight_eq_source_one_sectors` traduisent cela dans la grammaire :
  le poids d'étage `1` du canal combiné est exactement `τ11 + τ15`, c'est-à-dire
  `(G + C₃)/2`, les secteurs d'état source `1`.

Ce qui N'EST PAS démontré ici, et n'est utilisé nulle part : la continuation analytique du
canal premier tordu sous `Re s = 1`, et l'analyticité de sa correction `m ≥ 2` sur
`Re s > 1/2`.  Tant que ces deux pièces manquent, la localisation du pôle dans
`τ11 + τ15` reste une conséquence de la structure des coefficients, pas un théorème
analytique.
-/

open Complex
open scoped BigOperators

noncomputable section

namespace RhGap

/-! ### Le caractère quadratique modulo 3, à valeurs complexes -/

/-- Le caractère de Dirichlet non trivial modulo `3`, à valeurs complexes. -/
noncomputable def chi3 : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

@[simp] theorem chi3_apply_zero : chi3 0 = 0 := by
  simp [chi3, MulChar.ringHomComp, quadraticChar, quadraticCharFun]

@[simp] theorem chi3_apply_one : chi3 1 = 1 := by
  simp [chi3, MulChar.ringHomComp, quadraticChar, quadraticCharFun]

@[simp] theorem chi3_apply_two : chi3 2 = -1 := by
  have h : quadraticCharFun (ZMod 3) 2 = -1 := by decide
  simp [chi3, MulChar.ringHomComp, quadraticChar, h]

/-- `chi3` est non trivial : c'est l'hypothèse dont `Round26DK` a besoin. -/
theorem chi3_ne_one : chi3 ≠ 1 := by
  intro h
  have h2 : chi3 2 = (1 : DirichletCharacter ℂ 3) 2 := by rw [h]
  rw [chi3_apply_two] at h2
  have hunit : IsUnit (2 : ZMod 3) := by decide
  rw [MulChar.one_apply hunit] at h2
  norm_num at h2

/-! ### Le pont : le caractère de Dirichlet EST le signe grammatical -/

/-- Réduction modulo `3` d'un premier canonique depuis son état modulo `6`. -/
theorem p_natCast_zmod_three {n : ℕ} (hn : 2 ≤ n) :
    ((p n : ℕ) : ZMod 3) = 1 ∨ ((p n : ℕ) : ZMod 3) = 2 := by
  have h := prime_mod6_state hn
  have hmod : ((p n : ℕ) : ZMod 3) = ((p n % 3 : ℕ) : ZMod 3) := by
    rw [ZMod.natCast_mod]
  rcases h with h | h
  · left
    have h3 : p n % 3 = 1 := by omega
    rw [hmod, h3]
    norm_num
  · right
    have h3 : p n % 3 = 2 := by omega
    rw [hmod, h3]
    norm_num

/-- **Pont.**  Sur les premiers canoniques, le caractère de Dirichlet `χ₃` et le signe
grammatical `sigma` de `Round26DF` sont exactement le même objet.  Ils avaient été
construits indépendamment dans le dépôt et n'avaient jamais été identifiés. -/
theorem chi3_natCast_p_eq_sigma {n : ℕ} (hn : 2 ≤ n) :
    chi3 ((p n : ℕ) : ZMod 3) = (sigma n : ℂ) := by
  have h6 := prime_mod6_state hn
  have h3 := p_natCast_zmod_three hn
  have hsig : sigma n = if p n % 6 = 5 then -1 else 1 := by
    unfold sigma phi grammarPotentialV2
    by_cases h : p n % 6 = 5 <;> simp [h] <;> norm_num
  rcases h6 with h6 | h6
  · have h3' : ((p n : ℕ) : ZMod 3) = 1 := by
      rcases h3 with h | h
      · exact h
      · exfalso
        have hmod : ((p n : ℕ) : ZMod 3) = ((p n % 3 : ℕ) : ZMod 3) := by rw [ZMod.natCast_mod]
        have h1 : p n % 3 = 1 := by omega
        rw [hmod, h1] at h
        exact absurd h (by decide)
    rw [h3', chi3_apply_one, hsig]
    have : p n % 6 ≠ 5 := by omega
    simp [this]
  · have h3' : ((p n : ℕ) : ZMod 3) = 2 := by
      rcases h3 with h | h
      · exfalso
        have hmod : ((p n : ℕ) : ZMod 3) = ((p n % 3 : ℕ) : ZMod 3) := by rw [ZMod.natCast_mod]
        have h1 : p n % 3 = 2 := by omega
        rw [hmod, h1] at h
        exact absurd h (by decide)
      · exact h
    rw [h3', chi3_apply_two, hsig]
    simp [h6]

/-! ### La sélection de parité : l'étage `m = 1` disparaît sur l'état `5 mod 6` -/

/-- Le poids du canal combiné à l'étage `m` pour un caractère de valeur `1` : tous les
étages survivent. -/
theorem combined_weight_of_chi_one (m : ℕ) : (1 + (1 : ℂ) ^ m) / 2 = 1 := by
  simp

/-- **Sélection de parité.**  Le poids du canal combiné à l'étage `m` pour un caractère de
valeur `-1` vaut `1` aux étages pairs et `0` aux étages impairs.  L'étage `m = 1` est donc
exactement supprimé. -/
theorem combined_weight_of_chi_neg_one (m : ℕ) :
    (1 + (-1 : ℂ) ^ m) / 2 = if Even m then 1 else 0 := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, if_pos hm]; norm_num
  · rw [hm.neg_one_pow, if_neg (Nat.not_even_iff_odd.mpr hm)]; norm_num

/-- L'étage `m = 1` du canal combiné est supprimé exactement quand le caractère vaut `-1`. -/
theorem combined_weight_m_one_of_chi_neg_one : (1 + (-1 : ℂ) ^ 1) / 2 = 0 := by norm_num

/-! ### Traduction grammaticale : l'étage `1` porte les secteurs d'état source `1` -/

/-- Les deux secteurs d'état source `1` forment exactement la demi-somme de la coordonnée
globale et de la coordonnée différentielle. -/
theorem sourceOneSectors_eq_half_global_add_chi3 (v : Transform6 → ℂ) :
    v Transform6.tau11 + v Transform6.tau15
      = (sectorGlobalCoord v + sectorChi3Coord v) / 2 := by
  unfold sectorGlobalCoord sectorChi3Coord
  ring

/-- **Localisation grammaticale du poids d'étage `1`.**  Le poids `(1 + σ n)/2` du canal
combiné à l'étage `1` est exactement la somme des deux indicateurs de secteur d'état source
`1`.  Un zéro de `ζ` à droite, dont `Round26DK` garantit qu'il laisse un pôle simple dans le
canal combiné, ne peut donc être porté que par la direction `τ11 + τ15 = (G + C₃)/2` —
sous réserve de la continuation analytique du canal tordu, qui n'est PAS démontrée ici. -/
theorem combinedChannel_m_one_weight_eq_source_one_sectors {n : ℕ} (hn : 2 ≤ n) :
    (1 + sigma n) / 2
      = grammarTransformIndicator Transform6.tau11 n
        + grammarTransformIndicator Transform6.tau15 n := by
  rw [grammarTransformIndicator_tau11_walsh hn, grammarTransformIndicator_tau15_walsh hn]
  ring

/-! ### Le canal combiné concret -/

/-- Le canal combiné de la grammaire : `-(ζ · L(·,χ₃))'/(ζ · L(·,χ₃))`, dont la série de
Dirichlet pour `Re s > 1` porte le poids `(1 + χ₃(p)^m)` à l'étage `m`. -/
noncomputable def grammarCombinedChannel (s : ℂ) : ℂ :=
  -logDeriv (fun z => riemannZeta z * DirichletCharacter.LFunction chi3 z) s

/-- **Pôle simple du canal combiné concret.**  Instanciation de `Round26DK` sur `χ₃`.
Aucune non-annulation de `L(·,χ₃)` en `ρ` n'est supposée : un zéro éventuel de `L` en `ρ`
renforcerait le pôle au lieu de l'annuler. -/
theorem meromorphicOrderAt_grammarCombinedChannel_zero
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) :
    meromorphicOrderAt grammarCombinedChannel ρ = ((-1 : ℤ) : WithTop ℤ) :=
  meromorphicOrderAt_combinedChannel_eq_neg_one chi3_ne_one hρ

end RhGap
