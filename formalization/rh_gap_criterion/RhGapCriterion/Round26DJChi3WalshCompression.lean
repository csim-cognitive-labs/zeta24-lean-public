/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26DIChi3SpectralSeparation

/-!
# Tour 10CV / Round 26-DJ — la grammaire première EST le système binaire `χ₃`

Ce module ne produit aucun objet nouveau.  Il démontre que les règles grammaticales que le
programme traitait séparément — le potentiel d'état, le cobord, l'indicateur de changement,
le signe adjacent, les quatre secteurs — sont **quatre fonctions du seul caractère**
`σ n = χ₃(p n) = 1 - 2·φ n` et de son décalé `σ (n+1)` :

```text
niveau       σ n
dérivée      (σ n - σ (n+1)) / 2        =  φ (n+1) - φ n        = cobord
autocorr.    σ n · σ (n+1)              =  1 - 2·cross n        = signe adjacent
```

et les quatre secteurs sont la base de Walsh associée :

```text
τ11 = (1 + σn)(1 + σn₁)/4     τ15 = (1 + σn)(1 - σn₁)/4
τ51 = (1 - σn)(1 + σn₁)/4     τ55 = (1 - σn)(1 - σn₁)/4
```

Le théorème central `grammarSectorIndicator_spectral_coords` calcule d'un coup les quatre
coordonnées spectrales du vecteur indicateur réalisé :

```text
global = 1        χ₃ = σn        cobord = (σn - σn₁)/2        cross = (1 - σn·σn₁)/2
```

Conséquence immédiate et exacte : la coordonnée cobord se télescope, donc ses sommes
partielles sont bornées par `1` — ce qui explique algébriquement le contrôle que
`Round26DE` établissait analytiquement.  Les directions « niveau » et « cobord » ne sont
donc PAS deux phénomènes de contrôle indépendants : c'est un caractère et sa dérivée
discrète.

Aucune borne sur les sommes partielles de `σ` elle-même, ni sur celles de l'autocorrélation
`σn·σn₁`, n'est démontrée ou supposée ici.  L'autocorrélation adjacente est mesurée NON
contrôlée (`Σ = -23084` sur `148930` paires, soit `-0.155·N`) et devient la direction
résiduelle du verrou.
-/

open Real Complex Filter
open scoped Topology BigOperators

noncomputable section

namespace RhGap

/-! ### Le potentiel, le cobord et le changement sont des fonctions de `σ` -/

/-- Le potentiel d'état est exactement la demi-différence à `1` du caractère. -/
theorem phi_eq_half_one_sub_sigma (n : ℕ) : phi n = (1 - sigma n) / 2 := by
  unfold sigma
  ring

/-- **Dérivée discrète.**  Le cobord grammatical est exactement la demi-différence des
valeurs adjacentes du caractère. -/
theorem coboundary_eq_half_sigma_sub (n : ℕ) :
    phi (n + 1) - phi n = (sigma n - sigma (n + 1)) / 2 := by
  rw [phi_eq_half_one_sub_sigma, phi_eq_half_one_sub_sigma]
  ring

/-- **Autocorrélation adjacente.**  L'indicateur de changement est exactement la
demi-différence à `1` du produit adjacent du caractère.  Réécriture de
`Round26DF.one_sub_two_cross_eq_sigma_mul`. -/
theorem cross_eq_half_one_sub_sigma_mul {n : ℕ} (hn : 2 ≤ n) :
    cross n = (1 - sigma n * sigma (n + 1)) / 2 := by
  have h := one_sub_two_cross_eq_sigma_mul hn
  linarith

/-! ### Le cobord se télescope exactement -/

/-- Le cobord grammatical se télescope : sa somme partielle ne dépend que des deux
extrémités. -/
theorem sum_coboundary_telescope {M N : ℕ} (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ico M N, (phi (n + 1) - phi n) = (sigma M - sigma N) / 2 := by
  rw [Finset.sum_Ico_eq_sub _ hMN, Finset.sum_range_sub phi, Finset.sum_range_sub phi]
  simp only [phi_eq_half_one_sub_sigma]
  ring

/-- `σ` ne prend que les valeurs `1` et `-1`. -/
theorem sigma_eq_one_or_neg_one (n : ℕ) : sigma n = 1 ∨ sigma n = -1 := by
  unfold sigma phi grammarPotentialV2
  by_cases h : p n % 6 = 5
  · right; simp [h]; norm_num
  · left; simp [h]

theorem abs_sigma (n : ℕ) : |sigma n| = 1 := by
  rcases sigma_eq_one_or_neg_one n with h | h <;> simp [h]

/-- **Conséquence exacte du télescopage.**  Les sommes partielles du cobord grammatical
sont bornées par `1`, uniformément en `M` et `N`.  C'est l'explication algébrique du
contrôle que `Round26DE` obtenait analytiquement. -/
theorem abs_sum_coboundary_le_one {M N : ℕ} (hMN : M ≤ N) :
    |∑ n ∈ Finset.Ico M N, (phi (n + 1) - phi n)| ≤ 1 := by
  rw [sum_coboundary_telescope hMN]
  rcases sigma_eq_one_or_neg_one M with hM | hM <;>
    rcases sigma_eq_one_or_neg_one N with hN | hN <;>
      rw [hM, hN] <;> norm_num

/-! ### Les quatre secteurs sont la base de Walsh de `(σn, σn₁)` -/

theorem grammarTransformIndicator_tau11_walsh {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau11 n
      = (1 + sigma n) * (1 + sigma (n + 1)) / 4 := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (le_trans hn (Nat.le_succ n))
  unfold grammarTransformIndicator sigma phi grammarPotentialV2 transformOf
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> simp [hs, ht] <;> norm_num

theorem grammarTransformIndicator_tau15_walsh {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau15 n
      = (1 + sigma n) * (1 - sigma (n + 1)) / 4 := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (le_trans hn (Nat.le_succ n))
  unfold grammarTransformIndicator sigma phi grammarPotentialV2 transformOf
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> simp [hs, ht] <;> norm_num

theorem grammarTransformIndicator_tau51_walsh {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau51 n
      = (1 - sigma n) * (1 + sigma (n + 1)) / 4 := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (le_trans hn (Nat.le_succ n))
  unfold grammarTransformIndicator sigma phi grammarPotentialV2 transformOf
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> simp [hs, ht] <;> norm_num

theorem grammarTransformIndicator_tau55_walsh {n : ℕ} (hn : 2 ≤ n) :
    grammarTransformIndicator Transform6.tau55 n
      = (1 - sigma n) * (1 - sigma (n + 1)) / 4 := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (le_trans hn (Nat.le_succ n))
  unfold grammarTransformIndicator sigma phi grammarPotentialV2 transformOf
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> simp [hs, ht] <;> norm_num

/-! ### Les quatre coordonnées spectrales du vecteur indicateur réalisé -/

/-- **Compression.**  Les quatre coordonnées spectrales du vecteur indicateur grammatical
sont exactement `1`, le caractère, sa dérivée discrète, et son autocorrélation adjacente.
Les règles que le programme traitait séparément sont donc les quatre composantes de Walsh
d'un unique système binaire. -/
theorem grammarSectorIndicator_spectral_coords {n : ℕ} (hn : 2 ≤ n) :
    sectorGlobalCoord (fun τ => (grammarTransformIndicator τ n : ℂ)) = 1
      ∧ sectorChi3Coord (fun τ => (grammarTransformIndicator τ n : ℂ)) = (sigma n : ℂ)
      ∧ sectorCoboundaryCoord (fun τ => (grammarTransformIndicator τ n : ℂ))
          = ((sigma n - sigma (n + 1)) / 2 : ℝ)
      ∧ sectorCrossCoord (fun τ => (grammarTransformIndicator τ n : ℂ))
          = ((1 - sigma n * sigma (n + 1)) / 2 : ℝ) := by
  have h11 := grammarTransformIndicator_tau11_walsh hn
  have h15 := grammarTransformIndicator_tau15_walsh hn
  have h51 := grammarTransformIndicator_tau51_walsh hn
  have h55 := grammarTransformIndicator_tau55_walsh hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sectorGlobalCoord, h11, h15, h51, h55]
    push_cast
    ring
  · simp only [sectorChi3Coord, h11, h15, h51, h55]
    push_cast
    ring
  · simp only [sectorCoboundaryCoord, h15, h51]
    push_cast
    ring
  · simp only [sectorCrossCoord, h15, h51]
    push_cast
    ring

end RhGap
