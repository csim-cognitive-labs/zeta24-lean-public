/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round26M57PositiveAbelExpansion

/-!
# Tour 10C — coercivité terminale à deux blocs

Le Tour 10B a laissé ouvert le préfixe TERMINAL `P(mx)` du bloc canonique : la coercivité
intérieure (Phase C) ne couvre que les indices strictement intérieurs, et la coercivité D1 du
Tour 10B ne contrôle `P(mx)` que dans l'énergie PROLONGÉE d'un indice, sans pont quantitatif
vers un bloc canonique.

Ce fichier résout le verrou minimal identifié : `blockInnovationPrefix_base_change` (L1),
puis la géométrie de l'extension (`canonical_extension_left_endpoint_le`, L2) — le nouveau
bord gauche `my'` du bloc étendu au paramètre `x' = p(mx+1)` reste TOUJOURS strictement à
l'intérieur de l'ancien bloc (`my' ≤ r`, où `mx = r+1`) — puis la coercivité à DEUX BLOCS du
préfixe terminal (L3, `terminal_prefix_two_block_coercivity`), qui majore `P(mx)^2` par une
combinaison des deux énergies pairwise (bloc initial et bloc étendu), et son corollaire
canonique déchargeant l'hypothèse géométrique (L4).

## Ce qui n'est PAS prouvé

Ce fichier ne construit AUCUN pont quantitatif vers `Subexponential thetaScaleFourMellinEnergy`.
Il ne majore PAS `scaleBlockPairEnergy` ; il majore seulement `P(mx)^2` PAR une combinaison de
deux occurrences de `scaleBlockPairEnergy`, ce qui est la coercivité manquante côté préfixe,
pas encore une borne côté énergie. Aucun usage de `constellation_gaps_pos_iff_critical_line`,
aucune hypothèse de force RH, aucune nouvelle définition de gap ou d'énergie.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## L1 — changement de base du préfixe -/

/-- **Changement de base du préfixe d'innovation.** Le préfixe sur `Ico my k` se scinde en le
préfixe sur `Ico my my'` plus le préfixe sur `Ico my' k`, pour tout bord intermédiaire `my'`
entre `my` et `k`. -/
theorem blockInnovationPrefix_base_change {my my' k : ℕ} (h1 : my ≤ my') (h2 : my' ≤ k) :
    blockInnovationPrefix my k = blockInnovationPrefix my my' + blockInnovationPrefix my' k := by
  unfold blockInnovationPrefix
  exact (Finset.sum_Ico_consecutive innovationJ h1 h2).symm

/-- Le préfixe d'un pas unique est exactement l'innovation en ce point. -/
theorem blockInnovationPrefix_succ_self (my : ℕ) :
    blockInnovationPrefix my (my + 1) = innovationJ my := by
  unfold blockInnovationPrefix
  rw [Finset.sum_Ico_succ_top (le_refl my), Finset.Ico_self, Finset.sum_empty, zero_add]

/-- Forme soustraite du changement de base. -/
theorem blockInnovationPrefix_sub_base {my my' k : ℕ} (h1 : my ≤ my') (h2 : my' ≤ k) :
    blockInnovationPrefix my k - blockInnovationPrefix my' k = blockInnovationPrefix my my' := by
  rw [blockInnovationPrefix_base_change h1 h2]; ring

/-! ## L2 — géométrie de l'extension : le bord gauche reste strictement intérieur -/

/-- **Le nouveau bord gauche de l'extension d'un indice reste à l'intérieur de l'ancien bloc.**
Avec `mx = r + 1`, le paramètre étendu est `x' = p(mx+1) = p(r+2)`. Si `my'` est le bord gauche
canonique associé (caractérisé par le filtre `n < my' ↔ p(n+1) ≤ x'/4`), alors `my' ≤ r` : le
bloc étendu a TOUJOURS un préfixe intérieur non vide se terminant en `r`. C'est le fait
géométrique qui manquait au Tour 10B. -/
theorem canonical_extension_left_endpoint_le {my' r : ℕ} {x' : ℝ}
    (hx' : x' = (p (r + 2) : ℝ))
    (hmy' : ∀ n : ℕ, n < my' ↔ (p (n + 1) : ℝ) ≤ x' / 4) :
    my' ≤ r := by
  by_contra hcon
  push_neg at hcon
  have hmem : (p (r + 1) : ℝ) ≤ x' / 4 := (hmy' r).mp hcon
  have hdouble : p (r + 2) ≤ 2 * p (r + 1) := p_succ_le_two_mul (r + 1)
  have hdoubleR : (p (r + 2) : ℝ) ≤ 2 * (p (r + 1) : ℝ) := by exact_mod_cast hdouble
  have hpos : (0 : ℝ) < (p (r + 1) : ℝ) := by
    have := p_ge_add_two (r + 1)
    have hcast : ((r + 1 + 2 : ℕ) : ℝ) ≤ (p (r + 1) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  rw [hx'] at hmem
  linarith

/-! ## L3 — coercivité terminale à deux blocs -/

/-- **Coercivité terminale à deux blocs (cible du Tour 10C).** Le carré du préfixe terminal du
bloc initial `Ico my (r+1)` est majoré par une combinaison des énergies pairwise du bloc
initial (paramètre `x`) et du bloc étendu `Ico my' (r+2)` (paramètre `x'`), pourvu que le bord
gauche étendu `my'` reste à l'intérieur, `my' ≤ r`. Aucune hypothèse de force RH, aucune borne
uniforme prétendue : c'est une majoration purement géométrique/algébrique. -/
theorem terminal_prefix_two_block_coercivity
    (x x' : ℝ) {my my' r : ℕ}
    (hmy : my ≤ my') (hmy'r : my' ≤ r)
    (hactive : ∀ k, k < r → (p (k + 2) : ℝ) ≤ x)
    (hactive' : ∀ k, k < r + 1 → (p (k + 2) : ℝ) ≤ x') :
    (blockInnovationPrefix my (r + 1)) ^ 2
      ≤ 2 * scaleBlockPairEnergy x my (r + 1)
        + 2 * scaleBlockPairEnergy x' my' (r + 2) := by
  set a := blockInnovationPrefix my my' with ha
  set b := blockInnovationPrefix my' (r + 1) with hb
  have hsplit : blockInnovationPrefix my (r + 1) = a + b :=
    blockInnovationPrefix_base_change hmy (by omega : my' ≤ r + 1)
  have hsq : (blockInnovationPrefix my (r + 1)) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    rw [hsplit]; nlinarith [sq_nonneg (a - b)]
  have hmyr : my ≤ r := le_trans hmy hmy'r
  have ha2 : a ^ 2 ≤ scaleBlockPairEnergy x my (r + 1) := by
    rcases eq_or_lt_of_le hmy with heq | hlt
    · rw [ha, ← heq, blockInnovationPrefix_self]
      have := scaleBlockPairEnergy_nonneg x (by omega : my ≤ r + 1)
      nlinarith
    · obtain ⟨j, hj⟩ : ∃ j, my' = j + 1 := ⟨my' - 1, by omega⟩
      have hjmem : j ∈ Finset.Ico my r := by
        rw [Finset.mem_Ico]; omega
      have := interior_prefix_square_le_scaleBlockPairEnergy x hmyr hactive hjmem
      rw [ha, hj]; exact this
  have hb2 : b ^ 2 ≤ scaleBlockPairEnergy x' my' (r + 2) := by
    have hrmem : r ∈ Finset.Ico my' (r + 1) := by
      rw [Finset.mem_Ico]; omega
    have := interior_prefix_square_le_scaleBlockPairEnergy x'
      (by omega : my' ≤ r + 1) hactive' hrmem
    rw [hb]; exact this
  nlinarith [ha2, hb2, hsq]

/-! ## L4 — corollaire canonique : l'hypothèse géométrique déchargée -/

/-- **Coercivité terminale à deux blocs, forme canonique.** L'hypothèse `my' ≤ r` de L3 est ici
DÉCHARGÉE, non supposée : elle résulte de la caractérisation canonique des bords gauches
(`canonical_extension_left_endpoint_le`, L2) appliquée au paramètre étendu
`x' = p(mx+1) = p(r+2)`. -/
theorem canonical_terminal_prefix_two_block_coercivity
    (x : ℝ) {my my' r : ℕ}
    (hmy : my ≤ my')
    (hactive : ∀ k, k < r → (p (k + 2) : ℝ) ≤ x)
    (hmy' : ∀ n : ℕ, n < my' ↔ (p (n + 1) : ℝ) ≤ (p (r + 2) : ℝ) / 4) :
    (blockInnovationPrefix my (r + 1)) ^ 2
      ≤ 2 * scaleBlockPairEnergy x my (r + 1)
        + 2 * scaleBlockPairEnergy (p (r + 2) : ℝ) my' (r + 2) := by
  have hmy'r : my' ≤ r := canonical_extension_left_endpoint_le rfl hmy'
  -- l'activité du bloc ÉTENDU au paramètre `p(r+2)` n'est pas une hypothèse : elle est
  -- automatique par monotonie stricte de `p`. La laisser en hypothèse rendrait l'énoncé
  -- artificiellement conditionnel.
  have hactive' : ∀ k, k < r + 1 → (p (k + 2) : ℝ) ≤ (p (r + 2) : ℝ) := by
    intro k hk
    exact_mod_cast p_strictMono.monotone (by omega : k + 2 ≤ r + 2)
  exact terminal_prefix_two_block_coercivity x (p (r + 2) : ℝ) hmy hmy'r hactive hactive'

end RhGap

/-!
## Audit d'axiomes — Tour 10C
-/

#print axioms RhGap.blockInnovationPrefix_base_change
#print axioms RhGap.blockInnovationPrefix_succ_self
#print axioms RhGap.blockInnovationPrefix_sub_base
#print axioms RhGap.canonical_extension_left_endpoint_le
#print axioms RhGap.terminal_prefix_two_block_coercivity
#print axioms RhGap.canonical_terminal_prefix_two_block_coercivity
