/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Fable 5
-/
import RhGapCriterion.TransformDecomposition
import RhGapCriterion.Round26B4PrimeGapExactMellinFullSandwich
import RhGapCriterion.Round26B4ReflectedPairLabelledTransport

/-!
# Round 26DF — soudure (welding) du recentrage de Chebyshev à la grammaire mod 6

Ce module ne construit AUCUN objet nouveau : il compose exclusivement des actifs déjà
compilés dans le dépôt (`primeGapMidpointError`, `enumeration_bookkeeping`, `θm_succ`,
`gap_transition_residue_exists`, `lifted_gap_coboundary_v2`,
`chebyshev_theta_at_prime_eq_left_add_right_add_rest`) pour établir un fait de structure
qui n'était pas encore énoncé explicitement : **l'incrément de l'erreur de Chebyshev au
point milieu de chaque écart premier est une fonction LOCALE (ne dépendant que de deux
transitions grammaticales consécutives), pas une fonction du chemin entier.**

## Ce que chaque cible prouve

* **CIBLE 1** (`primeGapMidpointError_succ_sub`) — la partie cumulative de `θ` se télescope
  EXACTEMENT entre deux erreurs au milieu consécutives : `E (n+1) - E n` ne dépend que de
  `g n`, `g (n+1)` et `log (p (n+1))`. C'est le gain structurel clé de ce module : l'erreur
  au milieu cumule sur toute l'histoire premiè re dans sa définition (`θ(p n)` est une somme
  de `n+1` logarithmes), mais son INCRÉMENT ne l'est plus — il redevient purement local.
* **CIBLE 2** (`gap_eq_six_mul_add_cross_add_coboundary`) — le gap premier `g n` se relève
  exactement au-dessus de sa transition mod 6 : `3 · cross n` plus un cobord de potentiel
  borné `φ(n+1) − φ(n)`, à un multiple entier de 6 près (réutilisation directe de
  `gap_transition_residue_exists` / `lifted_gap_coboundary_v2`, Round 15/19).
* **CIBLE 3** (`primeGapMidpointError_succ_sub_grammar`) — composition de 1 et 2 : le MÊME
  incrément local s'écrit entièrement en coordonnées de grammaire (deux indicateurs de
  changement `cross n`, `cross (n+1)`, un cobord de potentiel télescopé `φ(n+2) − φ(n)`, et
  deux lifts entiers).
* **CIBLE 4** (`one_sub_two_cross_eq_sigma_mul`, `prod_one_sub_two_cross`,
  `abs_prod_one_sub_two_cross`) — **rigidité de bloc de module EXACTEMENT 1** : le canal de
  changement d'état `1 − 2·cross n` (à valeurs `±1`) se télescope MULTIPLICATIVEMENT sur
  n'importe quel intervalle `[M, N)` en `σ(M) · σ(N)`, où `σ = 1 − 2φ` est le signe du
  potentiel. Le produit de tous les facteurs intermédiaires vaut exactement `±1` — ce n'est
  PAS une borne asymptotique, c'est une identité de télescopage EXACTE valable à toute
  longueur d'intervalle.
* **CIBLE 5** (`primeGapMidpointError_eq_left_right_rest`) — la MÊME quantité réelle
  `primeGapMidpointError j` admet une seconde décomposition exacte, purement côté zéros,
  via `chebyshev_theta_at_prime_eq_left_add_right_add_rest` (paire réfléchie-conjuguée de
  même hauteur `ρ`, `1 − conj ρ`) : LEFT + RIGHT + REST.

## Note anti-circularité explicite (LOCK-H)

L'étape suivante *naturelle* serait de comparer le transport multiplicatif grammatical de
CIBLE 4 (module EXACTEMENT 1 sur tout `[M,N)`) au transport multiplicatif du côté zéro de la
paire réfléchie-conjuguée, dont le module est `(p N / p M) ^ (1 − 2·Re ρ)`. Conclure
`1 − 2 · Re ρ = 0` de cette comparaison EXIGE la prémisse que le transport côté zéro doive
respecter le transport grammatical. Cette prémisse n'est PROUVÉE nulle part, n'est PAS
prouvée ici, et si elle est simplement supposée elle est de FORCE-CIBLE (la compatibilité
réfléchie universelle est déjà connue pour être équivalente à la ligne critique — voir
Round26BF `OneStepReflectedGrammarCompatibility`). Ce module ne ferme donc PAS LOCK-H et ne
doit pas être lu comme le faisant.

Par ailleurs (CIBLE 5) : `θ(p n)` se décompose en LEFT + RIGHT + REST, et REST peut en
principe compenser LEFT/RIGHT à l'intérieur de l'erreur au milieu — « zéro hors ligne
implique grande `E n` » n'est PAS prouvé et ne doit pas être affirmé.

Aucune hypothèse RH, aucune absence de zéro, aucune annulation de bord, aucune hypothèse sur
`W` / `N'` / les énergies n'intervient dans ce fichier. LOCK-H reste OUVERT. RH n'est PAS
prouvé.
-/

open Finset BigOperators

namespace RhGap

/-! ## Notations locales -/

/-- Potentiel réel du canal grammatical, à valeurs dans `{0,1}`. -/
noncomputable def phi (n : ℕ) : ℝ := (grammarPotentialV2 (p n % 6) : ℝ)

/-- Indicateur réel de changement d'état, à valeurs dans `{0,1}`. -/
noncomputable def cross (n : ℕ) : ℝ := (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)

/-- Signe du potentiel, à valeurs dans `{+1,-1}`. -/
noncomputable def sigma (n : ℕ) : ℝ := 1 - 2 * phi n

/-! ## CIBLE 1 — télescopage local de l'erreur au milieu -/

/-- **CIBLE 1.** L'incrément de l'erreur de Chebyshev au point milieu ne dépend que de deux
gaps premiers consécutifs et d'un seul logarithme : la partie cumulative de `θ` se télescope
exactement. -/
theorem primeGapMidpointError_succ_sub (n : ℕ) :
    primeGapMidpointError (n + 1) - primeGapMidpointError n
      = ((g n : ℝ) + (g (n + 1) : ℝ)) / 2 - Real.log (p (n + 1)) := by
  have h1 : chebyshevθ (p n) = θm (n + 1) := (enumeration_bookkeeping n).symm
  have h2 : chebyshevθ (p (n + 1)) = θm (n + 2) := (enumeration_bookkeeping (n + 1)).symm
  have h3 : θm (n + 2) = θm (n + 1) + Real.log (p (n + 1)) := θm_succ (n + 1)
  have hg0 : (g n : ℝ) = (p (n + 1) : ℝ) - (p n : ℝ) := by
    unfold g; push_cast; ring
  have hg1 : (g (n + 1) : ℝ) = (p (n + 2) : ℝ) - (p (n + 1) : ℝ) := by
    unfold g; push_cast; ring
  unfold primeGapMidpointError
  rw [h1, h2, h3, hg0, hg1]
  ring

/-! ## CIBLE 2 — décomposition mod 6 du gap -/

/-- **CIBLE 2.** Le gap premier se relève exactement au-dessus de sa transition mod 6 :
`3 · cross n` plus un cobord de potentiel borné, à un multiple entier de 6 près. Réutilise
`gap_transition_residue_exists` et `lifted_gap_coboundary_v2` (Round 15/19). -/
theorem gap_eq_six_mul_add_cross_add_coboundary {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℤ, (g n : ℝ) = 6 * (k : ℝ) + 3 * cross n + (phi (n + 1) - phi n) := by
  have hs : p n % 6 = 1 ∨ p n % 6 = 5 := prime_mod6_state hn
  have ht : p (n + 1) % 6 = 1 ∨ p (n + 1) % 6 = 5 := prime_mod6_state (show 2 ≤ n + 1 by omega)
  obtain ⟨k, hk⟩ := gap_transition_residue_exists hn
  refine ⟨k, ?_⟩
  have hlift : (gnat n : ℤ) =
      6 * k + 3 * grammarCrossV2 (p n % 6) (p (n + 1) % 6)
        + grammarPotentialV2 (p (n + 1) % 6) - grammarPotentialV2 (p n % 6) :=
    lifted_gap_coboundary_v2 (gnat n) k (p n % 6) (p (n + 1) % 6) hs ht hk
  have hliftR : (gnat n : ℝ) =
      6 * (k : ℝ) + 3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
        + (grammarPotentialV2 (p (n + 1) % 6) : ℝ)
        - (grammarPotentialV2 (p n % 6) : ℝ) := by exact_mod_cast hlift
  have hgg : (g n : ℝ) = (gnat n : ℝ) := by exact_mod_cast g_eq_gnat_cast n
  unfold cross phi
  rw [hgg, hliftR]
  ring

/-! ## CIBLE 3 — le recentrage local en coordonnées de grammaire -/

/-- **CIBLE 3.** Composition de CIBLE 1 et CIBLE 2 : le même incrément local de l'erreur au
milieu s'écrit entièrement en coordonnées de grammaire mod 6. -/
theorem primeGapMidpointError_succ_sub_grammar {n : ℕ} (hn : 2 ≤ n) :
    ∃ k k' : ℤ,
      primeGapMidpointError (n + 1) - primeGapMidpointError n
        = 3 * ((k : ℝ) + (k' : ℝ))
          + (3 / 2) * (cross n + cross (n + 1))
          + (1 / 2) * (phi (n + 2) - phi n)
          - Real.log (p (n + 1)) := by
  obtain ⟨k, hk⟩ := gap_eq_six_mul_add_cross_add_coboundary hn
  obtain ⟨k', hk'⟩ := gap_eq_six_mul_add_cross_add_coboundary (show 2 ≤ n + 1 by omega)
  refine ⟨k, k', ?_⟩
  rw [primeGapMidpointError_succ_sub n, hk, hk']
  ring

/-! ## CIBLE 4 — rigidité de bloc de module exactement 1 -/

/-- Le signe du potentiel est toujours `±1` (sa carré vaut `1`). -/
theorem sigma_mul_self (n : ℕ) : sigma n * sigma n = 1 := by
  unfold sigma phi grammarPotentialV2
  rcases eq_or_ne (p n % 6) 5 with h | h <;> simp [h] <;> ring

/-- **CIBLE 4a.** Le canal de changement d'état, à valeurs `±1`, est exactement le produit
des signes de potentiel aux deux extrémités de la transition. -/
theorem one_sub_two_cross_eq_sigma_mul {n : ℕ} (hn : 2 ≤ n) :
    1 - 2 * cross n = sigma n * sigma (n + 1) := by
  have hs : p n % 6 = 1 ∨ p n % 6 = 5 := prime_mod6_state hn
  have ht : p (n + 1) % 6 = 1 ∨ p (n + 1) % 6 = 5 := prime_mod6_state (show 2 ≤ n + 1 by omega)
  unfold cross sigma phi
  rcases hs with hs1 | hs1 <;> rcases ht with ht1 | ht1 <;>
    rw [hs1, ht1] <;> norm_num [grammarCrossV2, grammarPotentialV2]

/-- **CIBLE 4b (rigidité de bloc, MODULE EXACTEMENT 1).** Sur tout intervalle `[M,N)` avec
`M ≥ 2`, le canal de changement d'état se télescope MULTIPLICATIVEMENT en le produit des
signes de potentiel aux deux bords — identité EXACTE, valable à toute longueur d'intervalle,
pas une borne asymptotique. -/
theorem prod_one_sub_two_cross {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    (∏ n ∈ Finset.Ico M N, (1 - 2 * cross n)) = sigma M * sigma N := by
  induction N, hMN using Nat.le_induction with
  | base => simp [sigma_mul_self]
  | succ N hMN ih =>
      have hN2 : 2 ≤ N := le_trans hM hMN
      rw [Finset.prod_Ico_succ_top hMN, ih, one_sub_two_cross_eq_sigma_mul hN2]
      have : sigma N * sigma N = 1 := sigma_mul_self N
      calc sigma M * sigma N * (sigma N * sigma (N + 1))
          = sigma M * (sigma N * sigma N) * sigma (N + 1) := by ring
        _ = sigma M * 1 * sigma (N + 1) := by rw [this]
        _ = sigma M * sigma (N + 1) := by ring

/-- **CIBLE 4c.** Le module du produit télescopé vaut exactement `1` — modulus exact, pas
majoration. -/
theorem abs_prod_one_sub_two_cross {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) :
    |∏ n ∈ Finset.Ico M N, (1 - 2 * cross n)| = 1 := by
  rw [prod_one_sub_two_cross hM hMN, abs_mul]
  have hσM : sigma M = 1 ∨ sigma M = -1 := mul_self_eq_one_iff.mp (sigma_mul_self M)
  have hσN : sigma N = 1 ∨ sigma N = -1 := mul_self_eq_one_iff.mp (sigma_mul_self N)
  rcases hσM with h | h <;> rcases hσN with h' | h' <;> rw [h, h'] <;> norm_num

/-! ## CIBLE 5 — seconde décomposition, côté zéros, de la même quantité -/

/-- **CIBLE 5.** La MÊME quantité réelle `primeGapMidpointError j` admet une seconde
décomposition exacte, purement côté zéros, via le transport étiqueté de la paire
réfléchie-conjuguée de même hauteur (`chebyshev_theta_at_prime_eq_left_add_right_add_rest`).
Aucune hypothèse RH ; `hoff` exige seulement que `ρ` soit hors de la ligne critique (le
transport étiqueté n'est défini que dans ce cas). -/
theorem primeGapMidpointError_eq_left_right_rest (j : ℕ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    primeGapMidpointError j
      = ((p j : ℝ) + (p (j + 1) : ℝ)) / 2
        - (primitiveThetaPart (reflectedPairLeftPrimitive ρ) (p j : ℝ)
            + primitiveThetaPart (reflectedPairRightPrimitive ρ) (p j : ℝ)
            + primitiveThetaPart (reflectedPairRestPrimitive ρ) (p j : ℝ)) := by
  unfold primeGapMidpointError
  have h := chebyshev_theta_at_prime_eq_left_add_right_add_rest j hoff
  rw [Nat.floor_natCast] at h
  rw [h]

end RhGap

/-!
## `#check` / `#print axioms` — Round 26DF
-/

#check @RhGap.primeGapMidpointError_succ_sub
#check @RhGap.gap_eq_six_mul_add_cross_add_coboundary
#check @RhGap.primeGapMidpointError_succ_sub_grammar
#check @RhGap.sigma_mul_self
#check @RhGap.one_sub_two_cross_eq_sigma_mul
#check @RhGap.prod_one_sub_two_cross
#check @RhGap.abs_prod_one_sub_two_cross
#check @RhGap.primeGapMidpointError_eq_left_right_rest

#print axioms RhGap.primeGapMidpointError_succ_sub
#print axioms RhGap.gap_eq_six_mul_add_cross_add_coboundary
#print axioms RhGap.primeGapMidpointError_succ_sub_grammar
#print axioms RhGap.sigma_mul_self
#print axioms RhGap.one_sub_two_cross_eq_sigma_mul
#print axioms RhGap.prod_one_sub_two_cross
#print axioms RhGap.abs_prod_one_sub_two_cross
#print axioms RhGap.primeGapMidpointError_eq_left_right_rest
