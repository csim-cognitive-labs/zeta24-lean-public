/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26M57GrammarPairMaxWeightCollapse

/-!
# Tour 10B — expansion d'Abel POSITIVE et coercivité pairwise

Le Tour 10A a transformé l'énergie pairwise du bloc M.57 en

  `scaleBlockPairEnergy X my mx = ∑ k ∈ Ico my mx, blockKernelWeight X k · (P(k+1)² − P(k)²)`.

Sa preuve procédait par descente monotone d'une fonctionnelle augmentée et n'exposait donc
JAMAIS les coefficients d'Abel positifs. Ce fichier les expose exactement, les identifie comme
des GAPS PREMIERS canoniques, et en tire la coercivité des préfixes intérieurs.

## Indexation — la correction du Tour 10B

Toute l'expansion est écrite avec `mx = r + 1`, `my ≤ r` : AUCUNE soustraction tronquée de `ℕ`
n'apparaît nulle part. Le dernier indice inclus de `Ico my (r+1)` est `r`, et le coefficient
terminal EXACT est `blockKernelWeight X r`, c'est-à-dire `w(mx − 1)` — et NON `w(mx)`.

Cette distinction n'est pas cosmétique. Sur le bloc canonique de `scaleBlockIndex`, on a
`X < p(mx+1)` par définition du bord droit, donc

  `blockKernelWeight X mx = max (X − p(mx+1)) 0 = 0`  (`canonical_block_weak_tail_weight_eq_zero`)

et la minoration du Tour 10A, `blockKernelWeight X mx · P(mx)² ≤ scaleBlockPairEnergy`, y est
IDENTIQUEMENT `0 ≤ E` : elle ne dit rien. Le vrai coefficient terminal est
`blockKernelWeight X r = X − p(mx)` (`canonical_block_exact_terminal_coefficient`), strictement
positif dès que `p(mx) < X`, mais pouvant devenir arbitrairement petit.

## Ce qui est prouvé

* **Phase A** — expansion d'Abel positive exacte, cas vide, cas singleton, forme à coefficient
  conditionnel, positivité des coefficients sous antitonie.
* **Phase B** — caractérisation COMPLÈTE de `blockKernelWeight X k − blockKernelWeight X (k+1)`
  sur les trois régimes, et son identification au gap premier canonique `gnat (k+1)` dans le
  régime actif.
* **Phase C** — coercivité des préfixes INTÉRIEURS : leur somme pondérée par les gaps premiers,
  puis leur somme nue, puis chacun d'eux, sont minorés par l'énergie.
* **Phase D1** — coercivité du préfixe TERMINAL dans l'énergie prolongée d'un indice.

## Ce qui n'est PAS prouvé

`TERMINAL_PREFIX_COERCIVITY_PROVED = false` pour le bloc canonique lui-même : la coercivité D1
porte sur l'énergie PROLONGÉE, et le pont quantitatif vers un bloc canonique de
`thetaScaleFourMellinEnergy` n'est pas compilé. L'obstruction exacte est nommée en fin de
fichier. Aucune borne B4, aucune majoration, aucune hypothèse de force RH, aucun usage de
`constellation_gaps_pos_iff_critical_line`.
-/

noncomputable section

namespace RhGap

open Finset

/-! ## Phase A — expansion d'Abel positive exacte -/

/-- Coefficient d'Abel du bloc `Ico my mx`, attaché à `Q (k+1)`. Helper local d'indexation :
il n'introduit ni énergie, ni noyau, ni gap nouveau. -/
def abelCoefficient (w : ℕ → ℝ) (mx k : ℕ) : ℝ :=
  if k + 1 = mx then w k else w k - w (k + 1)

/-- **Positivité des coefficients d'Abel sous antitonie du poids.** -/
theorem abelCoefficient_nonneg_of_antitone {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hanti : ∀ i j : ℕ, i ≤ j → w j ≤ w i) (mx k : ℕ) :
    0 ≤ abelCoefficient w mx k := by
  unfold abelCoefficient
  split
  · exact hw0 k
  · have := hanti k (k + 1) (Nat.le_succ k)
    linarith

/-- **Phase A — expansion d'Abel positive, forme scindée, SANS soustraction tronquée.**
Écrite avec `mx = r + 1`, donc le coefficient terminal est `w r = w (mx − 1)`, attaché à
`Q (mx)`, et les coefficients intérieurs sont `w k − w (k+1)`, attachés à `Q (k+1)`. -/
theorem abel_positive_expansion (w Q : ℕ → ℝ) (my : ℕ) (hQ : Q my = 0) :
    ∀ r : ℕ, my ≤ r →
      (∑ k ∈ Finset.Ico my (r + 1), w k * (Q (k + 1) - Q k))
        = w r * Q (r + 1)
          + ∑ k ∈ Finset.Ico my r, (w k - w (k + 1)) * Q (k + 1) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty,
      Finset.sum_Ico_succ_top (le_refl my), Finset.Ico_self, Finset.sum_empty, hQ]
    ring
  | succ r hr ih =>
    rw [Finset.sum_Ico_succ_top (by omega : my ≤ r + 1), ih,
      Finset.sum_Ico_succ_top hr]
    ring

/-- **Phase A — forme à coefficient conditionnel** (`abelCoefficient`), demandée par le mandat :
une seule somme sur le bloc, chaque terme portant son coefficient positif. -/
theorem abel_positive_expansion_coefficient_form (w Q : ℕ → ℝ) (my : ℕ) (hQ : Q my = 0)
    (r : ℕ) (hr : my ≤ r) :
    (∑ k ∈ Finset.Ico my (r + 1), w k * (Q (k + 1) - Q k))
      = ∑ k ∈ Finset.Ico my (r + 1), abelCoefficient w (r + 1) k * Q (k + 1) := by
  rw [abel_positive_expansion w Q my hQ r hr, Finset.sum_Ico_succ_top hr]
  have hlast : abelCoefficient w (r + 1) r = w r := by
    unfold abelCoefficient; simp
  have hinterior : ∀ k ∈ Finset.Ico my r,
      abelCoefficient w (r + 1) k * Q (k + 1) = (w k - w (k + 1)) * Q (k + 1) := by
    intro k hk
    have : k + 1 ≠ r + 1 := by
      have := (Finset.mem_Ico.mp hk).2
      omega
    unfold abelCoefficient
    rw [if_neg this]
  rw [Finset.sum_congr rfl hinterior, hlast]
  ring

/-! ### Instanciation sur l'énergie pairwise M.57 -/

/-- **Cas vide.** Le bloc vide porte une énergie nulle. -/
theorem scaleBlockPairEnergy_empty (X : ℝ) {my mx : ℕ} (h : mx ≤ my) :
    scaleBlockPairEnergy X my mx = 0 := by
  unfold scaleBlockPairEnergy
  rw [Finset.Ico_eq_empty (by omega)]
  simp

/-- **Phase A — expansion positive de l'énergie pairwise (cible
`scaleBlockPairEnergy_eq_positive_prefix_square_sum`).** Coefficient terminal EXACT
`blockKernelWeight X r` sur `P(r+1)²`, coefficients intérieurs
`blockKernelWeight X k − blockKernelWeight X (k+1)` sur `P(k+1)²`. -/
theorem scaleBlockPairEnergy_eq_positive_prefix_square_sum (X : ℝ) {my r : ℕ} (h : my ≤ r) :
    scaleBlockPairEnergy X my (r + 1)
      = blockKernelWeight X r * (blockInnovationPrefix my (r + 1)) ^ 2
        + ∑ k ∈ Finset.Ico my r,
            (blockKernelWeight X k - blockKernelWeight X (k + 1))
              * (blockInnovationPrefix my (k + 1)) ^ 2 := by
  rw [scaleBlockPairEnergy_eq_prefix_square_telescope X (by omega : my ≤ r + 1)]
  exact abel_positive_expansion (blockKernelWeight X)
    (fun k => (blockInnovationPrefix my k) ^ 2) my (by simp) r h

/-- **Cas singleton** (`mx = my + 1`) : la somme intérieure est vide, il ne reste que le terme
terminal. -/
theorem scaleBlockPairEnergy_singleton (X : ℝ) (my : ℕ) :
    scaleBlockPairEnergy X my (my + 1)
      = blockKernelWeight X my * (blockInnovationPrefix my (my + 1)) ^ 2 := by
  rw [scaleBlockPairEnergy_eq_positive_prefix_square_sum X (le_refl my), Finset.Ico_self,
    Finset.sum_empty, add_zero]

/-! ## Phase B — identification exacte des coefficients -/

/-- **Régime 1 (`X ≤ p(k+1)`) : coefficient nul.** -/
theorem blockKernelWeight_sub_next_eq_zero_of_le {X : ℝ} {k : ℕ} (h : X ≤ (p (k + 1) : ℝ)) :
    blockKernelWeight X k - blockKernelWeight X (k + 1) = 0 := by
  have hmono : (p (k + 1) : ℝ) ≤ (p (k + 2) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : k + 1 ≤ k + 2)
  unfold blockKernelWeight
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- **Régime 2 (`p(k+1) ≤ X ≤ p(k+2)`) : coefficient `X − p(k+1)`, partiel.** -/
theorem blockKernelWeight_sub_next_eq_partial_of_between {X : ℝ} {k : ℕ}
    (h1 : (p (k + 1) : ℝ) ≤ X) (h2 : X ≤ (p (k + 2) : ℝ)) :
    blockKernelWeight X k - blockKernelWeight X (k + 1) = X - (p (k + 1) : ℝ) := by
  unfold blockKernelWeight
  rw [max_eq_left (by linarith), max_eq_right (by linarith)]
  ring

/-- **Régime 3, ACTIF (`p(k+2) ≤ X`) : le coefficient est EXACTEMENT le gap premier.** -/
theorem blockKernelWeight_sub_next_eq_prime_gap_of_active {X : ℝ} {k : ℕ}
    (h : (p (k + 2) : ℝ) ≤ X) :
    blockKernelWeight X k - blockKernelWeight X (k + 1) = (p (k + 2) : ℝ) - (p (k + 1) : ℝ) := by
  have hmono : (p (k + 1) : ℝ) ≤ (p (k + 2) : ℝ) := by
    exact_mod_cast p_strictMono.monotone (by omega : k + 1 ≤ k + 2)
  unfold blockKernelWeight
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- Le coefficient actif est le gap canonique `gnat (k+1)` déjà défini — aucune nouvelle
définition de gap n'est introduite. -/
theorem prime_gap_coefficient_eq_gnat (k : ℕ) :
    (p (k + 2) : ℝ) - (p (k + 1) : ℝ) = ((gnat (k + 1) : ℕ) : ℝ) := by
  unfold gnat
  have hle : p (k + 1) ≤ p (k + 2) := p_strictMono.monotone (by omega)
  rw [Nat.cast_sub hle]

/-- **Le coefficient actif est strictement positif, et même `≥ 1`** : `p` est strictement
monotone sur les entiers. -/
theorem prime_gap_coefficient_ge_one (k : ℕ) : (1 : ℝ) ≤ (p (k + 2) : ℝ) - (p (k + 1) : ℝ) := by
  have hlt : p (k + 1) < p (k + 2) := p_strictMono (by omega)
  have : (p (k + 1) : ℝ) + 1 ≤ (p (k + 2) : ℝ) := by exact_mod_cast hlt
  linarith

theorem prime_gap_coefficient_pos (k : ℕ) : (0 : ℝ) < (p (k + 2) : ℝ) - (p (k + 1) : ℝ) :=
  lt_of_lt_of_le zero_lt_one (prime_gap_coefficient_ge_one k)

/-- **Tous les régimes : le coefficient est positif ou nul** (conséquence directe de
l'antitonie du poids, déjà compilée au Tour 10A). -/
theorem blockKernelWeight_sub_next_nonneg (X : ℝ) (k : ℕ) :
    0 ≤ blockKernelWeight X k - blockKernelWeight X (k + 1) := by
  have := blockKernelWeight_antitone X (Nat.le_succ k)
  linarith

/-! ## Le bloc canonique — la correction d'indexation, chiffrée -/

/-- **Le poids de queue FAIBLE s'annule identiquement sur le bloc canonique.** Le bord droit du
bloc `scaleBlockIndex` est caractérisé par `X < p(mx+1)`, donc
`blockKernelWeight X mx = 0` : la minoration du Tour 10A y est exactement `0 ≤ E`, et ne dit
RIEN. C'est la raison précise pour laquelle le coefficient terminal exact devait être corrigé. -/
theorem canonical_block_weak_tail_weight_eq_zero {X : ℝ} {mx : ℕ}
    (hnext : X < (p (mx + 1) : ℝ)) :
    blockKernelWeight X mx = 0 := by
  unfold blockKernelWeight
  exact max_eq_right (by linarith)

/-- **Le coefficient terminal EXACT sur le bloc canonique** est `X − p(mx)`, avec `mx = r + 1`.
Il est positif ou nul, et strictement positif dès que `p(mx) < X`, mais rien n'empêche `X` d'être
arbitrairement proche de `p(mx)` : la dégénérescence terminale est réelle, elle a seulement
changé de forme. -/
theorem canonical_block_exact_terminal_coefficient {X : ℝ} {r : ℕ}
    (hlast : (p (r + 1) : ℝ) ≤ X) :
    blockKernelWeight X r = X - (p (r + 1) : ℝ) := by
  unfold blockKernelWeight
  exact max_eq_left (by linarith)

/-! ## Phase C — coercivité des préfixes intérieurs -/

/-- **Phase C — coercivité intérieure pondérée par les gaps premiers.** Sur un bloc dont tous
les indices strictement intérieurs sont dans le régime actif — ce qui est exactement le cas du
bloc canonique, où `k + 1 < mx` entraîne `p(k+2) ≤ X` — l'énergie pairwise domine la somme des
carrés de préfixes intérieurs pondérés par les gaps premiers. -/
theorem scaleBlockPairEnergy_ge_interior_prime_gap_sum (X : ℝ) {my r : ℕ} (h : my ≤ r)
    (hactive : ∀ k, k < r → (p (k + 2) : ℝ) ≤ X) :
    (∑ k ∈ Finset.Ico my r,
        ((p (k + 2) : ℝ) - (p (k + 1) : ℝ)) * (blockInnovationPrefix my (k + 1)) ^ 2)
      ≤ scaleBlockPairEnergy X my (r + 1) := by
  rw [scaleBlockPairEnergy_eq_positive_prefix_square_sum X h]
  have hcongr : ∀ k ∈ Finset.Ico my r,
      ((p (k + 2) : ℝ) - (p (k + 1) : ℝ)) * (blockInnovationPrefix my (k + 1)) ^ 2
        = (blockKernelWeight X k - blockKernelWeight X (k + 1))
            * (blockInnovationPrefix my (k + 1)) ^ 2 := by
    intro k hk
    rw [blockKernelWeight_sub_next_eq_prime_gap_of_active
      (hactive k (Finset.mem_Ico.mp hk).2)]
  rw [Finset.sum_congr rfl hcongr]
  have hterm : 0 ≤ blockKernelWeight X r * (blockInnovationPrefix my (r + 1)) ^ 2 :=
    mul_nonneg (blockKernelWeight_nonneg X r) (sq_nonneg _)
  linarith

/-- **Phase C — coercivité intérieure nue.** Les gaps premiers valent au moins `1`, donc la
somme NUE des carrés de préfixes intérieurs est déjà dominée par l'énergie. -/
theorem scaleBlockPairEnergy_ge_interior_prefix_square_sum (X : ℝ) {my r : ℕ} (h : my ≤ r)
    (hactive : ∀ k, k < r → (p (k + 2) : ℝ) ≤ X) :
    (∑ k ∈ Finset.Ico my r, (blockInnovationPrefix my (k + 1)) ^ 2)
      ≤ scaleBlockPairEnergy X my (r + 1) := by
  refine le_trans (Finset.sum_le_sum ?_)
    (scaleBlockPairEnergy_ge_interior_prime_gap_sum X h hactive)
  intro k _
  have := prime_gap_coefficient_ge_one k
  nlinarith [sq_nonneg (blockInnovationPrefix my (k + 1))]

/-- **Phase C — chaque préfixe intérieur est contrôlé.** -/
theorem interior_prefix_square_le_scaleBlockPairEnergy (X : ℝ) {my r j : ℕ} (h : my ≤ r)
    (hactive : ∀ k, k < r → (p (k + 2) : ℝ) ≤ X) (hj : j ∈ Finset.Ico my r) :
    (blockInnovationPrefix my (j + 1)) ^ 2 ≤ scaleBlockPairEnergy X my (r + 1) := by
  refine le_trans ?_ (scaleBlockPairEnergy_ge_interior_prefix_square_sum X h hactive)
  exact Finset.single_le_sum (f := fun k => (blockInnovationPrefix my (k + 1)) ^ 2)
    (fun k _ => sq_nonneg _) hj

/-! ### Applicabilité : les bornes du bloc canonique, exposées -/

/-- **Les deux bornes du bloc canonique, avec leurs inégalités exactes.** Elles n'existaient
jusqu'ici qu'à l'intérieur de la preuve de `scale_block_aT_eq_innovation_sum_add_boundary`,
donc l'hypothèse d'activité de la Phase C n'était pas déchargeable. Ce lemme les expose :

* `∀ n < mx, p(n+1) ≤ x`   — le bord droit est SATURÉ, ce qui rend actifs tous les indices
  strictement intérieurs ;
* `x < p(mx+1)`            — le premier suivant est HORS du bloc, ce qui annule le poids de
  queue faible (`canonical_block_weak_tail_weight_eq_zero`).
-/
theorem canonical_scale_block_endpoints (x : ℝ) (hx0 : 0 ≤ x) :
    ∃ my mx : ℕ, my ≤ mx ∧
      (Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x) = Finset.Ico my mx ∧
      (∀ n, n < mx → (p (n + 1) : ℝ) ≤ x) ∧
      x < (p (mx + 1) : ℝ) := by
  have hxy : x / 4 ≤ x := by linarith
  have hdownP : ∀ (z : ℝ) (n n' : ℕ), (p (n + 1) : ℝ) ≤ z → n' ≤ n → (p (n' + 1) : ℝ) ≤ z := by
    intro z n n' hp hn'
    have hmono : p (n' + 1) ≤ p (n + 1) := p_strictMono.monotone (by omega)
    have : (p (n' + 1) : ℝ) ≤ (p (n + 1) : ℝ) := by exact_mod_cast hmono
    linarith
  obtain ⟨my, hmy⟩ := downClosed_filter_eq_range (N := Nat.floor x)
    (P := fun n => (p (n + 1) : ℝ) ≤ x / 4) (hdownP (x / 4))
  obtain ⟨mx, hmx⟩ := downClosed_filter_eq_range (N := Nat.floor x)
    (P := fun n => (p (n + 1) : ℝ) ≤ x) (hdownP x)
  have hmy_le_mx : my ≤ mx := by
    have hsub : (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x / 4)
        ⊆ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, le_trans hn.2 hxy⟩
    rw [hmy, hmx] at hsub
    exact Finset.range_subset_range.mp hsub
  have hsat : ∀ n, n < mx → (p (n + 1) : ℝ) ≤ x := by
    intro n hn
    have hmem : n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x) := by
      rw [hmx]; exact Finset.mem_range.mpr hn
    exact (Finset.mem_filter.mp hmem).2
  have hnext : x < (p (mx + 1) : ℝ) := by
    by_contra hcon
    push_neg at hcon
    have hge : (mx : ℝ) + 3 ≤ (p (mx + 1) : ℝ) := by
      have := p_ge_add_two (mx + 1)
      have : ((mx + 1 + 2 : ℕ) : ℝ) ≤ (p (mx + 1) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    have hfloor : mx ≤ Nat.floor x := Nat.le_floor (by linarith)
    have hmem : mx ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcon⟩
    rw [hmx] at hmem
    exact absurd (Finset.mem_range.mp hmem) (lt_irrefl mx)
  refine ⟨my, mx, hmy_le_mx, ?_, hsat, hnext⟩
  unfold scaleBlockIndex
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hn, hy, hxle⟩
    refine ⟨?_, ?_⟩
    · by_contra hc
      push_neg at hc
      have hmem : n ∈ Finset.range my := Finset.mem_range.mpr hc
      rw [← hmy] at hmem
      simp only [Finset.mem_filter, Finset.mem_range] at hmem
      linarith [hmem.2]
    · have hmem : n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hxle⟩
      rw [hmx] at hmem
      exact Finset.mem_range.mp hmem
  · rintro ⟨hmyle, hmxlt⟩
    have hxmem : n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x) := by
      rw [hmx]; exact Finset.mem_range.mpr hmxlt
    simp only [Finset.mem_filter, Finset.mem_range] at hxmem
    refine ⟨hxmem.1, ?_, hxmem.2⟩
    by_contra hc
    push_neg at hc
    have hmem : n ∈ (Finset.range (Nat.floor x + 1)).filter (fun n => (p (n + 1) : ℝ) ≤ x / 4) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxmem.1, hc⟩
    rw [hmy] at hmem
    have := Finset.mem_range.mp hmem
    omega

/-- **Coercivité intérieure sur le BLOC CANONIQUE.** L'hypothèse d'activité de la Phase C est
déchargée par la saturation du bord droit : sur le bloc canonique de paramètre `x`, tout indice
`k < mx - 1` vérifie `p(k+2) ≤ x`. -/
theorem canonical_block_interior_activity {x : ℝ} {mx : ℕ}
    (hsat : ∀ n, n < mx → (p (n + 1) : ℝ) ≤ x) {r : ℕ} (hr : mx = r + 1) :
    ∀ k, k < r → (p (k + 2) : ℝ) ≤ x := by
  intro k hk
  exact hsat (k + 1) (by omega)

/-! ## Phase D1 — coercivité du préfixe TERMINAL dans l'énergie prolongée -/

/-- **Phase D1.** Dans l'énergie prolongée d'un seul indice, `scaleBlockPairEnergy X' my (mx+1)`
avec `mx = r + 1`, le préfixe terminal `P(mx) = P(r+1)` devient INTÉRIEUR, et son coefficient est
alors exactement le gap premier `p(mx+1) − p(mx)`, minoré par `1` — donc NON dégénéré.

Portée exacte : l'énoncé porte sur l'énergie PROLONGÉE au paramètre `X'`. Il ne devient une
coercivité applicable que si cette énergie est reliée quantitativement à un bloc canonique de
`thetaScaleFourMellinEnergy` ; ce pont n'est PAS compilé ici (voir l'obstruction en fin de
fichier). -/
theorem one_step_extension_terminal_coercivity (X' : ℝ) {my r : ℕ} (h : my ≤ r)
    (hactive : ∀ k, k < r + 1 → (p (k + 2) : ℝ) ≤ X') :
    ((p (r + 2) : ℝ) - (p (r + 1) : ℝ)) * (blockInnovationPrefix my (r + 1)) ^ 2
      ≤ scaleBlockPairEnergy X' my (r + 2) := by
  refine le_trans ?_
    (scaleBlockPairEnergy_ge_interior_prime_gap_sum X' (by omega : my ≤ r + 1) hactive)
  exact Finset.single_le_sum
    (f := fun k => ((p (k + 2) : ℝ) - (p (k + 1) : ℝ))
      * (blockInnovationPrefix my (k + 1)) ^ 2)
    (fun k _ => mul_nonneg (prime_gap_coefficient_pos k).le (sq_nonneg _))
    (Finset.mem_Ico.mpr ⟨h, by omega⟩)

/-- **Phase D1, forme nue.** Le coefficient étant `≥ 1`, le carré du préfixe terminal du bloc
initial est dominé par l'énergie prolongée. -/
theorem one_step_extension_terminal_prefix_square_le (X' : ℝ) {my r : ℕ} (h : my ≤ r)
    (hactive : ∀ k, k < r + 1 → (p (k + 2) : ℝ) ≤ X') :
    (blockInnovationPrefix my (r + 1)) ^ 2 ≤ scaleBlockPairEnergy X' my (r + 2) := by
  refine le_trans ?_ (one_step_extension_terminal_coercivity X' h hactive)
  have := prime_gap_coefficient_ge_one r
  nlinarith [sq_nonneg (blockInnovationPrefix my (r + 1))]

end RhGap

/-!
## Audit d'axiomes — Tour 10B
-/

#print axioms RhGap.abelCoefficient_nonneg_of_antitone
#print axioms RhGap.abel_positive_expansion
#print axioms RhGap.abel_positive_expansion_coefficient_form
#print axioms RhGap.scaleBlockPairEnergy_empty
#print axioms RhGap.scaleBlockPairEnergy_eq_positive_prefix_square_sum
#print axioms RhGap.scaleBlockPairEnergy_singleton
#print axioms RhGap.blockKernelWeight_sub_next_eq_zero_of_le
#print axioms RhGap.blockKernelWeight_sub_next_eq_partial_of_between
#print axioms RhGap.blockKernelWeight_sub_next_eq_prime_gap_of_active
#print axioms RhGap.prime_gap_coefficient_eq_gnat
#print axioms RhGap.prime_gap_coefficient_ge_one
#print axioms RhGap.blockKernelWeight_sub_next_nonneg
#print axioms RhGap.canonical_block_weak_tail_weight_eq_zero
#print axioms RhGap.canonical_block_exact_terminal_coefficient
#print axioms RhGap.scaleBlockPairEnergy_ge_interior_prime_gap_sum
#print axioms RhGap.scaleBlockPairEnergy_ge_interior_prefix_square_sum
#print axioms RhGap.interior_prefix_square_le_scaleBlockPairEnergy
#print axioms RhGap.canonical_scale_block_endpoints
#print axioms RhGap.canonical_block_interior_activity
#print axioms RhGap.one_step_extension_terminal_coercivity
#print axioms RhGap.one_step_extension_terminal_prefix_square_le
