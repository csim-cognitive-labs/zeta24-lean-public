/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 NeuroSymbolicModel contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
import RhGapCriterion.Round26B4ConstellationPrimePatternCrosswalk
import RhGapCriterion.OfflineZeroOrbitDecomposition
import RhGapCriterion.Round26B4TotalVariationForce
import RhGapCriterion.Round26B4RealBlockVoiceExhibition
import RhGapCriterion.ZetaConjugationOrbit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tour 10K — collision de hauteur et obstruction de rigidite collective

This module performs the formal audit requested after the 100-zero experiment was
consumed. It does not introduce a second constellation, a new prime grammar, or a
new numerical gate.

What compiles here:

* an off-critical member of the positive height constellation gives the already
  constructed reflected member at the same height, now packaged with table
  membership;
* a genuine row-dependent defect is stated only in terms of the existing complex
  entries `zeroPrimeStepContribution`, `constellationRefinementEntry`, and
  `grammarVoiceStep`, with exact transport lemmas;
* the current collective projections are proved invariant under swapping two
  table rows. Therefore a row defect cannot yield a contradiction through the
  existing scalar collective projections alone.

No theorem below assumes RH, positivity of a complex sum, orthogonality,
subexponentiality, B4, or a hidden non-cancellation premise.
-/

open Complex Finset ComplexConjugate

noncomputable section

namespace RhGap

/-! ## A. Collision reelle deja disponible, packaged for the labelled table -/

/-- Membership in the positive-representative constellation forgets to membership in
the full height constellation. -/
theorem positiveRepresentatives_mem_heightConstellation
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ positiveRepresentatives T) :
    ρ ∈ heightConstellation T := by
  unfold positiveRepresentatives at hρ
  exact (Finset.mem_filter.mp hρ).1

/-- An off-critical positive representative in the open strip produces the reflected
row already constructed by `off_critical_line_gives_height_collision`, and both
rows are genuine members of the existing height constellation. -/
theorem off_critical_line_gives_table_height_collision (T : ℝ)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hmem : ρ ∈ positiveRepresentatives T)
    (hre0 : 0 < (ρ : ℂ).re) (hre1 : (ρ : ℂ).re < 1) (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ σ ∈ positiveRepresentatives T,
      ρ ∈ heightConstellation T ∧ σ ∈ heightConstellation T ∧
        σ ≠ ρ ∧ zeroHeight σ = zeroHeight ρ := by
  obtain ⟨σ, hσpos, hσne, hσim⟩ :=
    off_critical_line_gives_height_collision T hmem hre0 hre1 hoff
  exact ⟨σ, hσpos, positiveRepresentatives_mem_heightConstellation hmem,
    positiveRepresentatives_mem_heightConstellation hσpos, hσne, by simpa [zeroHeight] using hσim⟩

/-! ## B. Row-dependent complex defects and exact transports -/

/-- A real row-dependent defect: two existing zero rows have different complex
contributions in an existing prime column. This is not a restatement of critical-line
membership. -/
def RowContributionDefect
    (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) : Prop :=
  zeroPrimeStepContribution ρ n k ≠ zeroPrimeStepContribution σ n k

/-- Window form of a row-dependent contribution defect. -/
def WindowRowContributionDefect
    (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) : Prop :=
  ∃ k < K, RowContributionDefect ρ σ n k

/-- The labelled refinement-table entry carries exactly the same row defect as
`zeroPrimeStepContribution`. -/
theorem rowContributionDefect_refinementEntry_iff
    (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ) :
    constellationRefinementEntry n (ρ, k) ≠ constellationRefinementEntry n (σ, k)
      ↔ RowContributionDefect ρ σ n k := by
  rfl

/-- A nonzero grammar weight transports a contribution defect exactly to the
corresponding weighted grammar-voice step. -/
theorem rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
    (ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n k : ℕ)
    (hw : grammarWeight n k ≠ 0) :
    grammarVoiceStep ρ n k ≠ grammarVoiceStep σ n k
      ↔ RowContributionDefect ρ σ n k := by
  have hwc : (grammarWeight n k : ℂ) ≠ 0 := by
    exact_mod_cast hw
  constructor
  · intro hstep hsame
    exact hstep (by simp [grammarVoiceStep, hsame])
  · intro hdef hstep
    unfold grammarVoiceStep at hstep
    exact hdef (mul_left_cancel₀ hwc hstep)

/-! ## C. Existing collective projections are row-swap invariant -/

private theorem swap_mem_of_mem {α : Type} [DecidableEq α] (s : Finset α)
    {a b x : α} (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ s) :
    Equiv.swap a b x ∈ s := by
  by_cases hxa : x = a
  · subst hxa
    simpa using hb
  · by_cases hxb : x = b
    · subst hxb
      simpa using ha
    · simpa [Equiv.swap_apply_of_ne_of_ne hxa hxb] using hx

/-- A finite scalar sum over a row set is invariant under swapping two rows that
belong to the set. This is the algebraic reason why a row-labelled defect is not
visible to the current scalar collective projection by itself. -/
theorem finset_sum_comp_swap_of_mem {α M : Type} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (f : α → M) :
    (∑ x ∈ s, f (Equiv.swap a b x)) = ∑ x ∈ s, f x := by
  refine Finset.sum_equiv (Equiv.swap a b)
    (s := s) (t := s) (f := fun x => f (Equiv.swap a b x)) (g := f) ?_ ?_
  · intro x
    constructor
    · exact swap_mem_of_mem s ha hb
    · intro hxswap
      have hback := swap_mem_of_mem s ha hb hxswap
      simpa using hback
  · intro x _
    simp

/-- The collective column projection is invariant under swapping two existing
constellation rows before summing. -/
theorem collective_column_projection_row_swap_invariant
    (T : ℝ) (n k : ℕ)
    {ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ heightConstellation T) (hσ : σ ∈ heightConstellation T) :
    (∑ τ ∈ heightConstellation T,
        zeroPrimeStepContribution (Equiv.swap ρ σ τ) n k)
      =
    ∑ τ ∈ heightConstellation T, zeroPrimeStepContribution τ n k :=
  finset_sum_comp_swap_of_mem (heightConstellation T) hρ hσ
    (fun τ => zeroPrimeStepContribution τ n k)

/-- The collective labelled block projection is invariant under swapping two
existing constellation rows in every labelled cell before summing. -/
theorem collective_block_projection_row_swap_invariant
    (T : ℝ) (n K : ℕ)
    {ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ heightConstellation T) (hσ : σ ∈ heightConstellation T) :
    (∑ x ∈ constellationRefinementDomain T K,
        constellationRefinementEntry n (Equiv.swap ρ σ x.1, x.2))
      =
    ∑ x ∈ constellationRefinementDomain T K, constellationRefinementEntry n x := by
  unfold constellationRefinementDomain constellationRefinementEntry
  rw [Finset.sum_product, Finset.sum_product]
  exact finset_sum_comp_swap_of_mem (heightConstellation T) hρ hσ
    (fun τ => ∑ k ∈ Finset.range K, zeroPrimeStepContribution τ n k)

/-- The collective grammar-voice row sum is also invariant under swapping two rows
before summing over the constellation. -/
theorem collective_grammarVoiceRow_row_swap_invariant
    (T : ℝ) (n K : ℕ)
    {ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ heightConstellation T) (hσ : σ ∈ heightConstellation T) :
    (∑ τ ∈ heightConstellation T, grammarVoiceRow (Equiv.swap ρ σ τ) n K)
      =
    ∑ τ ∈ heightConstellation T, grammarVoiceRow τ n K :=
  finset_sum_comp_swap_of_mem (heightConstellation T) hρ hσ
    (fun τ => grammarVoiceRow τ n K)

/-- The scalar collective projection cannot satisfy row-label faithfulness under a
row swap: whenever a purported obligation says that a row defect forces the swapped
collective block sum to differ, the existing projection theorem refutes that
obligation. -/
def CollectiveTableRowFaithfulnessObligation (T : ℝ) (n K : ℕ) : Prop :=
  ∀ {ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}},
    ρ ∈ heightConstellation T →
    σ ∈ heightConstellation T →
    ρ ≠ σ →
    WindowRowContributionDefect ρ σ n K →
    (∑ x ∈ constellationRefinementDomain T K, constellationRefinementEntry n x)
      ≠
    (∑ x ∈ constellationRefinementDomain T K,
        constellationRefinementEntry n (Equiv.swap ρ σ x.1, x.2))

/-- If a row contribution defect exists, the current scalar collective block
projection refutes the corresponding row-faithfulness obligation. Thus step C is not
discharged by `collective_column_projection`, `collective_block_projection`, or
`collective_block_projection_columns`; a stronger labelled, non-symmetric projection
would be a new formal obligation. -/
theorem not_collectiveTableRowFaithfulnessObligation_of_window_defect
    (T : ℝ) (n K : ℕ)
    (hdef : ∃ ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ},
      ρ ∈ heightConstellation T ∧ σ ∈ heightConstellation T ∧
        ρ ≠ σ ∧ WindowRowContributionDefect ρ σ n K) :
    ¬ CollectiveTableRowFaithfulnessObligation T n K := by
  rintro hfaith
  obtain ⟨ρ, σ, hρ, hσ, hne, hwin⟩ := hdef
  have hneq := hfaith hρ hσ hne hwin
  exact hneq (collective_block_projection_row_swap_invariant T n K hρ hσ).symm

/-! ## D. Séparation exacte des deux lignes réfléchies

Cette section prouve, sans hypothèse ajoutée, que la ligne d'un zéro non trivial hors de la
droite critique et la ligne de son réfléchi-conjugué `1 - conj ρ` diffèrent en au moins une
transition première. Le raisonnement est exactement celui imposé : télescopage, parties
réelles complémentaires, croissances exactes du terme individuel, domination, contradiction.
-/

/-- Le réfléchi-conjugué a pour partie réelle le complément exact de celle de `ρ`. -/
theorem reflectConj_re (ρ : ℂ) : (1 - conj ρ).re = 1 - ρ.re := by
  simp [Complex.sub_re, Complex.conj_re]

/-- Le réfléchi-conjugué a exactement la même partie imaginaire que `ρ`, donc la même
hauteur. -/
theorem reflectConj_im (ρ : ℂ) : (1 - conj ρ).im = ρ.im := by
  simp [Complex.sub_im, Complex.conj_im]

/-- La multiplicité analytique est exactement conservée par le passage au réfléchi-conjugué.
Aucune nouvelle analyse : c'est le point `zetaReflect (conj ρ)` de l'orbite finie déjà
prouvée à multiplicités égales. -/
theorem zetaZeroMultiplicity_reflectConj {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ)
    (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) :
    zetaZeroMultiplicity (1 - conj ρ) = zetaZeroMultiplicity ρ := by
  have h := (zetaConjugationReflectionOrbit_multiplicity_eq hρ.1 hre0 hre1).2.2
  simpa [zetaReflect] using h

/-- L'amplitude exacte, entièrement déterminée par `ρ`, portée par le terme individuel de
Perron. Ce n'est pas un paramètre libre : c'est le quotient déjà fixé par
`norm_nontrivialZeroResidueTerm_eq`. -/
private def residueAmplitude (τ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℝ :=
  (zetaZeroMultiplicity (τ : ℂ) : ℝ) / (‖(τ : ℂ)‖ * ‖(τ : ℂ) + 1‖)

/-- Croissance exacte du terme individuel : amplitude déterminée fois la puissance réelle
d'exposant `Re τ`. -/
private theorem norm_nontrivialZeroResidueTerm_eq_amplitude_rpow {x : ℝ} (hx : 0 < x)
    (τ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ‖nontrivialZeroResidueTerm x τ‖ = residueAmplitude τ * x ^ (τ : ℂ).re := by
  rw [norm_nontrivialZeroResidueTerm_eq hx, residueAmplitude]
  ring

/-- L'amplitude exacte est strictement positive : conséquence directe de la non-annulation du
terme individuel en `x = 1`. -/
private theorem residueAmplitude_pos (τ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    0 < residueAmplitude τ := by
  have hne : nontrivialZeroResidueTerm 1 τ ≠ 0 :=
    nontrivialZeroResidueTerm_ne_zero 1 one_pos τ
  have hpos : 0 < ‖nontrivialZeroResidueTerm 1 τ‖ := norm_pos_iff.mpr hne
  rw [norm_nontrivialZeroResidueTerm_eq_amplitude_rpow one_pos τ, Real.one_rpow, mul_one] at hpos
  exact hpos

/-- La suite canonique des premiers, vue dans `ℝ`, est non bornée. Aucun résultat profond sur
les écarts premiers : la stricte croissance de `p` suffit. -/
theorem tendsto_prime_cast_atTop :
    Filter.Tendsto (fun j : ℕ => (p j : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun j => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast p_strictMono.le_apply

/-- Domination exacte de deux puissances réelles d'exposants distincts. -/
private theorem tendsto_dominant_rpow_gap_atTop {c₁ c₂ a b : ℝ}
    (hc₁ : 0 < c₁) (hb : 0 < b) (hab : b < a) :
    Filter.Tendsto (fun x : ℝ => c₁ * x ^ a - c₂ * x ^ b) Filter.atTop Filter.atTop := by
  have hsub : (0 : ℝ) < a - b := by linarith
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ b) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hb
  have h2 : Filter.Tendsto (fun x : ℝ => c₁ * x ^ (a - b) - c₂) Filter.atTop Filter.atTop := by
    have hbase : Filter.Tendsto (fun x : ℝ => c₁ * x ^ (a - b)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hsub).const_mul_atTop hc₁
    simpa [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_right Filter.atTop (-c₂) hbase
  refine Filter.Tendsto.congr' ?_ (h1.atTop_mul_atTop₀ h2)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hxa : x ^ b * x ^ (a - b) = x ^ a := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [mul_sub, ← hxa]
  ring

/-- Il existe toujours une transition première où l'écart de puissances domine un seuil donné. -/
private theorem exists_prime_index_rpow_gap_gt {c₁ c₂ a b M : ℝ}
    (hc₁ : 0 < c₁) (hb : 0 < b) (hab : b < a) :
    ∃ j : ℕ, M < c₁ * (p j : ℝ) ^ a - c₂ * (p j : ℝ) ^ b := by
  have h :=
    (tendsto_dominant_rpow_gap_atTop (c₁ := c₁) (c₂ := c₂) hc₁ hb hab).comp
      tendsto_prime_cast_atTop
  exact (h.eventually_gt_atTop M).exists

private theorem prime_cast_pos' (j : ℕ) : (0 : ℝ) < (p j : ℝ) := by
  exact_mod_cast (p_prime j).pos

/-- **Différence des deux lignes non bornée.** Pour un zéro non trivial strictement intérieur
à la bande et hors de la droite critique, l'écart entre son terme individuel et celui de son
réfléchi-conjugué dépasse tout seuil le long des premiers canoniques. Inconditionnel : aucune
hypothèse de non-compensation, aucune somme sur tous les zéros. -/
theorem reflected_residue_difference_unbounded
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hre0 : 0 < (ρ : ℂ).re) (hre1 : (ρ : ℂ).re < 1) (hoff : (ρ : ℂ).re ≠ 1 / 2)
    (M : ℝ) :
    ∃ j : ℕ,
      M < ‖nontrivialZeroResidueTerm (p j) ρ
            - nontrivialZeroResidueTerm (p j)
                ⟨1 - conj (ρ : ℂ),
                  isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩‖ := by
  set σ : {ρ : ℂ // IsNontrivialZetaZero ρ} :=
    ⟨1 - conj (ρ : ℂ), isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩ with hσdef
  have hσre : (σ : ℂ).re = 1 - (ρ : ℂ).re := by
    rw [hσdef]
    exact reflectConj_re (ρ : ℂ)
  rcases lt_or_gt_of_ne hoff with hlt | hgt
  · -- `Re σ = 1 - Re ρ > 1/2 > Re ρ` : la ligne réfléchie domine.
    obtain ⟨j, hj⟩ :=
      exists_prime_index_rpow_gap_gt (M := M) (c₁ := residueAmplitude σ)
        (c₂ := residueAmplitude ρ) (a := 1 - (ρ : ℂ).re) (b := (ρ : ℂ).re)
        (residueAmplitude_pos σ) hre0 (by linarith)
    refine ⟨j, ?_⟩
    have hpj := prime_cast_pos' j
    have h1 : ‖nontrivialZeroResidueTerm (p j) ρ‖
        = residueAmplitude ρ * (p j : ℝ) ^ (ρ : ℂ).re :=
      norm_nontrivialZeroResidueTerm_eq_amplitude_rpow hpj ρ
    have h2 : ‖nontrivialZeroResidueTerm (p j) σ‖
        = residueAmplitude σ * (p j : ℝ) ^ (1 - (ρ : ℂ).re) := by
      rw [norm_nontrivialZeroResidueTerm_eq_amplitude_rpow hpj σ, hσre]
    have hle := norm_sub_norm_le (nontrivialZeroResidueTerm (p j) σ)
      (nontrivialZeroResidueTerm (p j) ρ)
    rw [norm_sub_rev] at hle
    linarith
  · -- `Re ρ > 1/2 > 1 - Re ρ = Re σ` : la ligne de `ρ` domine.
    obtain ⟨j, hj⟩ :=
      exists_prime_index_rpow_gap_gt (M := M) (c₁ := residueAmplitude ρ)
        (c₂ := residueAmplitude σ) (a := (ρ : ℂ).re) (b := 1 - (ρ : ℂ).re)
        (residueAmplitude_pos ρ) (by linarith) (by linarith)
    refine ⟨j, ?_⟩
    have hpj := prime_cast_pos' j
    have h1 : ‖nontrivialZeroResidueTerm (p j) ρ‖
        = residueAmplitude ρ * (p j : ℝ) ^ (ρ : ℂ).re :=
      norm_nontrivialZeroResidueTerm_eq_amplitude_rpow hpj ρ
    have h2 : ‖nontrivialZeroResidueTerm (p j) σ‖
        = residueAmplitude σ * (p j : ℝ) ^ (1 - (ρ : ℂ).re) := by
      rw [norm_nontrivialZeroResidueTerm_eq_amplitude_rpow hpj σ, hσre]
    have hle := norm_sub_norm_le (nontrivialZeroResidueTerm (p j) ρ)
      (nontrivialZeroResidueTerm (p j) σ)
    linarith

/-- **Télescopage.** Si toutes les contributions de transition des deux lignes coïncident,
l'écart des termes individuels est constant le long des premiers canoniques. -/
theorem constant_reflected_difference_of_equal_steps
    {ρ σ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hstep : ∀ j : ℕ, zeroPrimeStepContribution ρ j 0 = zeroPrimeStepContribution σ j 0) :
    ∀ j : ℕ,
      nontrivialZeroResidueTerm (p j) ρ - nontrivialZeroResidueTerm (p j) σ
        = nontrivialZeroResidueTerm (p 0) ρ - nontrivialZeroResidueTerm (p 0) σ := by
  have hrec : ∀ j : ℕ,
      nontrivialZeroResidueTerm (p (j + 1)) ρ - nontrivialZeroResidueTerm (p (j + 1)) σ
        = nontrivialZeroResidueTerm (p j) ρ - nontrivialZeroResidueTerm (p j) σ := by
    intro j
    have h := hstep j
    unfold zeroPrimeStepContribution at h
    simp only [Nat.add_zero] at h
    linear_combination h
  intro j
  induction j with
  | zero => rfl
  | succ n ih => rw [hrec n]; exact ih

/-- **Séparation des lignes réfléchies.** Un zéro non trivial strictement intérieur à la bande
et hors de la droite critique ne porte pas la même ligne de contributions de transition que
son réfléchi-conjugué `1 - conj ρ` : il existe une transition première exacte où les deux
contributions diffèrent. -/
theorem reflected_offline_rows_have_contribution_defect
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hre0 : 0 < (ρ : ℂ).re)
    (hre1 : (ρ : ℂ).re < 1)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ j : ℕ,
      zeroPrimeStepContribution ρ j 0 ≠
        zeroPrimeStepContribution
          ⟨1 - conj (ρ : ℂ),
            isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩
          j 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  have hconst := constant_reflected_difference_of_equal_steps hcon
  obtain ⟨j, hj⟩ :=
    reflected_residue_difference_unbounded hre0 hre1 hoff
      ‖nontrivialZeroResidueTerm (p 0) ρ
        - nontrivialZeroResidueTerm (p 0)
            ⟨1 - conj (ρ : ℂ), isNontrivialZetaZero_reflectConj ρ.property hre0 hre1⟩‖
  rw [hconst j] at hj
  exact lt_irrefl _ hj

end RhGap

/-!
## Axiom audit
-/

#print axioms RhGap.positiveRepresentatives_mem_heightConstellation
#print axioms RhGap.off_critical_line_gives_table_height_collision
#print axioms RhGap.rowContributionDefect_refinementEntry_iff
#print axioms RhGap.rowContributionDefect_grammarVoiceStep_iff_of_weight_ne_zero
#print axioms RhGap.finset_sum_comp_swap_of_mem
#print axioms RhGap.collective_column_projection_row_swap_invariant
#print axioms RhGap.collective_block_projection_row_swap_invariant
#print axioms RhGap.collective_grammarVoiceRow_row_swap_invariant
#print axioms RhGap.not_collectiveTableRowFaithfulnessObligation_of_window_defect
#print axioms RhGap.reflectConj_re
#print axioms RhGap.reflectConj_im
#print axioms RhGap.zetaZeroMultiplicity_reflectConj
#print axioms RhGap.tendsto_prime_cast_atTop
#print axioms RhGap.constant_reflected_difference_of_equal_steps
#print axioms RhGap.reflected_residue_difference_unbounded
#print axioms RhGap.reflected_offline_rows_have_contribution_defect
