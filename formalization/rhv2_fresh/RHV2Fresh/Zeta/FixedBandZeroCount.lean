/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Zeta.LocalZeroDensity
import RHV2Fresh.Prime.ExplicitFormula.ZeroSource

/-!
# RHV2 Fresh — the fixed unit band zero count, and a separated safe height

Authority: `docs/RHV2_STRATEGIE_MATHEMATIQUE.md` §70.

This module sits strictly *below* `RHV2Fresh.Prime.ExplicitFormula.ContourHeight`
in the import graph (it imports only `LocalZeroDensity` and `ZeroSource`), so
that `ContourHeight.lean` can in turn import it and make its choice of safe
contour height quantitatively separated from every genuine zero ordinate,
rather than merely zero-free.

It supplies, in order:

1. `thm_genuineZero_multiplicity_pos` — every genuine zero has multiplicity
   `>= 1`.
2. the generic four-quadrant multiplicity-weighted disc-folding machinery
   (`lem_divisor_eq_multiplicity`, `thm_discFinsetMultiplicity_le_log`,
   `lem_transform_in_band_disc`, `lem_fold_sum_le_log`), moved here from
   `UnitBandContribution.lean` because it is contour-free and is needed both
   by `UnitBandContribution.lean` (for its own unit band, which *does*
   involve `rSafeContourHeight`) and by the fixed-band count below.
3. `thm_fixedUnitBandMultiplicity_le_log` / `thm_fixedUnitBandOrdinates_card_le_log`
   — the *fixed* unit band `R < |Im rho| <= R + 1` (no `rSafeContourHeight`
   involved, so it can serve as an input to the construction of a safe
   height) carries `O(log R)` many genuine zero ordinates, counted with
   multiplicity or simply as a cardinality.
4. `thm_exists_separatedContourHeight` — a pigeonhole argument on `2*(N+1)`
   equally spaced candidate heights in `(R, R+1)` (`N` the ordinate count)
   produces a height `H` whose distance to every ordinate of the fixed band,
   and to every ordinate at or below `R`, is at least `c / log R` for a
   universal constant `c > 0`.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open Complex Filter Set Topology Metric
open scoped ComplexConjugate

noncomputable section

/-! ## Deliverable 1 — multiplicity of a genuine zero is positive -/

/-- **Every genuine zero has positive analytic multiplicity.**  Restatement of
`thm_nonTrivialZetaZero_multiplicityPositive` on the untyped multiplicity
`nZeroPointMultiplicity`, for direct reuse below. -/
theorem thm_genuineZero_multiplicity_pos {p : ℂ} (h : PIsNonTrivialZetaZero p) :
    1 ≤ nZeroPointMultiplicity p := by
  have := thm_nonTrivialZetaZero_multiplicityPositive (⟨p, h⟩ : TNonTrivialZetaZero)
  simpa [nZeroPointMultiplicity, nZetaZeroMultiplicity, cNonTrivialZetaZero] using this

/-! ## Deliverable 2 — point-level multiplicity symmetries -/

/-- Analytic multiplicity is invariant under Schwarz conjugation. -/
theorem thm_nZeroPointMultiplicity_conj (p : ℂ) :
    nZeroPointMultiplicity ((starRingEnd ℂ) p) = nZeroPointMultiplicity p := by
  unfold nZeroPointMultiplicity analyticOrderNatAt
  exact congrArg ENat.toNat (thm_riemannZeta_analyticOrder_conjugationInvariant p)

/-- Analytic multiplicity is invariant under the functional mirror
`s -> 1 - conj s`. -/
theorem thm_nZeroPointMultiplicity_mirror {p : ℂ} (h0 : 0 < p.re) (h1 : p.re < 1) :
    nZeroPointMultiplicity (1 - (starRingEnd ℂ) p) = nZeroPointMultiplicity p := by
  unfold nZeroPointMultiplicity analyticOrderNatAt
  have hConjRe : ((starRingEnd ℂ) p).re = p.re := Complex.conj_re p
  have h0' : 0 < ((starRingEnd ℂ) p).re := by rw [hConjRe]; exact h0
  have h1' : ((starRingEnd ℂ) p).re < 1 := by rw [hConjRe]; exact h1
  have hOrder := thm_riemannZeta_analyticOrder_oneSubInvariant ((starRingEnd ℂ) p) h0' h1'
  rw [thm_riemannZeta_analyticOrder_conjugationInvariant p] at hOrder
  exact congrArg ENat.toNat hOrder

/-- Analytic multiplicity of `1 - p` equals that of `p`, on the open strip. -/
theorem thm_nZeroPointMultiplicity_oneSub {p : ℂ} (h0 : 0 < p.re) (h1 : p.re < 1) :
    nZeroPointMultiplicity (1 - p) = nZeroPointMultiplicity p := by
  have hConjRe : ((starRingEnd ℂ) p).re = p.re := Complex.conj_re p
  have h0' : 0 < ((starRingEnd ℂ) p).re := by rw [hConjRe]; exact h0
  have h1' : ((starRingEnd ℂ) p).re < 1 := by rw [hConjRe]; exact h1
  have hMirror := thm_nZeroPointMultiplicity_mirror h0' h1'
  rw [Complex.conj_conj] at hMirror
  rw [hMirror]
  exact thm_nZeroPointMultiplicity_conj p

/-! ## Deliverable 3 — Finset form of the Jensen disc bound -/

/-- On the domain of analyticity, the multiplicity-weighted divisor of
`riemannZeta` agrees with `nZeroPointMultiplicity`. -/
theorem lem_divisor_eq_multiplicity {U : Set ℂ} (hf : AnalyticOnNhd ℂ riemannZeta U)
    {p : ℂ} (hp : p ∈ U) :
    (MeromorphicOn.divisor riemannZeta U p : ℝ) = (nZeroPointMultiplicity p : ℝ) := by
  have hd := MeromorphicOn.AnalyticOnNhd.divisor_apply hf hp
  unfold nZeroPointMultiplicity analyticOrderNatAt
  rcases eq_or_ne (analyticOrderAt riemannZeta p) ⊤ with hTop | hNotTop
  · rw [hd, hTop]; simp
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hNotTop
    rw [hd, ← hn]; simp

/-- Finset form of the unconditional local zero density: on any finite set of
points lying in the Jensen disc at height `T + 1 / 2`, the multiplicity-weighted
sum is `O(log T)`. -/
theorem thm_discFinsetMultiplicity_le_log :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 4 ≤ T → ∀ S : Finset ℂ,
      (∀ p ∈ S, p ∈ Metric.closedBall ((2:ℂ) + ((T + 1 / 2 : ℝ):ℂ) * Complex.I) (1.6:ℝ)) →
      ∑ p ∈ S, (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log T := by
  classical
  obtain ⟨K, hKpos, hBound⟩ := thm_localZeroDensity_le_log
  refine ⟨K, hKpos, fun T hT S hS => ?_⟩
  set c : ℂ := (2:ℂ) + ((T + 1 / 2 : ℝ):ℂ) * Complex.I with hc_def
  have hrabs : |(1.6:ℝ)| = (1.6:ℝ) := by norm_num
  have hAnalytic : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c |(1.6:ℝ)|) := by
    rw [hrabs]
    exact (lem_jensenDisc_analytic T hT).mono
      (Metric.closedBall_subset_closedBall (by norm_num))
  set D := MeromorphicOn.divisor riemannZeta (Metric.closedBall c |(1.6:ℝ)|) with hD_def
  have hSeq : ∑ p ∈ S, (nZeroPointMultiplicity p : ℝ) = ∑ p ∈ S, (D p : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpMem : p ∈ Metric.closedBall c |(1.6:ℝ)| := by rw [hrabs]; exact hS p hp
    exact (lem_divisor_eq_multiplicity hAnalytic hpMem).symm
  have hfin : Set.Finite D.support :=
    D.finiteSupport (isCompact_closedBall c |(1.6:ℝ)|)
  set t : Finset ℂ := hfin.toFinset ∪ S with ht_def
  have hsub : S ⊆ t := Finset.subset_union_right
  have hnonneg : ∀ i ∈ t, i ∉ S → (0:ℝ) ≤ (D i : ℝ) := by
    intro i _ _
    by_cases hiU : i ∈ Metric.closedBall c |(1.6:ℝ)|
    · rw [lem_divisor_eq_multiplicity hAnalytic hiU]
      exact Nat.cast_nonneg _
    · have hDi0 : D i = 0 := by
        rw [hD_def, MeromorphicOn.divisor_def]
        simp [hiU]
      rw [hDi0]
      norm_num
  have hStle : ∑ p ∈ S, (D p : ℝ) ≤ ∑ p ∈ t, (D p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  have hsupp_eq : Function.support (fun u => (D u : ℝ)) = D.support := by
    ext u
    simp [Function.mem_support]
  have hsupp_sub : Function.support (fun u => (D u : ℝ)) ⊆ (t : Set ℂ) := by
    rw [hsupp_eq]
    intro x hx
    rw [ht_def]
    simp only [Finset.coe_union, Set.mem_union]
    exact Or.inl (hfin.mem_toFinset.mpr hx)
  have heq2 : ∑ᶠ u, (D u : ℝ) = ∑ p ∈ t, (D p : ℝ) :=
    finsum_eq_finsetSum_of_support_subset _ hsupp_sub
  have hlog := hBound T hT
  rw [hSeq]
  calc ∑ p ∈ S, (D p : ℝ) ≤ ∑ p ∈ t, (D p : ℝ) := hStle
    _ = ∑ᶠ u, (D u : ℝ) := heq2.symm
    _ ≤ K * Real.log T := hlog

/-- A point whose real part lies in `[1 / 2, 1)` and whose imaginary part lies in
`(R, R+1)` sits in the Jensen disc `closedBall (2 + (R+1 / 2) I) 1.6`. -/
theorem lem_transform_in_band_disc {R : ℝ} {q : ℂ}
    (hRe1 : 1 / 2 ≤ q.re) (hRe2 : q.re < 1)
    (hIm1 : R < q.im) (hIm2 : q.im < R + 1) :
    q ∈ Metric.closedBall ((2:ℂ) + ((R + 1 / 2 : ℝ):ℂ) * Complex.I) (1.6:ℝ) := by
  rw [Metric.mem_closedBall, Complex.dist_eq, Complex.norm_def]
  apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1.6)).mpr
  rw [Complex.normSq_apply]
  have hReDiff : (q - ((2:ℂ) + ((R + 1 / 2 : ℝ):ℂ) * Complex.I)).re = q.re - 2 := by simp
  have hImDiff : (q - ((2:ℂ) + ((R + 1 / 2 : ℝ):ℂ) * Complex.I)).im = q.im - (R + 1 / 2) := by simp
  rw [hReDiff, hImDiff]
  nlinarith [hRe1, hRe2, hIm1, hIm2]

/-- Generic quadrant-folding step: if an injective transport `f` sends every
point of a Finset `S` inside the fixed-radius Jensen disc while preserving
analytic multiplicity, then the multiplicity-weighted sum over `S` is
`O(log R)`. -/
theorem lem_fold_sum_le_log
    {R : ℝ} (hR : 4 ≤ R) {K : ℝ}
    (hBound : ∀ T : ℝ, 4 ≤ T → ∀ S : Finset ℂ,
      (∀ p ∈ S, p ∈ Metric.closedBall ((2:ℂ) + ((T + 1 / 2 : ℝ):ℂ) * Complex.I) (1.6:ℝ)) →
      ∑ p ∈ S, (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log T)
    {S : Finset ℂ} {f : ℂ → ℂ} (hInj : Function.Injective f)
    (hTransform : ∀ p ∈ S,
      nZeroPointMultiplicity (f p) = nZeroPointMultiplicity p ∧
        1 / 2 ≤ (f p).re ∧ (f p).re < 1 ∧ R < (f p).im ∧ (f p).im < R + 1) :
    ∑ p ∈ S, (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log R := by
  classical
  have hEqImage : ∑ p ∈ S, (nZeroPointMultiplicity p : ℝ)
      = ∑ q ∈ S.image f, (nZeroPointMultiplicity q : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ hab => hInj hab)]
    exact Finset.sum_congr rfl (fun p hp => by rw [(hTransform p hp).1])
  rw [hEqImage]
  apply hBound R hR
  intro q hq
  simp only [Finset.mem_image] at hq
  obtain ⟨p, hp, hfp⟩ := hq
  obtain ⟨_, h1, h2, h3, h4⟩ := hTransform p hp
  rw [← hfp]
  exact lem_transform_in_band_disc h1 h2 h3 h4

/-! ## Deliverable 4 — the fixed unit band multiplicity/cardinality bound -/

open Classical in
/-- The genuine zeros lying in the *fixed* unit band `R < |Im rho| <= R + 1`.
Unlike `finsetUnitZeroBand`, this band does not involve `rSafeContourHeight`,
so it may serve as an input to the construction of a safe height. -/
def finsetFixedUnitZeroBand (R : ℝ) : Finset ℂ :=
  finsetSymmetricZeroWindow (R + 1) \ finsetSymmetricZeroWindow R

/-- Membership in the fixed unit zero band. -/
theorem thm_mem_finsetFixedUnitZeroBand {R : ℝ} {p : ℂ} :
    p ∈ finsetFixedUnitZeroBand R ↔
      PIsNonTrivialZetaZero p ∧ R < |p.im| ∧ |p.im| ≤ R + 1 := by
  unfold finsetFixedUnitZeroBand
  rw [Finset.mem_sdiff, thm_mem_finsetSymmetricZeroWindow, thm_mem_finsetSymmetricZeroWindow]
  constructor
  · rintro ⟨⟨hGenuine, hHigh⟩, hNotLow⟩
    refine ⟨hGenuine, ?_, hHigh⟩
    by_contra hLe
    exact hNotLow ⟨hGenuine, not_lt.mp hLe⟩
  · rintro ⟨hGenuine, hGt, hHigh⟩
    exact ⟨⟨hGenuine, hHigh⟩, fun hLow => absurd hLow.2 (not_le.mpr hGt)⟩

/-- Non-strict variant of `lem_transform_in_band_disc`: the fixed band's upper
edge `q.im = R + 1` is allowed (the safe-height band's upper edge was strict,
`q.im < rSafeContourHeight R < R + 1`; here the band itself reaches `R + 1`). -/
theorem lem_transform_in_band_disc' {R : ℝ} {q : ℂ}
    (hRe1 : 1 / 2 ≤ q.re) (hRe2 : q.re < 1)
    (hIm1 : R < q.im) (hIm2 : q.im ≤ R + 1) :
    q ∈ Metric.closedBall ((2:ℂ) + ((R + 1 / 2 : ℝ):ℂ) * Complex.I) (1.6:ℝ) := by
  rw [Metric.mem_closedBall, Complex.dist_eq, Complex.norm_def]
  apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1.6)).mpr
  rw [Complex.normSq_apply]
  have hReDiff : (q - ((2:ℂ) + ((R + 1 / 2 : ℝ):ℂ) * Complex.I)).re = q.re - 2 := by simp
  have hImDiff : (q - ((2:ℂ) + ((R + 1 / 2 : ℝ):ℂ) * Complex.I)).im = q.im - (R + 1 / 2) := by simp
  rw [hReDiff, hImDiff]
  nlinarith [hRe1, hRe2, hIm1, hIm2]

/-- Non-strict variant of `lem_fold_sum_le_log`, folding through the closed
upper edge `(f p).im <= R + 1`. -/
theorem lem_fold_sum_le_log'
    {R : ℝ} (hR : 4 ≤ R) {K : ℝ}
    (hBound : ∀ T : ℝ, 4 ≤ T → ∀ S : Finset ℂ,
      (∀ p ∈ S, p ∈ Metric.closedBall ((2:ℂ) + ((T + 1 / 2 : ℝ):ℂ) * Complex.I) (1.6:ℝ)) →
      ∑ p ∈ S, (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log T)
    {S : Finset ℂ} {f : ℂ → ℂ} (hInj : Function.Injective f)
    (hTransform : ∀ p ∈ S,
      nZeroPointMultiplicity (f p) = nZeroPointMultiplicity p ∧
        1 / 2 ≤ (f p).re ∧ (f p).re < 1 ∧ R < (f p).im ∧ (f p).im ≤ R + 1) :
    ∑ p ∈ S, (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log R := by
  classical
  have hEqImage : ∑ p ∈ S, (nZeroPointMultiplicity p : ℝ)
      = ∑ q ∈ S.image f, (nZeroPointMultiplicity q : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ hab => hInj hab)]
    exact Finset.sum_congr rfl (fun p hp => by rw [(hTransform p hp).1])
  rw [hEqImage]
  apply hBound R hR
  intro q hq
  simp only [Finset.mem_image] at hq
  obtain ⟨p, hp, hfp⟩ := hq
  obtain ⟨_, h1, h2, h3, h4⟩ := hTransform p hp
  rw [← hfp]
  exact lem_transform_in_band_disc' h1 h2 h3 h4

set_option maxHeartbeats 1000000 in
-- Same four-quadrant fold as `thm_bandMultiplicity_le_log`, replayed on the
-- fixed band `R < |Im rho| <= R + 1`; the extra rewrites push elaboration
-- past the default heartbeat limit.
/-- **The multiplicity-weighted sum over the fixed unit band is `O(log R)`.** -/
theorem thm_fixedUnitBandMultiplicity_le_log :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 4 ≤ R →
      ∑ p ∈ finsetFixedUnitZeroBand R, (nZeroPointMultiplicity p : ℝ) ≤ 4 * K * Real.log R := by
  obtain ⟨K, hKpos, hBound⟩ := thm_discFinsetMultiplicity_le_log
  refine ⟨K, hKpos, fun R hR => ?_⟩
  have hR0 : (0:ℝ) < R := by linarith
  set band := finsetFixedUnitZeroBand R with hband_def
  have hExtract : ∀ {p : ℂ}, p ∈ band →
      (0 < p.re ∧ p.re < 1) ∧ R < |p.im| ∧ |p.im| ≤ R + 1 := by
    intro p hp
    obtain ⟨hGen, hGt, hLe⟩ := thm_mem_finsetFixedUnitZeroBand.mp hp
    exact ⟨⟨hGen.2.1, hGen.2.2⟩, hGt, hLe⟩
  have hNegIm : ∀ {p : ℂ}, p ∈ band → ¬ (0 < p.im) → p.im < 0 := by
    intro p hp hNotPos
    obtain ⟨_, hGt, _⟩ := hExtract hp
    have hAbsPos : (0:ℝ) < |p.im| := lt_trans hR0 hGt
    have hNe : p.im ≠ 0 := abs_pos.mp hAbsPos
    exact lt_of_le_of_ne (not_lt.mp hNotPos) hNe
  -- Quadrant 1: im > 0, re ≥ 1 / 2, transported by the identity.
  have hT1 : ∀ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => 1 / 2 ≤ p.re),
      nZeroPointMultiplicity (id p) = nZeroPointMultiplicity p ∧
        1 / 2 ≤ (id p : ℂ).re ∧ (id p : ℂ).re < 1 ∧ R < (id p : ℂ).im ∧ (id p : ℂ).im ≤ R + 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨hBand, hIm⟩, hRe⟩ := hp
    obtain ⟨⟨_, hReLt1⟩, hGt, hLe⟩ := hExtract hBand
    have habs : |p.im| = p.im := abs_of_pos hIm
    refine ⟨rfl, hRe, hReLt1, ?_, ?_⟩
    · rw [habs] at hGt; exact hGt
    · rwa [habs] at hLe
  have hQ1 : ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => 1 / 2 ≤ p.re),
      (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log R :=
    lem_fold_sum_le_log' hR hBound (f := id) (fun _ _ h => h) hT1
  -- Quadrant 2: im > 0, re < 1 / 2, transported by `1 - conj ·`.
  have hT2 : ∀ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => ¬ (1 / 2 ≤ p.re)),
      nZeroPointMultiplicity (1 - (starRingEnd ℂ) p) = nZeroPointMultiplicity p ∧
        1 / 2 ≤ (1 - (starRingEnd ℂ) p).re ∧ (1 - (starRingEnd ℂ) p).re < 1 ∧
          R < (1 - (starRingEnd ℂ) p).im ∧ (1 - (starRingEnd ℂ) p).im ≤ R + 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨hBand, hIm⟩, hRe⟩ := hp
    obtain ⟨⟨hRePos, hReLt1⟩, hGt, hLe⟩ := hExtract hBand
    have hReLtHalf : p.re < 1 / 2 := not_le.mp hRe
    have habs : |p.im| = p.im := abs_of_pos hIm
    have hqRe : (1 - (starRingEnd ℂ) p).re = 1 - p.re := by simp
    have hqIm : (1 - (starRingEnd ℂ) p).im = p.im := by simp
    refine ⟨thm_nZeroPointMultiplicity_mirror hRePos hReLt1, ?_, ?_, ?_, ?_⟩
    · rw [hqRe]; linarith
    · rw [hqRe]; linarith
    · rw [hqIm, ← habs]; exact hGt
    · rw [hqIm]; rwa [habs] at hLe
  have hQ2 : ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => ¬ (1 / 2 ≤ p.re)),
      (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log R :=
    lem_fold_sum_le_log' hR hBound
      (f := fun p => 1 - (starRingEnd ℂ) p)
      (by
        intro a b hab
        have : (starRingEnd ℂ) a = (starRingEnd ℂ) b := sub_right_injective hab
        exact (starRingEnd ℂ).injective this)
      hT2
  -- Quadrant 3: im ≤ 0, re ≥ 1 / 2, transported by `conj ·`.
  have hT3 : ∀ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => 1 / 2 ≤ p.re),
      nZeroPointMultiplicity ((starRingEnd ℂ) p) = nZeroPointMultiplicity p ∧
        1 / 2 ≤ ((starRingEnd ℂ) p).re ∧ ((starRingEnd ℂ) p).re < 1 ∧
          R < ((starRingEnd ℂ) p).im ∧ ((starRingEnd ℂ) p).im ≤ R + 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨hBand, hNotIm⟩, hRe⟩ := hp
    obtain ⟨⟨_, hReLt1⟩, hGt, hLe⟩ := hExtract hBand
    have hImNeg : p.im < 0 := hNegIm hBand hNotIm
    have habs : |p.im| = -p.im := abs_of_neg hImNeg
    have hqRe : ((starRingEnd ℂ) p).re = p.re := Complex.conj_re p
    have hqIm : ((starRingEnd ℂ) p).im = -p.im := Complex.conj_im p
    refine ⟨thm_nZeroPointMultiplicity_conj p, ?_, ?_, ?_, ?_⟩
    · rw [hqRe]; exact hRe
    · rw [hqRe]; exact hReLt1
    · rw [hqIm, ← habs]; exact hGt
    · rw [hqIm]; rwa [habs] at hLe
  have hQ3 : ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => 1 / 2 ≤ p.re),
      (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log R :=
    lem_fold_sum_le_log' hR hBound (f := starRingEnd ℂ) (starRingEnd ℂ).injective hT3
  -- Quadrant 4: im ≤ 0, re < 1 / 2, transported by `1 - ·`.
  have hT4 : ∀ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => ¬ (1 / 2 ≤ p.re)),
      nZeroPointMultiplicity (1 - p) = nZeroPointMultiplicity p ∧
        1 / 2 ≤ (1 - p).re ∧ (1 - p).re < 1 ∧ R < (1 - p).im ∧ (1 - p).im ≤ R + 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨hBand, hNotIm⟩, hRe⟩ := hp
    obtain ⟨⟨hRePos, hReLt1⟩, hGt, hLe⟩ := hExtract hBand
    have hReLtHalf : p.re < 1 / 2 := not_le.mp hRe
    have hImNeg : p.im < 0 := hNegIm hBand hNotIm
    have habs : |p.im| = -p.im := abs_of_neg hImNeg
    have hqRe : (1 - p).re = 1 - p.re := by simp
    have hqIm : (1 - p).im = -p.im := by simp
    refine ⟨thm_nZeroPointMultiplicity_oneSub hRePos hReLt1, ?_, ?_, ?_, ?_⟩
    · rw [hqRe]; linarith
    · rw [hqRe]; linarith
    · rw [hqIm, ← habs]; exact hGt
    · rw [hqIm]; rwa [habs] at hLe
  have hQ4 : ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => ¬ (1 / 2 ≤ p.re)),
      (nZeroPointMultiplicity p : ℝ) ≤ K * Real.log R :=
    lem_fold_sum_le_log' hR hBound (f := fun p => 1 - p) sub_right_injective hT4
  -- Assemble the four quadrants into the whole band.
  have hSplit1 :
      ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => 1 / 2 ≤ p.re),
          (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => ¬ (1 / 2 ≤ p.re)),
          (nZeroPointMultiplicity p : ℝ)
      = ∑ p ∈ band.filter (fun p => 0 < p.im), (nZeroPointMultiplicity p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not (band.filter (fun p => 0 < p.im))
      (fun p => 1 / 2 ≤ p.re) (fun p => (nZeroPointMultiplicity p : ℝ))
  have hSplit2 :
      ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => 1 / 2 ≤ p.re),
          (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => ¬ (1 / 2 ≤ p.re)),
          (nZeroPointMultiplicity p : ℝ)
      = ∑ p ∈ band.filter (fun p => ¬ (0 < p.im)), (nZeroPointMultiplicity p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not (band.filter (fun p => ¬ (0 < p.im)))
      (fun p => 1 / 2 ≤ p.re) (fun p => (nZeroPointMultiplicity p : ℝ))
  have hSplit3 :
      ∑ p ∈ band.filter (fun p => 0 < p.im), (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ band.filter (fun p => ¬ (0 < p.im)), (nZeroPointMultiplicity p : ℝ)
      = ∑ p ∈ band, (nZeroPointMultiplicity p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not band (fun p => 0 < p.im)
      (fun p => (nZeroPointMultiplicity p : ℝ))
  have hTotal : ∑ p ∈ band, (nZeroPointMultiplicity p : ℝ) =
      ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => 1 / 2 ≤ p.re),
          (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ (band.filter (fun p => 0 < p.im)).filter (fun p => ¬ (1 / 2 ≤ p.re)),
          (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => 1 / 2 ≤ p.re),
          (nZeroPointMultiplicity p : ℝ) +
        ∑ p ∈ (band.filter (fun p => ¬ (0 < p.im))).filter (fun p => ¬ (1 / 2 ≤ p.re)),
          (nZeroPointMultiplicity p : ℝ) := by
    rw [← hSplit3, ← hSplit1, ← hSplit2]; ring
  rw [hTotal]
  linarith [hQ1, hQ2, hQ3, hQ4]

/-- **The number of distinct genuine zero ordinates in the fixed unit band is
`O(log R)`.**  Immediate corollary of the multiplicity bound together with
`thm_genuineZero_multiplicity_pos` (each ordinate carries multiplicity `>= 1`,
so the cardinality of the band is dominated by the multiplicity-weighted
sum, and the image cardinality by the band's). -/
theorem thm_fixedUnitBandOrdinates_card_le_log :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 4 ≤ R →
      ((finsetFixedUnitZeroBand R).image (fun p => |p.im|)).card ≤ 4 * K * Real.log R := by
  obtain ⟨K, hKpos, hBound⟩ := thm_fixedUnitBandMultiplicity_le_log
  refine ⟨K, hKpos, fun R hR => ?_⟩
  have hcardImg : ((finsetFixedUnitZeroBand R).image (fun p => |p.im|)).card
      ≤ (finsetFixedUnitZeroBand R).card := Finset.card_image_le
  have hOnePos : ∀ p ∈ finsetFixedUnitZeroBand R, (1:ℝ) ≤ (nZeroPointMultiplicity p : ℝ) := by
    intro p hp
    obtain ⟨hGen, _, _⟩ := thm_mem_finsetFixedUnitZeroBand.mp hp
    exact_mod_cast thm_genuineZero_multiplicity_pos hGen
  have hcardSum : ((finsetFixedUnitZeroBand R).card : ℝ)
      ≤ ∑ p ∈ finsetFixedUnitZeroBand R, (nZeroPointMultiplicity p : ℝ) := by
    calc ((finsetFixedUnitZeroBand R).card : ℝ)
        = ∑ _p ∈ finsetFixedUnitZeroBand R, (1:ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ p ∈ finsetFixedUnitZeroBand R, (nZeroPointMultiplicity p : ℝ) :=
          Finset.sum_le_sum hOnePos
  calc (((finsetFixedUnitZeroBand R).image (fun p => |p.im|)).card : ℝ)
      ≤ ((finsetFixedUnitZeroBand R).card : ℝ) := by exact_mod_cast hcardImg
    _ ≤ ∑ p ∈ finsetFixedUnitZeroBand R, (nZeroPointMultiplicity p : ℝ) := hcardSum
    _ ≤ 4 * K * Real.log R := hBound R hR

/-! ## Deliverable 5 — the target: a quantitatively separated safe height -/

/-- **A quantitatively separated safe contour height exists.**  For a
universal constant `c > 0`, every truncation level `R >= 4` admits a height
`H` in `(R, R + 1)` whose distance to *every* genuine zero ordinate at height
`<= R + 1` is at least `c / log R`. -/
theorem thm_exists_separatedContourHeight :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 4 ≤ R → ∃ H : ℝ,
      R < H ∧ H < R + 1 ∧
      ∀ p : ℂ, PIsNonTrivialZetaZero p → |p.im| ≤ R + 1 →
        c / Real.log R ≤ |(H - |p.im|)| := by
  classical
  obtain ⟨K, hKpos, hCardBound⟩ := thm_fixedUnitBandOrdinates_card_le_log
  refine ⟨1 / (4 * (4 * K + 1)), by positivity, fun R hR => ?_⟩
  have hR0 : (0:ℝ) < R := by linarith
  -- `log R > 1`: `log 4 > 1` since `exp 1 < 2.72 < 4`, and `log` is monotone.
  have hlog4_gt1 : (1:ℝ) < Real.log 4 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 4)).mpr hexp
  have hlogR_ge4 : Real.log 4 ≤ Real.log R :=
    (Real.log_le_log_iff (by norm_num) hR0).mpr hR
  have hlogR_gt1 : (1:ℝ) < Real.log R := lt_of_lt_of_le hlog4_gt1 hlogR_ge4
  -- The ordinate set of the fixed band, its cardinality `N`, and `M := N + 1`.
  set ordinates : Finset ℝ := (finsetFixedUnitZeroBand R).image (fun p => |p.im|)
    with hord_def
  set N : ℕ := ordinates.card with hN_def
  set M : ℕ := N + 1 with hM_def
  have hMpos : 0 < M := Nat.succ_pos _
  have hMposR : (0:ℝ) < (M:ℝ) := by exact_mod_cast hMpos
  have hNcast_le : (N:ℝ) ≤ 4 * K * Real.log R := hCardBound R hR
  have hMcast : (M:ℝ) = (N:ℝ) + 1 := by rw [hM_def]; push_cast; ring
  have hMcast_le : (M:ℝ) ≤ 4 * K * Real.log R + 1 := by rw [hMcast]; linarith [hNcast_le]
  have hMcast_le2 : (M:ℝ) ≤ (4 * K + 1) * Real.log R := by
    have hexpand : (4 * K + 1) * Real.log R = 4 * K * Real.log R + Real.log R := by ring
    rw [hexpand]; linarith [hMcast_le, hlogR_gt1]
  -- The quantitative division bound: `1 / (4 * (4K+1)) / log R <= 1 / (4M)`.
  have hfinal : (1 / (4 * (4 * K + 1))) / Real.log R ≤ 1 / (4 * (M:ℝ)) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc 4 * (M:ℝ) ≤ 4 * ((4 * K + 1) * Real.log R) := by linarith [hMcast_le2]
      _ = 4 * (4 * K + 1) * Real.log R := by ring
  -- The grid of `2M` equally spaced candidate midpoints in `(R, R+1)`.
  set mid : ℕ → ℝ := fun j => R + (2 * (j:ℝ) + 1) / (4 * (M:ℝ)) with hmid_def
  have hmid_diff : ∀ j k : ℕ, mid j - mid k = ((j:ℝ) - (k:ℝ)) / (2 * (M:ℝ)) := by
    intro j k
    simp only [hmid_def]
    field_simp
    ring
  have hgrid_sep : ∀ {j k : ℕ}, j ≠ k → (1:ℝ) / (2 * (M:ℝ)) ≤ |mid j - mid k| := by
    intro j k hjk
    have hone_le : (1:ℝ) ≤ |(j:ℝ) - (k:ℝ)| := by
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have h1 : j + 1 ≤ k := by omega
        have h1' : (j:ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast h1
        rw [abs_of_neg (by linarith : (j:ℝ) - (k:ℝ) < 0)]
        linarith
      · have h1 : k + 1 ≤ j := by omega
        have h1' : (k:ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast h1
        rw [abs_of_pos (by linarith : (0:ℝ) < (j:ℝ) - (k:ℝ))]
        linarith
    rw [hmid_diff, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * (M:ℝ))]
    exact div_le_div_of_nonneg_right hone_le (by positivity)
  -- The bad grid indices: those within `1/(4M)` of some ordinate.
  set bad : Finset ℕ :=
      (Finset.range (2 * M)).filter (fun j => ∃ γ ∈ ordinates, |mid j - γ| < 1 / (4 * (M:ℝ)))
    with hbad_def
  have hchoice : ∀ j ∈ bad, ∃ γ ∈ ordinates, |mid j - γ| < 1 / (4 * (M:ℝ)) := by
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  -- Injective witness map `bad → ordinates`.
  let g : ℕ → ℝ := fun j =>
    if h : ∃ γ ∈ ordinates, |mid j - γ| < 1 / (4 * (M:ℝ)) then h.choose else 0
  have hg_spec : ∀ {j : ℕ}, (∃ γ ∈ ordinates, |mid j - γ| < 1 / (4 * (M:ℝ))) →
      g j ∈ ordinates ∧ |mid j - g j| < 1 / (4 * (M:ℝ)) := by
    intro j hj
    have hgj : g j = hj.choose := dif_pos hj
    rw [hgj]
    exact hj.choose_spec
  have hg_maps : ∀ j ∈ bad, g j ∈ ordinates := fun j hj => (hg_spec (hchoice j hj)).1
  have hg_inj : Set.InjOn g (bad : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    by_contra hne
    have h1 := (hg_spec (hchoice j1 hj1)).2
    have h2 := (hg_spec (hchoice j2 hj2)).2
    rw [heq] at h1
    have htri : |mid j1 - mid j2| ≤ |mid j1 - g j2| + |g j2 - mid j2| := by
      have hEq : mid j1 - mid j2 = (mid j1 - g j2) + (g j2 - mid j2) := by ring
      calc |mid j1 - mid j2| = |(mid j1 - g j2) + (g j2 - mid j2)| := by rw [hEq]
        _ ≤ |mid j1 - g j2| + |g j2 - mid j2| := abs_add_le _ _
    have h2' : |g j2 - mid j2| < 1 / (4 * (M:ℝ)) := by rw [abs_sub_comm]; exact h2
    have hlt : |mid j1 - mid j2| < 1 / (2 * (M:ℝ)) := by
      have hsplit : (1:ℝ) / (4 * (M:ℝ)) + 1 / (4 * (M:ℝ)) = 1 / (2 * (M:ℝ)) := by
        field_simp; ring
      calc |mid j1 - mid j2| ≤ |mid j1 - g j2| + |g j2 - mid j2| := htri
        _ < 1 / (4 * (M:ℝ)) + 1 / (4 * (M:ℝ)) := by linarith [h1, h2']
        _ = 1 / (2 * (M:ℝ)) := hsplit
    have hge := hgrid_sep hne
    linarith [hlt, hge]
  have hcard_bad_le : bad.card ≤ N := Finset.card_le_card_of_injOn g hg_maps hg_inj
  have hcard_lt : bad.card < (Finset.range (2 * M)).card := by
    rw [Finset.card_range]; omega
  obtain ⟨j, hjmem, hjnotbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hj_lt : j < 2 * M := Finset.mem_range.mp hjmem
  set H := mid j with hH_def
  have hH_gt : R < H := by
    rw [hH_def, hmid_def]
    have : (0:ℝ) < (2 * (j:ℝ) + 1) / (4 * (M:ℝ)) := by positivity
    linarith
  have hH_lt : H < R + 1 := by
    rw [hH_def, hmid_def]
    have hj_lt' : j + 1 ≤ 2 * M := by omega
    have hjR : (j:ℝ) + 1 ≤ 2 * (M:ℝ) := by exact_mod_cast hj_lt'
    have hbnd : (2 * (j:ℝ) + 1) / (4 * (M:ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  refine ⟨H, hH_gt, hH_lt, ?_⟩
  intro p hGenuine hleR1
  by_cases hcaseA : |p.im| ≤ R
  · -- `|p.im| <= R`: `H - |p.im| >= H - R = (2j+1)/(4M) >= 1/(4M)`.
    have hHR : H - R = (2 * (j:ℝ) + 1) / (4 * (M:ℝ)) := by rw [hH_def, hmid_def]; ring
    have hHRpos : (0:ℝ) < (2 * (j:ℝ) + 1) / (4 * (M:ℝ)) := by positivity
    have hHmR : (0:ℝ) < H - R := by rw [hHR]; exact hHRpos
    have hHm : H - R ≤ H - |p.im| := by linarith
    have hone_le_two : (1:ℝ) ≤ 2 * (j:ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) j; linarith
    have hge1 : (1:ℝ) / (4 * (M:ℝ)) ≤ H - |p.im| := by
      have hstep : (1:ℝ) / (4 * (M:ℝ)) ≤ (2 * (j:ℝ) + 1) / (4 * (M:ℝ)) :=
        div_le_div_of_nonneg_right hone_le_two (by positivity)
      rw [← hHR] at hstep
      linarith [hstep, hHm]
    have habsH : |(H - |p.im|)| = H - |p.im| := abs_of_pos (by linarith [hHm, hHmR])
    rw [habsH]
    calc (1 / (4 * (4 * K + 1))) / Real.log R ≤ 1 / (4 * (M:ℝ)) := hfinal
      _ ≤ H - |p.im| := hge1
  · -- `R < |p.im| <= R + 1`: `p` sits in the fixed band, so `|p.im|` is an
    -- ordinate, and `j ∉ bad` puts it at distance `>= 1/(4M)` from `H = mid j`.
    replace hcaseA : R < |p.im| := not_le.mp hcaseA
    have hmemband : p ∈ finsetFixedUnitZeroBand R :=
      thm_mem_finsetFixedUnitZeroBand.mpr ⟨hGenuine, hcaseA, hleR1⟩
    have hmemord : |p.im| ∈ ordinates := Finset.mem_image_of_mem _ hmemband
    have hnotclose : ¬ |(mid j - |p.im|)| < 1 / (4 * (M:ℝ)) := by
      intro hclose
      exact hjnotbad (Finset.mem_filter.mpr ⟨hjmem, |p.im|, hmemord, hclose⟩)
    have hge : (1:ℝ) / (4 * (M:ℝ)) ≤ |(H - |p.im|)| := by
      rw [hH_def]; exact not_lt.mp hnotclose
    calc (1 / (4 * (4 * K + 1))) / Real.log R ≤ 1 / (4 * (M:ℝ)) := hfinal
      _ ≤ |(H - |p.im|)| := hge

end

end RHV2Fresh
