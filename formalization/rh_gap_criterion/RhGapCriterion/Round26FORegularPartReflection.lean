/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FNPrimeChannelRegularPart
import RhGapCriterion.LiZeroSideAmplification

/-!
# Tour 10EK / Round 26-FO — conjugation and functional reflection of the regular datum

The reflection partner used by the carrier is `1 - conj rho`.  This module therefore keeps the
two genuine operations separate: first Schwarz conjugation, then the completed-zeta functional
equation.  The correction term is the logarithmic derivative of the canonical archimedean
factor `Gammaℝ⁻¹`; no free constant is introduced.
-/

open Complex Filter Set
open scoped Topology ComplexConjugate

noncomputable section

namespace RhGap

/-- The conjugate true zero, kept separate from functional reflection. -/
noncomputable def conjugateTrueZero
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    {z : ℂ // IsNontrivialZetaZero z} :=
  ⟨conj (rho : ℂ), (isNontrivialZetaZero_conj_iff (rho : ℂ)).mpr rho.property⟩

@[simp] theorem conjugateTrueZero_coe
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    ((conjugateTrueZero rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) = conj (rho : ℂ) := rfl

/-- Schwarz reflection for the logarithmic derivative away from the pole. -/
theorem logDeriv_riemannZeta_conj {s : ℂ} (hs : s ≠ 1) :
    logDeriv riemannZeta (conj s) = conj (logDeriv riemannZeta s) := by
  have heq : riemannZeta =ᶠ[𝓝 s] (conj ∘ riemannZeta ∘ conj) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    exact riemannZeta_eq_conjRiemannZetaConj hz
  have hderiv0 :
      deriv riemannZeta s = deriv (conj ∘ riemannZeta ∘ conj) s := heq.deriv_eq
  have hderiv : deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
    rw [deriv_conj_conj] at hderiv0
    have h := congrArg conj hderiv0
    simpa using h.symm
  rw [logDeriv_apply, logDeriv_apply, hderiv, ← riemannZeta_conj hs, map_div₀]

/-- Complex conjugation maps the punctured neighborhood of `conj rho` to that of `rho`. -/
theorem tendsto_conj_punctured (rho : ℂ) :
    Tendsto conj (𝓝[≠] (conj rho)) (𝓝[≠] rho) := by
  rw [tendsto_nhdsWithin_iff]
  have ht : Tendsto conj (𝓝 (conj rho)) (𝓝 rho) := by
    simpa only [Complex.conj_conj] using Complex.continuous_conj.tendsto (conj rho)
  refine ⟨ht.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_compl_iff, mem_singleton_iff] at hs ⊢
  intro h
  apply hs
  have hc := congrArg conj h
  simpa using hc

/-- The canonical regular datum commutes with Schwarz conjugation. -/
theorem zetaLogDerivRegularDatum_conj
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    zetaLogDerivRegularDatum (conjugateTrueZero rho) =
      conj (zetaLogDerivRegularDatum rho) := by
  have hbase := (zetaLogDerivRegularDatum_spec rho).comp
    (tendsto_conj_punctured (rho : ℂ))
  have hconj :
      Tendsto
        (fun s : ℂ => conj
          (-logDeriv riemannZeta (conj s) +
            (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (conj s - (rho : ℂ))))
        (𝓝[≠] (conj (rho : ℂ)))
        (𝓝 (conj (zetaLogDerivRegularDatum rho))) :=
    (Complex.continuous_conj.tendsto _).comp hbase
  have heq :
      (fun s : ℂ => conj
          (-logDeriv riemannZeta (conj s) +
            (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (conj s - (rho : ℂ))))
        =ᶠ[𝓝[≠] (conj (rho : ℂ))]
      (fun s : ℂ => -logDeriv riemannZeta s +
        (zetaZeroMultiplicity (conj (rho : ℂ)) : ℂ) /
          (s - conj (rho : ℂ))) := by
    have hnotone : ∀ᶠ s in 𝓝[≠] (conj (rho : ℂ)), s ≠ 1 := by
      have hc1 : conj (rho : ℂ) ≠ 1 := zetaZero_ne_one (conjugateTrueZero rho).property.1
      exact (continuousAt_id.eventually_ne hc1).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnotone] with s hs
    rw [map_add, map_neg, map_div₀, map_natCast, map_sub, Complex.conj_conj,
      logDeriv_riemannZeta_conj hs, zetaZeroMultiplicity_conj rho.property.1]
    simp only [Complex.conj_conj]
  have hcand :
      IsZetaLogDerivRegularDatum (conj (rho : ℂ))
        (conj (zetaLogDerivRegularDatum rho)) :=
    hconj.congr' heq
  exact tendsto_nhds_unique (zetaLogDerivRegularDatum_spec (conjugateTrueZero rho)) hcand

/-! ## Functional reflection with the archimedean correction kept explicit -/

/-- Canonical archimedean factor in `ζ = completedZeta * Gammaℝ⁻¹`. -/
noncomputable def zetaArchimedeanInverse (s : ℂ) : ℂ := (Complex.Gammaℝ s)⁻¹

/-- Explicit correction entering the reflected regular datum. -/
noncomputable def zetaArchimedeanLogDeriv (s : ℂ) : ℂ :=
  logDeriv zetaArchimedeanInverse s

/-- Logarithmic derivative of the completed functional equation. -/
theorem logDeriv_completedRiemannZeta_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv completedRiemannZeta (1 - s) =
      -logDeriv completedRiemannZeta s := by
  have href0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have href1 : 1 - s ≠ 1 := by
    intro h
    exact hs0 (sub_eq_self.mp h)
  have hcomp : HasDerivAt
      (fun z : ℂ => completedRiemannZeta (1 - z))
      (-deriv completedRiemannZeta (1 - s)) s :=
    (differentiableAt_completedZeta href0 href1).hasDerivAt.comp_const_sub 1 s
  have hfun :
      (fun z : ℂ => completedRiemannZeta (1 - z)) =
        completedRiemannZeta := by
    funext z
    exact completedRiemannZeta_one_sub z
  have hd := congrArg (fun f : ℂ → ℂ => deriv f s) hfun
  rw [hcomp.deriv] at hd
  rw [logDeriv_apply, logDeriv_apply, completedRiemannZeta_one_sub]
  rw [← hd]
  ring

/-- Local product decomposition of the logarithmic derivative, with all nonvanishing
conditions discharged in the open critical strip. -/
theorem logDeriv_riemannZeta_eq_completed_add_archimedean
    {s : ℂ} (hpos : 0 < s.re) (hs1 : s ≠ 1) (hzeta : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s =
      logDeriv completedRiemannZeta s + zetaArchimedeanLogDeriv s := by
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hpos
  have heq := riemannZeta_eventuallyEq_completed_mul_GammaR_inv hpos
  have hval : riemannZeta s =
      completedRiemannZeta s * zetaArchimedeanInverse s := by
    simpa [zetaArchimedeanInverse] using heq.eq_of_nhds
  have hinv : zetaArchimedeanInverse s ≠ 0 := by
    exact inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hpos)
  have hcompleted : completedRiemannZeta s ≠ 0 := by
    have hp : completedRiemannZeta s * zetaArchimedeanInverse s ≠ 0 := by
      rwa [← hval]
    exact (mul_ne_zero_iff.mp hp).1
  have hlogeq : logDeriv riemannZeta s =
      logDeriv (fun z : ℂ =>
        completedRiemannZeta z * zetaArchimedeanInverse z) s := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
    rfl
  rw [hlogeq, logDeriv_mul s hcompleted hinv
    (differentiableAt_completedZeta hs0 hs1)
    Complex.differentiable_Gammaℝ_inv.differentiableAt]
  rfl

/-- Pointwise functional reflection of `-ζ'/ζ`, valid off the paired zeros.  The two
archimedean terms are explicit and no value is assigned at a zero. -/
theorem negLogDeriv_riemannZeta_one_sub
    {s : ℂ} (hpos : 0 < s.re) (hlt : s.re < 1)
    (hzeta : riemannZeta s ≠ 0) (hzeta_ref : riemannZeta (1 - s) ≠ 0) :
    -logDeriv riemannZeta (1 - s) =
      logDeriv riemannZeta s - zetaArchimedeanLogDeriv s -
        zetaArchimedeanLogDeriv (1 - s) := by
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    norm_num at hpos
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    norm_num at hlt
  have hrefpos : 0 < (1 - s).re := by
    simpa using sub_pos.mpr hlt
  have href1 : 1 - s ≠ 1 := by
    intro h
    exact hs0 (sub_eq_self.mp h)
  have hleft := logDeriv_riemannZeta_eq_completed_add_archimedean
    hpos hs1 hzeta
  have hright := logDeriv_riemannZeta_eq_completed_add_archimedean
    hrefpos href1 hzeta_ref
  have hcompleted := logDeriv_completedRiemannZeta_one_sub hs0 hs1
  rw [hcompleted] at hright
  rw [hright, hleft]
  ring

/-- The functional-equation partner `1-rho`, distinct from conjugation. -/
noncomputable def functionalReflectTrueZero
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    {z : ℂ // IsNontrivialZetaZero z} :=
  ⟨1 - (rho : ℂ), isNontrivialZetaZero_one_sub rho.property⟩

@[simp] theorem functionalReflectTrueZero_coe
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    ((functionalReflectTrueZero rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ) =
      1 - (rho : ℂ) := rfl

/-- The affine involution maps the punctured neighborhood of `1-rho` to that of `rho`. -/
theorem tendsto_one_sub_punctured (rho : ℂ) :
    Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] (1 - rho)) (𝓝[≠] rho) := by
  rw [tendsto_nhdsWithin_iff]
  have ht : Tendsto (fun s : ℂ => 1 - s) (𝓝 (1 - rho)) (𝓝 rho) := by
    have ht0 : Tendsto (fun s : ℂ => (1 : ℂ) - s) (𝓝 (1 - rho))
        (𝓝 ((1 : ℂ) - (1 - rho))) :=
      (continuousAt_const.sub continuousAt_id).tendsto
    simpa only [sub_sub_cancel] using ht0
  refine ⟨ht.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_compl_iff, mem_singleton_iff] at hs ⊢
  intro h
  apply hs
  calc
    s = 1 - (1 - s) := by ring
    _ = 1 - rho := by rw [h]

/-- Zeta does not vanish on a sufficiently small punctured neighborhood of one of its zeros. -/
theorem eventually_riemannZeta_ne_zero_punctured {rho : ℂ}
    (hzero : riemannZeta rho = 0) :
    ∀ᶠ s in 𝓝[≠] rho, riemannZeta s ≠ 0 := by
  have hnotlocal : ¬(∀ᶠ s in 𝓝 rho, riemannZeta s = 0) := by
    intro h
    exact riemannZeta_analyticOrderAt_ne_top hzero (analyticOrderAt_eq_top.mpr h)
  rcases (analyticAt_riemannZeta_of_zero hzero).eventually_eq_zero_or_eventually_ne_zero with
    hlocal | hne
  · exact absurd hlocal hnotlocal
  · exact hne

/-- The archimedean logarithmic correction is analytic throughout the open right half-plane. -/
theorem analyticAt_zetaArchimedeanLogDeriv {s : ℂ} (hpos : 0 < s.re) :
    AnalyticAt ℂ zetaArchimedeanLogDeriv s := by
  have ha : AnalyticAt ℂ zetaArchimedeanInverse s := by
    exact Complex.differentiable_Gammaℝ_inv.analyticAt s
  have hne : zetaArchimedeanInverse s ≠ 0 := by
    exact inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hpos)
  exact ha.deriv.div ha hne

/-- Functional reflection of the canonical regular datum.  Zerohood is used to isolate the
punctured neighborhoods and to match multiplicities; the correction itself is the generic
functional-equation correction. -/
theorem zetaLogDerivRegularDatum_one_sub
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    zetaLogDerivRegularDatum (functionalReflectTrueZero rho) =
      -zetaLogDerivRegularDatum rho -
        zetaArchimedeanLogDeriv (rho : ℂ) -
        zetaArchimedeanLogDeriv (1 - (rho : ℂ)) := by
  let rho' := functionalReflectTrueZero rho
  have hstrip := isNontrivialZetaZero_re_mem_Ioo rho.property
  have hstrip' := isNontrivialZetaZero_re_mem_Ioo rho'.property
  have hreflect := tendsto_one_sub_punctured (rho : ℂ)
  have hbase := (zetaLogDerivRegularDatum_spec rho).comp hreflect
  have hne' := eventually_riemannZeta_ne_zero_punctured rho'.property.1
  have hne_ref : ∀ᶠ s in 𝓝[≠] (rho' : ℂ), riemannZeta (1 - s) ≠ 0 :=
    hreflect (eventually_riemannZeta_ne_zero_punctured rho.property.1)
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hdomain : ∀ᶠ s in 𝓝[≠] (rho' : ℂ), 0 < s.re ∧ s.re < 1 := by
    have hnhds : {s : ℂ | 0 < s.re ∧ s.re < 1} ∈ 𝓝 (rho' : ℂ) :=
      IsOpen.mem_nhds hopen
        (show (rho' : ℂ) ∈ {s : ℂ | 0 < s.re ∧ s.re < 1} from hstrip')
    have hdomain_nhds : ∀ᶠ s in 𝓝 (rho' : ℂ), 0 < s.re ∧ s.re < 1 := hnhds
    exact hdomain_nhds.filter_mono nhdsWithin_le_nhds
  have harch' :
      Tendsto zetaArchimedeanLogDeriv (𝓝[≠] (rho' : ℂ))
        (𝓝 (zetaArchimedeanLogDeriv (rho' : ℂ))) :=
    (analyticAt_zetaArchimedeanLogDeriv hstrip'.1).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hone : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] (rho' : ℂ)) (𝓝 (rho : ℂ)) := by
    have ht : Tendsto (fun s : ℂ => 1 - s) (𝓝 (rho' : ℂ)) (𝓝 (rho : ℂ)) := by
      have ht0 : Tendsto (fun s : ℂ => (1 : ℂ) - s) (𝓝 (rho' : ℂ))
          (𝓝 ((1 : ℂ) - (rho' : ℂ))) :=
        (continuousAt_const.sub continuousAt_id).tendsto
      simpa [rho', functionalReflectTrueZero] using ht0
    exact ht.mono_left nhdsWithin_le_nhds
  have harch_ref :
      Tendsto (fun s : ℂ => zetaArchimedeanLogDeriv (1 - s))
        (𝓝[≠] (rho' : ℂ)) (𝓝 (zetaArchimedeanLogDeriv (rho : ℂ))) :=
    (analyticAt_zetaArchimedeanLogDeriv hstrip.1).continuousAt.tendsto.comp hone
  have hbase' :
      Tendsto
        (fun s : ℂ => -logDeriv riemannZeta (1 - s) +
          (zetaZeroMultiplicity (rho : ℂ) : ℂ) / ((1 - s) - (rho : ℂ)))
        (𝓝[≠] (rho' : ℂ)) (𝓝 (zetaLogDerivRegularDatum rho)) := by
    have hrho' : (rho' : ℂ) = 1 - (rho : ℂ) := rfl
    change Tendsto
      (fun s : ℂ => -logDeriv riemannZeta (1 - s) +
        (zetaZeroMultiplicity (rho : ℂ) : ℂ) / ((1 - s) - (rho : ℂ)))
      (𝓝[≠] (1 - (rho : ℂ))) (𝓝 (zetaLogDerivRegularDatum rho)) at hbase
    rw [hrho']
    exact hbase
  have hlim := (hbase'.neg.sub harch').sub harch_ref
  have hmult : zetaZeroMultiplicity (rho' : ℂ) =
      zetaZeroMultiplicity (rho : ℂ) := by
    simpa [rho', functionalReflectTrueZero, zetaReflect] using
      zetaZeroMultiplicity_zetaReflect rho.property.1 hstrip.1 hstrip.2
  have heq :
      (fun s : ℂ =>
        -(-logDeriv riemannZeta (1 - s) +
            (zetaZeroMultiplicity (rho : ℂ) : ℂ) / ((1 - s) - (rho : ℂ))) -
          zetaArchimedeanLogDeriv s - zetaArchimedeanLogDeriv (1 - s))
        =ᶠ[𝓝[≠] (rho' : ℂ)]
      (fun s : ℂ => -logDeriv riemannZeta s +
        (zetaZeroMultiplicity (rho' : ℂ) : ℂ) / (s - (rho' : ℂ))) := by
    filter_upwards [hne', hne_ref, hdomain, self_mem_nhdsWithin] with s hs hsref hdom hsne
    rw [negLogDeriv_riemannZeta_one_sub hdom.1 hdom.2 hs hsref, hmult]
    have hrho' : (rho' : ℂ) = 1 - (rho : ℂ) := rfl
    rw [hrho']
    have hright : s - (1 - (rho : ℂ)) ≠ 0 := by
      rw [← hrho']
      exact sub_ne_zero.mpr hsne
    have hleft : 1 - s - (rho : ℂ) ≠ 0 := by
      intro h
      apply hright
      apply sub_eq_zero.mpr
      apply eq_of_sub_eq_zero
      linear_combination -h
    field_simp [hleft, hright]
    ring
  have hlim' :
      Tendsto
        (fun s : ℂ =>
          -(-logDeriv riemannZeta (1 - s) +
              (zetaZeroMultiplicity (rho : ℂ) : ℂ) / ((1 - s) - (rho : ℂ))) -
            zetaArchimedeanLogDeriv s - zetaArchimedeanLogDeriv (1 - s))
        (𝓝[≠] (rho' : ℂ))
        (𝓝 (-zetaLogDerivRegularDatum rho - zetaArchimedeanLogDeriv (rho : ℂ) -
          zetaArchimedeanLogDeriv (rho' : ℂ))) := by
    simpa only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hlim
  have hcand : IsZetaLogDerivRegularDatum (rho' : ℂ)
      (-zetaLogDerivRegularDatum rho - zetaArchimedeanLogDeriv (rho : ℂ) -
        zetaArchimedeanLogDeriv (rho' : ℂ)) := by
    exact hlim'.congr' heq
  exact tendsto_nhds_unique (zetaLogDerivRegularDatum_spec rho') hcand

/-- Final carrier-partner law: conjugation followed by the functional equation gives
`rho -> conj rho -> 1-conj rho` explicitly. -/
theorem zetaLogDerivRegularDatum_reflectConj
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    zetaLogDerivRegularDatum (reflectConjZero rho) =
      -conj (zetaLogDerivRegularDatum rho) -
        zetaArchimedeanLogDeriv (conj (rho : ℂ)) -
        zetaArchimedeanLogDeriv (reflectConjZero rho : ℂ) := by
  have hpartner : functionalReflectTrueZero (conjugateTrueZero rho) =
      reflectConjZero rho := by
    apply Subtype.ext
    rfl
  have h := zetaLogDerivRegularDatum_one_sub (conjugateTrueZero rho)
  rw [hpartner, zetaLogDerivRegularDatum_conj] at h
  simpa using h

#check RhGap.conjugateTrueZero
#check RhGap.logDeriv_riemannZeta_conj
#check RhGap.tendsto_conj_punctured
#check RhGap.zetaLogDerivRegularDatum_conj
#check RhGap.logDeriv_completedRiemannZeta_one_sub
#check RhGap.logDeriv_riemannZeta_eq_completed_add_archimedean
#check RhGap.negLogDeriv_riemannZeta_one_sub
#check RhGap.zetaLogDerivRegularDatum_one_sub
#check RhGap.zetaLogDerivRegularDatum_reflectConj

#print axioms RhGap.logDeriv_riemannZeta_conj
#print axioms RhGap.tendsto_conj_punctured
#print axioms RhGap.zetaLogDerivRegularDatum_conj
#print axioms RhGap.logDeriv_completedRiemannZeta_one_sub
#print axioms RhGap.logDeriv_riemannZeta_eq_completed_add_archimedean
#print axioms RhGap.negLogDeriv_riemannZeta_one_sub
#print axioms RhGap.zetaLogDerivRegularDatum_one_sub
#print axioms RhGap.zetaLogDerivRegularDatum_reflectConj

end RhGap
