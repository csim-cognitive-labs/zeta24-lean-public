/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FORegularPartReflection

/-!
# Tour 10EK / Round 26-FP — canonical first regular jet

The punctured regularization is filled at the zero with its unique regular datum.  Local
factorization proves that this explicit extension is analytic, so its derivative is a canonical
first jet.  The functional equation then transports that jet with the derivative of the
archimedean correction.
-/

open Complex Filter
open scoped Topology

noncomputable section

namespace RhGap

/-- The explicit removable extension of the regularized logarithmic derivative. -/
noncomputable def zetaLogDerivRegularized
    (rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ → ℂ :=
  Function.update
    (fun s : ℂ => -logDeriv riemannZeta s +
      (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (rho : ℂ)))
    (rho : ℂ) (zetaLogDerivRegularDatum rho)

@[simp] theorem zetaLogDerivRegularized_apply_zero
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    zetaLogDerivRegularized rho (rho : ℂ) = zetaLogDerivRegularDatum rho := by
  simp [zetaLogDerivRegularized]

/-- The explicit removable extension is analytic at its filled point. -/
theorem analyticAt_zetaLogDerivRegularized
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    AnalyticAt ℂ (zetaLogDerivRegularized rho) (rho : ℂ) := by
  obtain ⟨g, hg, hg_ne, heq⟩ :=
    exists_logDeriv_eventuallyEq_principal_add
      (analyticAt_riemannZeta_of_zero rho.property.1)
      (riemannZeta_analyticOrderAt_ne_top rho.property.1)
  have hlog : AnalyticAt ℂ (fun s : ℂ => -logDeriv g s) (rho : ℂ) :=
    (hg.deriv.div hg hg_ne).neg
  have heq_regular :
      (fun s : ℂ => -logDeriv riemannZeta s +
        (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (rho : ℂ)))
        =ᶠ[𝓝[≠] (rho : ℂ)] fun s : ℂ => -logDeriv g s := by
    filter_upwards [heq] with s hs
    change -logDeriv riemannZeta s +
        (analyticOrderNatAt riemannZeta (rho : ℂ) : ℂ) / (s - (rho : ℂ)) =
      -logDeriv g s
    rw [hs]
    ring
  have hvalue : zetaLogDerivRegularDatum rho = -logDeriv g (rho : ℂ) := by
    have hlim : Tendsto (fun s : ℂ => -logDeriv g s) (𝓝[≠] (rho : ℂ))
        (𝓝 (-logDeriv g (rho : ℂ))) :=
      hlog.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (zetaLogDerivRegularDatum_spec rho)
      (hlim.congr' heq_regular.symm)
  have hupdate : zetaLogDerivRegularized rho =ᶠ[𝓝[≠] (rho : ℂ)]
      (fun s : ℂ => -logDeriv riemannZeta s +
        (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (rho : ℂ))) := by
    exact Function.update_eventuallyEq_nhdsNE _ _ _ _
  have hpunctured : zetaLogDerivRegularized rho =ᶠ[𝓝[≠] (rho : ℂ)]
      (fun s : ℂ => -logDeriv g s) := hupdate.trans heq_regular
  have hat : zetaLogDerivRegularized rho (rho : ℂ) = -logDeriv g (rho : ℂ) := by
    simpa using hvalue
  exact (analyticAt_congr (eventuallyEq_nhds_of_eventuallyEq_nhdsNE hpunctured hat)).mpr hlog

/-- The first derivative of the canonical removable extension. -/
noncomputable def zetaLogDerivFirstRegularJet
    (rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ :=
  deriv (zetaLogDerivRegularized rho) (rho : ℂ)

/-- The first regular jet is represented by an actual complex derivative. -/
theorem hasDerivAt_zetaLogDerivRegularized
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    HasDerivAt (zetaLogDerivRegularized rho)
      (zetaLogDerivFirstRegularJet rho) (rho : ℂ) :=
  (analyticAt_zetaLogDerivRegularized rho).differentiableAt.hasDerivAt

/-- The derivative of the explicit archimedean correction. -/
noncomputable def zetaArchimedeanFirstJet (s : ℂ) : ℂ :=
  deriv zetaArchimedeanLogDeriv s

/-- Functional reflection holds as an equality of the filled analytic germs. -/
theorem zetaLogDerivRegularized_one_sub_eventuallyEq
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    zetaLogDerivRegularized (functionalReflectTrueZero rho) =ᶠ[
        𝓝 (functionalReflectTrueZero rho : ℂ)]
      (fun s : ℂ => -zetaLogDerivRegularized rho (1 - s) -
        zetaArchimedeanLogDeriv s - zetaArchimedeanLogDeriv (1 - s)) := by
  let rho' := functionalReflectTrueZero rho
  have hreflect := tendsto_one_sub_punctured (rho : ℂ)
  have hup' : zetaLogDerivRegularized rho' =ᶠ[𝓝[≠] (rho' : ℂ)]
      (fun s : ℂ => -logDeriv riemannZeta s +
        (zetaZeroMultiplicity (rho' : ℂ) : ℂ) / (s - (rho' : ℂ))) :=
    Function.update_eventuallyEq_nhdsNE _ _ _ _
  have hup_ref : (fun s : ℂ => zetaLogDerivRegularized rho (1 - s))
      =ᶠ[𝓝[≠] (rho' : ℂ)]
      (fun s : ℂ => -logDeriv riemannZeta (1 - s) +
        (zetaZeroMultiplicity (rho : ℂ) : ℂ) / ((1 - s) - (rho : ℂ))) := by
    have h0 := Function.update_eventuallyEq_nhdsNE
      (fun s : ℂ => -logDeriv riemannZeta s +
        (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (rho : ℂ)))
      (rho : ℂ) (rho : ℂ) (zetaLogDerivRegularDatum rho)
    have h := h0.comp_tendsto hreflect
    have hrho' : (rho' : ℂ) = 1 - (rho : ℂ) := rfl
    rw [hrho']
    change (fun s : ℂ => zetaLogDerivRegularized rho (1 - s))
      =ᶠ[𝓝[≠] (1 - (rho : ℂ))]
      (fun s : ℂ => -logDeriv riemannZeta (1 - s) +
        (zetaZeroMultiplicity (rho : ℂ) : ℂ) / ((1 - s) - (rho : ℂ)))
    change (zetaLogDerivRegularized rho ∘ fun s : ℂ => 1 - s)
      =ᶠ[𝓝[≠] (1 - (rho : ℂ))]
      ((fun s : ℂ => -logDeriv riemannZeta s +
        (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (rho : ℂ))) ∘
          fun s : ℂ => 1 - s)
    exact h
  have hstrip' := isNontrivialZetaZero_re_mem_Ioo rho'.property
  have hne' := eventually_riemannZeta_ne_zero_punctured rho'.property.1
  have hne_ref : ∀ᶠ s in 𝓝[≠] (rho' : ℂ), riemannZeta (1 - s) ≠ 0 :=
    hreflect (eventually_riemannZeta_ne_zero_punctured rho.property.1)
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hdomain : ∀ᶠ s in 𝓝[≠] (rho' : ℂ), 0 < s.re ∧ s.re < 1 := by
    have hn : ∀ᶠ s in 𝓝 (rho' : ℂ), 0 < s.re ∧ s.re < 1 :=
      IsOpen.mem_nhds hopen hstrip'
    exact hn.filter_mono nhdsWithin_le_nhds
  have hmult : zetaZeroMultiplicity (rho' : ℂ) =
      zetaZeroMultiplicity (rho : ℂ) := by
    have hstrip := isNontrivialZetaZero_re_mem_Ioo rho.property
    simpa [rho', functionalReflectTrueZero, zetaReflect] using
      zetaZeroMultiplicity_zetaReflect rho.property.1 hstrip.1 hstrip.2
  have hpunctured : zetaLogDerivRegularized rho' =ᶠ[𝓝[≠] (rho' : ℂ)]
      (fun s : ℂ => -zetaLogDerivRegularized rho (1 - s) -
        zetaArchimedeanLogDeriv s - zetaArchimedeanLogDeriv (1 - s)) := by
    filter_upwards [hup', hup_ref, hne', hne_ref, hdomain, self_mem_nhdsWithin]
      with s hus huref hs hsref hdom hsne
    rw [hus, huref, negLogDeriv_riemannZeta_one_sub hdom.1 hdom.2 hs hsref, hmult]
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
  have hat : zetaLogDerivRegularized rho' (rho' : ℂ) =
      -zetaLogDerivRegularized rho (1 - (rho' : ℂ)) -
        zetaArchimedeanLogDeriv (rho' : ℂ) -
        zetaArchimedeanLogDeriv (1 - (rho' : ℂ)) := by
    rw [zetaLogDerivRegularized_apply_zero]
    have hrefvalue := zetaLogDerivRegularDatum_one_sub rho
    change zetaLogDerivRegularDatum rho' = _ at hrefvalue
    convert hrefvalue using 1 <;> simp [rho', functionalReflectTrueZero] <;> ring
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE hpunctured hat

/-- The first regular jet obeys the differentiated functional equation. -/
theorem zetaLogDerivFirstRegularJet_one_sub
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    zetaLogDerivFirstRegularJet (functionalReflectTrueZero rho) =
      zetaLogDerivFirstRegularJet rho + zetaArchimedeanFirstJet (rho : ℂ) -
        zetaArchimedeanFirstJet (functionalReflectTrueZero rho : ℂ) := by
  let rho' := functionalReflectTrueZero rho
  have hstrip := isNontrivialZetaZero_re_mem_Ioo rho.property
  have hstrip' := isNontrivialZetaZero_re_mem_Ioo rho'.property
  have hone : HasDerivAt (fun s : ℂ => 1 - s) (-1) (rho' : ℂ) := by
    have h := (hasDerivAt_const (rho' : ℂ) (1 : ℂ)).sub (hasDerivAt_id (rho' : ℂ))
    change HasDerivAt (fun s : ℂ => 1 - s) (0 - 1) (rho' : ℂ) at h
    simpa only [zero_sub] using h
  have hreg_at : HasDerivAt (zetaLogDerivRegularized rho)
      (zetaLogDerivFirstRegularJet rho) (1 - (rho' : ℂ)) := by
    simpa [rho', functionalReflectTrueZero] using hasDerivAt_zetaLogDerivRegularized rho
  have hreg := hreg_at.comp (rho' : ℂ) hone
  have ha' : HasDerivAt zetaArchimedeanLogDeriv
      (zetaArchimedeanFirstJet (rho' : ℂ)) (rho' : ℂ) := by
    exact (analyticAt_zetaArchimedeanLogDeriv hstrip'.1).differentiableAt.hasDerivAt
  have haref : HasDerivAt (fun s : ℂ => zetaArchimedeanLogDeriv (1 - s))
      (-zetaArchimedeanFirstJet (rho : ℂ)) (rho' : ℂ) := by
    have ha_at : HasDerivAt zetaArchimedeanLogDeriv
        (zetaArchimedeanFirstJet (rho : ℂ)) (1 - (rho' : ℂ)) := by
      simpa [rho', functionalReflectTrueZero, zetaArchimedeanFirstJet] using
        (analyticAt_zetaArchimedeanLogDeriv hstrip.1).differentiableAt.hasDerivAt
    have h := ha_at.comp (rho' : ℂ) hone
    change HasDerivAt (fun s : ℂ => zetaArchimedeanLogDeriv (1 - s))
      (zetaArchimedeanFirstJet (rho : ℂ) * -1) (rho' : ℂ) at h
    convert h using 1 <;> ring
  have hrhs := (hreg.neg.sub ha').sub haref
  change HasDerivAt
    (fun s : ℂ => -zetaLogDerivRegularized rho (1 - s) -
      zetaArchimedeanLogDeriv s - zetaArchimedeanLogDeriv (1 - s))
    _ (rho' : ℂ) at hrhs
  have hgerm := zetaLogDerivRegularized_one_sub_eventuallyEq rho
  change zetaLogDerivRegularized rho' =ᶠ[𝓝 (rho' : ℂ)]
    (fun s : ℂ => -zetaLogDerivRegularized rho (1 - s) -
      zetaArchimedeanLogDeriv s - zetaArchimedeanLogDeriv (1 - s)) at hgerm
  have htransport := hrhs.congr_of_eventuallyEq hgerm
  have hcanonical := hasDerivAt_zetaLogDerivRegularized rho'
  have heq := hcanonical.unique htransport
  change zetaLogDerivFirstRegularJet rho' = _ at heq
  convert heq using 1 <;> simp [rho', functionalReflectTrueZero, zetaArchimedeanFirstJet] <;>
    ring

#check RhGap.zetaLogDerivRegularized
#check RhGap.analyticAt_zetaLogDerivRegularized
#check RhGap.zetaLogDerivFirstRegularJet
#check RhGap.hasDerivAt_zetaLogDerivRegularized
#check RhGap.zetaLogDerivRegularized_one_sub_eventuallyEq
#check RhGap.zetaLogDerivFirstRegularJet_one_sub

#print axioms RhGap.analyticAt_zetaLogDerivRegularized
#print axioms RhGap.hasDerivAt_zetaLogDerivRegularized
#print axioms RhGap.zetaLogDerivFirstRegularJet_one_sub

end RhGap
