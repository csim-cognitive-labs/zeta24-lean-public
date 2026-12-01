/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26FMXiLocalReflectionAudit
import RhGapCriterion.Round26FCGlobalLaurentProvenance

/-!
# Tour 10EK / Round 26-FN — canonical regular part of the real prime channel

The local analytic factorization of zeta determines a unique finite limit after the exact
principal part is removed.  The canonical datum below is introduced only after proving this
`ExistsUnique` statement.  The same limit is then transported to the genuine prime-channel
continuation on the right half-plane; no correlation continuation, normalization, or weld
factor is chosen.
-/

open Complex Filter
open scoped Topology

noncomputable section

namespace RhGap

/-- The punctured-neighborhood characterization of the regular datum of `-ζ'/ζ` at a zero. -/
def IsZetaLogDerivRegularDatum (rho c : ℂ) : Prop :=
  Tendsto
    (fun s : ℂ =>
      -logDeriv riemannZeta s + (zetaZeroMultiplicity rho : ℂ) / (s - rho))
    (𝓝[≠] rho) (𝓝 c)

/-- Removing the exact principal part of `-ζ'/ζ` at any zeta zero has a unique limit. -/
theorem existsUnique_zetaLogDerivRegularDatum {rho : ℂ}
    (hzero : riemannZeta rho = 0) :
    ∃! c : ℂ, IsZetaLogDerivRegularDatum rho c := by
  obtain ⟨g, hg, hg_ne, heq⟩ :=
    exists_logDeriv_eventuallyEq_principal_add
      (analyticAt_riemannZeta_of_zero hzero)
      (riemannZeta_analyticOrderAt_ne_top hzero)
  have hlog : AnalyticAt ℂ (logDeriv g) rho := hg.deriv.div hg hg_ne
  have hlim :
      Tendsto (fun s : ℂ => -logDeriv g s) (𝓝[≠] rho)
        (𝓝 (-logDeriv g rho)) :=
    hlog.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heq_regular :
      (fun s : ℂ =>
        -logDeriv riemannZeta s + (zetaZeroMultiplicity rho : ℂ) / (s - rho))
        =ᶠ[𝓝[≠] rho] fun s : ℂ => -logDeriv g s := by
    filter_upwards [heq] with s hs
    change -logDeriv riemannZeta s +
        (analyticOrderNatAt riemannZeta rho : ℂ) / (s - rho) = -logDeriv g s
    rw [hs]
    ring
  refine ⟨-logDeriv g rho, ?_, ?_⟩
  · exact hlim.congr' heq_regular.symm
  · intro c hc
    exact tendsto_nhds_unique hc (hlim.congr' heq_regular.symm)

/-- The canonical regular datum, chosen only from the preceding uniqueness theorem. -/
noncomputable def zetaLogDerivRegularDatum
    (rho : {z : ℂ // IsNontrivialZetaZero z}) : ℂ :=
  Classical.choose (existsUnique_zetaLogDerivRegularDatum rho.property.1)

/-- Characterizing limit of the canonical regular datum. -/
theorem zetaLogDerivRegularDatum_spec
    (rho : {z : ℂ // IsNontrivialZetaZero z}) :
    IsZetaLogDerivRegularDatum (rho : ℂ) (zetaLogDerivRegularDatum rho) :=
  (Classical.choose_spec
    (existsUnique_zetaLogDerivRegularDatum rho.property.1)).1

/-- The genuine prime channel has the canonical finite part obtained by subtracting the
analytic prime-power correction from the zeta regular datum. -/
theorem tendsto_primeGrammarChannel_regularized
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hre : (1 : ℝ) / 2 < ((rho : ℂ)).re) :
    Tendsto
      (fun s : ℂ => primeGrammarChannelContinuation s +
        (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (rho : ℂ)))
      (𝓝[≠] (rho : ℂ))
      (𝓝 (zetaLogDerivRegularDatum rho -
        (rho : ℂ) * primePowerCorrectionMellin (rho : ℂ))) := by
  have hmain := zetaLogDerivRegularDatum_spec rho
  have hcorr :
      Tendsto (fun s : ℂ => s * primePowerCorrectionMellin s)
        (𝓝[≠] (rho : ℂ))
        (𝓝 ((rho : ℂ) * primePowerCorrectionMellin (rho : ℂ))) :=
    (analyticAt_primePowerCorrectionTerm (s := (rho : ℂ)) hre).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hsub := hmain.sub hcorr
  apply hsub.congr'
  apply Filter.Eventually.of_forall
  intro s
  change
    -logDeriv riemannZeta s +
          (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (rho : ℂ)) -
        s * primePowerCorrectionMellin s =
      primeGrammarChannelContinuation s +
        (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (rho : ℂ))
  rw [primeGrammarChannelContinuation_eq]
  ring

/-- The regular limit of the genuine prime channel is unique. -/
theorem existsUnique_primeGrammarChannelRegularDatum
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hre : (1 : ℝ) / 2 < ((rho : ℂ)).re) :
    ∃! c : ℂ,
      Tendsto
        (fun s : ℂ => primeGrammarChannelContinuation s +
          (zetaZeroMultiplicity (rho : ℂ) : ℂ) / (s - (rho : ℂ)))
        (𝓝[≠] (rho : ℂ)) (𝓝 c) := by
  refine ⟨zetaLogDerivRegularDatum rho -
      (rho : ℂ) * primePowerCorrectionMellin (rho : ℂ),
    tendsto_primeGrammarChannel_regularized rho hre, ?_⟩
  intro c hc
  exact tendsto_nhds_unique hc (tendsto_primeGrammarChannel_regularized rho hre)

#check @RhGap.existsUnique_zetaLogDerivRegularDatum
#check RhGap.zetaLogDerivRegularDatum
#check RhGap.zetaLogDerivRegularDatum_spec
#check RhGap.tendsto_primeGrammarChannel_regularized
#check RhGap.existsUnique_primeGrammarChannelRegularDatum

#print axioms RhGap.existsUnique_zetaLogDerivRegularDatum
#print axioms RhGap.zetaLogDerivRegularDatum_spec
#print axioms RhGap.tendsto_primeGrammarChannel_regularized
#print axioms RhGap.existsUnique_primeGrammarChannelRegularDatum

end RhGap
