/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroPrimeReconstruction
import RhGapCriterion.ZetaZeroMultiplicity

/-!
# Round 23 terminal reconstruction: primes determine ζ and its zero multiset
-/

open Set Filter
open scoped Topology

noncomputable section

namespace RhGap

noncomputable def primeEulerProduct (s : ℂ) : ℂ :=
  ∏' q : Nat.Primes,
    (1 - (q : ℂ) ^ (-s))⁻¹

def IsPrimeDeterminedZetaContinuation
    (F : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ F (({1} : Set ℂ)ᶜ) ∧
  ∀ s : ℂ, 1 < s.re →
    F s = primeEulerProduct s

theorem primes_determine_zeta_meromorphic_continuation
    (F : ℂ → ℂ)
    (hF : IsPrimeDeterminedZetaContinuation F) :
    Set.EqOn F riemannZeta (({1} : Set ℂ)ᶜ) := by
  have hhalf : ∀ s : ℂ, 1 < s.re → F s = riemannZeta s := by
    intro s hs
    rw [hF.2 s hs, primeEulerProduct]
    exact primes_determine_zeta_in_halfplane hs
  have hevent : F =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
    exact hhalf s hs
  have htwo : (2 : ℂ) ∈ (({1} : Set ℂ)ᶜ) := by norm_num
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    hF.1 analyticOn_riemannZeta
    isPreconnected_compl_one_complex htwo hevent

def IsNontrivialZeroOf
    (F : ℂ → ℂ)
    (ρ : ℂ) : Prop :=
  F ρ = 0 ∧
  ¬ IsTrivialZetaZero ρ ∧
  ρ ≠ 1

def SameNontrivialZeroMultiset
    (F : ℂ → ℂ) : Prop :=
  (∀ ρ : ℂ,
    IsNontrivialZeroOf F ρ ↔
      IsNontrivialZetaZero ρ)
  ∧
  (∀ ρ : ℂ,
    IsNontrivialZetaZero ρ →
      analyticOrderNatAt F ρ =
        zetaZeroMultiplicity ρ)

theorem primes_determine_nontrivial_zero_multiset
    (F : ℂ → ℂ)
    (hF : IsPrimeDeterminedZetaContinuation F) :
    SameNontrivialZeroMultiset F := by
  constructor
  · intro ρ
    constructor
    · intro hρ
      have hmem : ρ ∈ (({1} : Set ℂ)ᶜ) := by simpa using hρ.2.2
      have heq := primes_determine_zeta_meromorphic_continuation F hF hmem
      exact ⟨by simpa [heq.symm] using hρ.1, hρ.2.1, hρ.2.2⟩
    · intro hρ
      have hmem : ρ ∈ (({1} : Set ℂ)ᶜ) := by simpa using hρ.2.2
      have heq := primes_determine_zeta_meromorphic_continuation F hF hmem
      exact ⟨by simpa [heq] using hρ.1, hρ.2.1, hρ.2.2⟩
  · intro ρ hρ
    have hevent : F =ᶠ[𝓝 ρ] riemannZeta := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hρ.2.2] with z hz
      exact primes_determine_zeta_meromorphic_continuation F hF (by simpa using hz)
    unfold zetaZeroMultiplicity analyticOrderNatAt
    rw [analyticOrderAt_congr hevent]

end RhGap
