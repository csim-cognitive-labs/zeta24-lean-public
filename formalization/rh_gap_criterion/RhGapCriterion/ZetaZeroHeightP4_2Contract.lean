/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaZeroHeightPerronBridge

/-!
# P4.2 contract consumers

This file consumes the public P4.2 surface without adding stronger hypotheses.
-/

open Set BigOperators Complex
open scoped ComplexConjugate

namespace RhGap

example {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ρ.re ∈ Set.Ioo (0 : ℝ) 1 :=
  isNontrivialZetaZero_re_mem_Ioo hρ

example :
    {ρ : ℂ // IsNontrivialZetaZero ρ} ≃ Kadiri.NontrivialZeros :=
  canonicalNontrivialZeroEquivKadiri

example (T : ℝ) :
    (nontrivialZetaZerosByHeight T).Finite :=
  nontrivialZetaZerosByHeight_finite T

example {T : ℝ} {ρ : ℂ} :
    ρ ∈ nontrivialZetaZerosByHeightFinset T ↔
      IsNontrivialZetaZero ρ ∧ |ρ.im| < T :=
  mem_nontrivialZetaZerosByHeightFinset

example {T U : ℝ} (hTU : T ≤ U) :
    nontrivialZetaZerosByHeightFinset T ⊆
      nontrivialZetaZerosByHeightFinset U :=
  nontrivialZetaZerosByHeightFinset_mono hTU

example {T : ℝ} {ρ : ℂ} :
    ρ ∈ nontrivialZetaZerosByHeightFinset T ↔
      starRingEnd ℂ ρ ∈ nontrivialZetaZerosByHeightFinset T :=
  nontrivialZetaZerosByHeightFinset_conj

example {x σR T : ℝ} {N : ℕ}
    (h : PerronRectangleAdmissible x σR N T) :
    zetaPerronNontrivialZeroSet σR N T =
      nontrivialZetaZerosByHeight T :=
  zetaPerronNontrivialZeroSet_eq_byHeight h

example {x σR T : ℝ} {N : ℕ}
    (h : PerronRectangleAdmissible x σR N T) :
    zetaPerronNontrivialZeroFinset σR N T =
      nontrivialZetaZerosByHeightFinset T :=
  zetaPerronNontrivialZeroFinset_eq_byHeight h

example {x σR T : ℝ} {N : ℕ}
    (h : PerronRectangleAdmissible x σR N T) :
    sumResiduesIn (zetaPerronIntegrand x)
        (zetaPerronNontrivialZeroSet σR N T) =
      ∑ ρ ∈ nontrivialZetaZerosByHeightFinset T,
        -(zetaZeroMultiplicity ρ : ℂ) * Perron.f x ρ :=
  zetaPerron_nontrivial_zero_residue_sum_eq_byHeight h

example :
    Kadiri.zeroImagSquareTailSummable :=
  Kadiri.zeroImagSquareTailSummable_of_crude_majorant

example (s : ℂ) :
    Summable (fun ρ : Kadiri.NontrivialZeros => |(s - (ρ : ℂ)).im|⁻¹ ^ (2 : ℕ)) :=
  Kadiri.summable_zeroImagSquareTail_shifted_unconditional s

example :
    Summable
      (fun ρ : Kadiri.NontrivialZeros =>
        ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) * Kadiri.zeroImagSquareTail ρ) :=
  Kadiri.weighted_zeroImagSquareTail_summable

example (s : ℂ) :
    Summable
      (fun ρ : Kadiri.NontrivialZeros =>
        ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) * |(s - (ρ : ℂ)).im|⁻¹ ^ (2 : ℕ)) :=
  Kadiri.weighted_zeroImagSquareTail_shifted_summable s

example {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    riemannZeta.order ρ = (zetaZeroMultiplicity ρ : ℤ) :=
  riemannZeta_order_eq_zetaZeroMultiplicity hρ

example :
    Summable
      (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} =>
        (zetaZeroMultiplicity (ρ : ℂ) : ℝ) *
          |(ρ : ℂ).im|⁻¹ ^ (2 : ℕ)) :=
  weighted_zetaZeroMultiplicity_imagSquare_summable

example (s : ℂ) :
    Summable
      (fun ρ : {ρ : ℂ // IsNontrivialZetaZero ρ} =>
        (zetaZeroMultiplicity (ρ : ℂ) : ℝ) *
          |(s - (ρ : ℂ)).im|⁻¹ ^ (2 : ℕ)) :=
  weighted_zetaZeroMultiplicity_shiftedImagSquare_summable s

end RhGap
