/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.Round26B4GrammarSpectralClosure
import RhGapCriterion.Round25M50TerminalMellinEnergy
import RhGapCriterion.Round25G2CVTkernelGramRepresentation

/-!
# Round 26-B4 forward recurrence attempt (exploration scratch, unreviewed)

Scratch file for a single directed attempt: normalize
`scale_four_canonical_grammar_pair_cross_eq_delta4_state` to the critical-line-normalized
coordinate `criticalDelta4U`, shift it by one scale (`U ↦ U + log 4`), subtract before taking
absolute values, and see how far the forward recurrence

```text
criticalScaleStateQ (U + log 4) ≤ criticalScaleStateQ U + F U
```

can be pushed using only already-compiled identities. This file is exploratory and NOT part
of the reviewed/normative chain; it is not imported by any other module.
-/

noncomputable section

open Finset Real

namespace RhGap

/-! ## 1. The compiled cross identity collapses to a clean product form -/

/-- `scale_four_canonical_grammar_pair_cross_eq_delta4_state` is exactly
`(D x - boundary) * (D (x/4) - boundaryPrevious)` where `D = delta4FullATCumulative`. This is
a pure algebraic repackaging (`(a+b)^2 - a^2 - b^2 = 2ab`, halved), stated once here so the
rest of the file works with the product form directly. -/
theorem scale_four_canonical_grammar_pair_cross_eq_product_form
    (x : ℝ) (hx0 : 0 ≤ x) :
    ∃ boundary boundaryPrevious : ℝ,
      |boundary| ≤ 1 ∧ |boundaryPrevious| ≤ 1 ∧
      (∑ κ : Transform6 × Transform6,
          ∑ mn ∈
            ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x) ×ˢ
              (Finset.range (Nat.floor (x / 4) + 1)).filter
                (scaleBlockIndex (x / 4))).filter
                (fun mn => canonicalGrammarPairClass mn = κ),
            innovationJ mn.1 * innovationJ mn.2)
        =
        (delta4FullATCumulative x - boundary)
          * (delta4FullATCumulative (x / 4) - boundaryPrevious) := by
  obtain ⟨boundary, boundaryPrevious, hb, hbp, heq⟩ :=
    scale_four_canonical_grammar_pair_cross_eq_delta4_state x hx0
  refine ⟨boundary, boundaryPrevious, hb, hbp, ?_⟩
  rw [heq]
  ring

/-! ## 2. Normalization to `criticalDelta4U` coordinates at `x = exp U` -/

/-- `delta4FullATCumulative (exp U) = exp (U/2) * criticalDelta4U U`, the exact unfolding
inverse to the definition of `criticalDelta4U`. -/
theorem delta4FullATCumulative_exp_eq_critical (U : ℝ) :
    delta4FullATCumulative (Real.exp U)
      = Real.exp (U / 2) * criticalDelta4U U := by
  unfold criticalDelta4U
  rw [← mul_assoc, ← Real.exp_add, show U/2 + -U/2 = (0:ℝ) by ring, Real.exp_zero, one_mul]

/-- Same unfolding one scale down: `delta4FullATCumulative (exp U / 4)
= exp ((U - log 4)/2) * criticalDelta4U (U - log 4)`, using `exp U / 4 = exp (U - log 4)`. -/
theorem delta4FullATCumulative_exp_div_four_eq_critical (U : ℝ) :
    delta4FullATCumulative (Real.exp U / 4)
      = Real.exp ((U - Real.log 4) / 2) * criticalDelta4U (U - Real.log 4) := by
  have hx : Real.exp U / 4 = Real.exp (U - Real.log 4) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 4)]
  rw [hx, delta4FullATCumulative_exp_eq_critical]

/-- **Normalized cross identity at scale `U`.** The grammar pair-class cross sum, rescaled by
`exp (-U)`, equals `(1/2) * criticalDelta4U U * criticalDelta4U (U - log 4)` up to two
`exp (-U/2)`-sized boundary correction terms and one `exp (-U)`-sized product-of-boundaries
term. This is the exact normalization the mission requested: every `exp` factor is tracked,
none guessed. -/
theorem normalized_delta4_cross_eq_critical_cross
    (U : ℝ) (hU0 : 0 ≤ Real.exp U) :
    ∃ boundary boundaryPrevious : ℝ,
      |boundary| ≤ 1 ∧ |boundaryPrevious| ≤ 1 ∧
      Real.exp (-U) *
        (∑ κ : Transform6 × Transform6,
            ∑ mn ∈
              ((Finset.range (Nat.floor (Real.exp U) + 1)).filter
                  (scaleBlockIndex (Real.exp U)) ×ˢ
                (Finset.range (Nat.floor (Real.exp U / 4) + 1)).filter
                  (scaleBlockIndex (Real.exp U / 4))).filter
                  (fun mn => canonicalGrammarPairClass mn = κ),
              innovationJ mn.1 * innovationJ mn.2)
        =
        (1 / 2) * criticalDelta4U U * criticalDelta4U (U - Real.log 4)
          - boundaryPrevious * Real.exp (-U / 2) * criticalDelta4U U
          - (1 / 2) * boundary * Real.exp (-U / 2) * criticalDelta4U (U - Real.log 4)
          + boundary * boundaryPrevious * Real.exp (-U) := by
  obtain ⟨boundary, boundaryPrevious, hb, hbp, heq⟩ :=
    scale_four_canonical_grammar_pair_cross_eq_product_form (Real.exp U) hU0
  refine ⟨boundary, boundaryPrevious, hb, hbp, ?_⟩
  rw [heq, delta4FullATCumulative_exp_eq_critical,
    delta4FullATCumulative_exp_div_four_eq_critical]
  set x := criticalDelta4U U
  set y := criticalDelta4U (U - Real.log 4)
  set e := Real.exp (U / 2) with he_def
  have he_pos : (0:ℝ) < e := Real.exp_pos _
  have hU2 : Real.exp U = e * e := by
    rw [he_def, ← Real.exp_add, show U/2 + U/2 = U by ring]
  have hnegU2 : Real.exp (-U / 2) = e⁻¹ := by
    rw [neg_div, Real.exp_neg, ← he_def]
  have hnegU : Real.exp (-U) = (e * e)⁻¹ := by
    rw [Real.exp_neg, hU2]
  have hshift : Real.exp ((U - Real.log 4) / 2) = e / 2 := by
    rw [show (U - Real.log 4)/2 = U/2 - Real.log 2 by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring,
      Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2), ← he_def]
  rw [hnegU, hshift, hnegU2]
  have he_ne : e ≠ 0 := he_pos.ne'
  field_simp [he_ne]
  ring

/-! ## 3. Attempted forward shift — where the derivation actually stalls

`normalized_delta4_cross_eq_critical_cross` instantiated at `U + log 4` gives the one-scale-
forward version, relating `criticalDelta4U (U + log 4)` and `criticalDelta4U U` through a
**second, independently existentially-quantified** boundary pair. This is stated below purely
as the mechanical instantiation (it typechecks, since it is nothing more than the previous
theorem applied at a shifted point) — it is NOT yet a forward recurrence on
`criticalScaleStateQ`. -/
theorem normalized_delta4_cross_eq_critical_cross_shifted
    (U : ℝ) (hU0 : 0 ≤ Real.exp (U + Real.log 4)) :
    ∃ boundary' boundaryPrevious' : ℝ,
      |boundary'| ≤ 1 ∧ |boundaryPrevious'| ≤ 1 ∧
      Real.exp (-(U + Real.log 4)) *
        (∑ κ : Transform6 × Transform6,
            ∑ mn ∈
              ((Finset.range (Nat.floor (Real.exp (U + Real.log 4)) + 1)).filter
                  (scaleBlockIndex (Real.exp (U + Real.log 4))) ×ˢ
                (Finset.range (Nat.floor (Real.exp (U + Real.log 4) / 4) + 1)).filter
                  (scaleBlockIndex (Real.exp (U + Real.log 4) / 4))).filter
                  (fun mn => canonicalGrammarPairClass mn = κ),
              innovationJ mn.1 * innovationJ mn.2)
        =
        (1 / 2) * criticalDelta4U (U + Real.log 4) * criticalDelta4U U
          - boundaryPrevious' * Real.exp (-(U + Real.log 4) / 2) * criticalDelta4U (U + Real.log 4)
          - (1 / 2) * boundary' * Real.exp (-(U + Real.log 4) / 2) * criticalDelta4U U
          + boundary' * boundaryPrevious' * Real.exp (-(U + Real.log 4)) := by
  obtain ⟨boundary', boundaryPrevious', hb', hbp', heq⟩ :=
    normalized_delta4_cross_eq_critical_cross (U + Real.log 4) hU0
  refine ⟨boundary', boundaryPrevious', hb', hbp', ?_⟩
  rw [heq, show U + Real.log 4 - Real.log 4 = U by ring]

/-! ## 4. Descending to the raw sum level (before polarization)

`scale_block_aT_eq_innovation_sum_add_boundary` already rewrites `delta4FullATCumulative x`
as `scaleBlockInnovationSum x + boundary`, i.e. `Σ_{n ∈ annulus(x)} innovationJ n + boundary`
where `annulus(x)` is the index set `(Finset.range (⌊x⌋+1)).filter (scaleBlockIndex x)`
(itself a genuine `Finset.Ico`, per `downClosed_filter_eq_range`). The forward-shift step
`x ↦ 4x` therefore moves from the block `annulus(x)` (indices with `p(n+1) ∈ (x/4,x]`) to the
adjacent block `annulus(4x)` (indices with `p(n+1) ∈ (x,4x]`): a genuinely DIFFERENT,
index-disjoint set of primes, not an overlapping or telescoping one. This is the exact fact
that blocks the forward recurrence from being obtainable by summation-by-parts alone: there is
no shared index to cancel between the incoming block `annulus(4x)` and the two-scales-back
block `annulus(x/4)` that `criticalScaleStateQ` compares it against. -/

/-- **The scale-four annulus blocks at `x` and `4x` are index-disjoint.** No prime index
belongs to both `(x/4,x]` and `(x,4x]` under `p`, since these are disjoint real intervals and
`p` is a single-valued function. This is the concrete Lean fact underlying why
`scaleBlockInnovationSum (4*x)` and `scaleBlockInnovationSum x` share no common summand for
any cancellation/telescoping argument to act on. -/
theorem scaleBlockIndex_four_mul_disjoint (x : ℝ) :
    Disjoint
      ((Finset.range (Nat.floor (4 * x) + 1)).filter (scaleBlockIndex (4 * x)))
      ((Finset.range (Nat.floor x + 1)).filter (scaleBlockIndex x)) := by
  rw [Finset.disjoint_left]
  intro n hn4 hn1
  simp only [Finset.mem_filter, scaleBlockIndex] at hn4 hn1
  linarith [hn4.2.1, hn1.2.2]

/-! ## 5. Mathlib's elementary Chebyshev bounds, composed and normalized

The only unconditional bounds on `Chebyshev.theta` present in the pinned Mathlib are the
classical elementary two-sided bounds (`Chebyshev.theta_le_log4_mul_x`, `Chebyshev.theta_ge'`),
not a Prime Number Theorem error term and not a zero-free-region bound. Grep evidence: no
`IsLittleO`/asymptotic statement anywhere in `Mathlib.NumberTheory` relates `theta`/`psi`/
`vonMangoldt`/`primeCounting` to an error term smaller than `O(x)`. This section composes them
through the `chebyshevθ_floor_eq_theta` bridge and the `criticalDelta4U` normalization to make
the resulting rate explicit and compiled, rather than asserted. -/

/-- **Elementary two-sided bound on the Chebyshev error `x - θ(x)`, for `x ≥ 1`.** Direct
`linarith` composition of Mathlib's `theta_le_log4_mul_x` and `theta_ge'`; both bounds are
`O(x)` (dominant terms `(1 - log 4) * x` and `(1 - log 2) * x` respectively), not `o(x)` and
nowhere near the `O(√x log² x)` (or better) rate the terminal lock needs. -/
theorem chebyshev_error_two_sided_elementary {x : ℝ} (hx : 1 ≤ x) :
    (1 - Real.log 4) * x ≤ x - Chebyshev.theta x
      ∧
    x - Chebyshev.theta x
      ≤ x - (x - 1) * Real.log 2 + Real.log (x + 2) + 2 * Real.sqrt x * Real.log x := by
  constructor
  · linarith [Chebyshev.theta_le_log4_mul_x (by linarith : (0:ℝ) ≤ x)]
  · linarith [Chebyshev.theta_ge' hx]

/-- **The elementary Mathlib bound, after critical-line normalization, is exponentially large
in `U`, not subexponential.** At `x = exp U`, the elementary bound gives
`|exp(-U/2) * (x - θ x)| ≤ exp(-U/2) * (dominant O(x) terms) = O(exp(U/2))` — genuinely
exponential growth in `U`, strictly weaker than the already-compiled unconditional rate-1
bound `thetaScaleFourMellinEnergy_rate_one_source_bound` elsewhere in the repo (which already
reaches the `exp(U)`-normalized, i.e. `Re ρ ≤ 1`, rate). Composing Mathlib's elementary
Chebyshev bounds through the critical normalization therefore adds nothing toward
`Re ρ ≤ 1/2`: it does not even recover the rate already available unconditionally in-repo. -/
theorem elementary_bound_lower_side_normalized_is_exponential
    {U : ℝ} (hU : 0 ≤ U) :
    (1 - Real.log 4) * Real.exp (U / 2)
      ≤ Real.exp (-U / 2) * (Real.exp U - Chebyshev.theta (Real.exp U)) := by
  have hx1 : (1:ℝ) ≤ Real.exp U := Real.one_le_exp hU
  have hb := (chebyshev_error_two_sided_elementary hx1).1
  have he : Real.exp (-U / 2) * ((1 - Real.log 4) * Real.exp U)
      = (1 - Real.log 4) * Real.exp (U / 2) := by
    rw [neg_div, Real.exp_neg]
    have : Real.exp U = Real.exp (U / 2) * Real.exp (U / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    field_simp
  calc (1 - Real.log 4) * Real.exp (U / 2)
      = Real.exp (-U / 2) * ((1 - Real.log 4) * Real.exp U) := he.symm
    _ ≤ Real.exp (-U / 2) * (Real.exp U - Chebyshev.theta (Real.exp U)) := by
        apply mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)

/-! ## 6. Angle C — `offlineRestPrimeCountPart` carries no compiled bound, structurally

`offlineRestPrimitivePart` (`OfflineZeroOrbitDecomposition.lean`) is, by definition,
`x * (deterministic background + tsum over ALL nontrivial zeros other than the hypothesized
ρ of their residue terms)`. Exhaustive grep of the repo for any `_le_`/`_bound`/`_abs_le`/
`growth`/`Subexponential`/`bounded` theorem near `offlineRestPrimeCountPart` or
`offlineRestThetaPart` returns zero matches: only integrability facts
(`intervalIntegrable_inv_mul_offlineRestPrimeCountPart`) exist. This is not an oversight —
the "rest" term is an infinite sum over the very zero set whose distribution RH concerns, so
an unconditional magnitude bound on it is not a smaller lemma waiting to be composed from
existing material; it is exactly the missing content, present nowhere in this repo or its
pinned Mathlib. No lemma is stated here for this angle: there is no compiled fact to
compose it with. -/

/-! ## 7. Angle D — the Gram/PSD `VTkernel` representation is one-directional

`VTkernel_aT_eq_sum_weighted_R_sq` writes `VTkernel aT X N` as an exact sum of nonnegative
terms `gramWeight X j * (R (j+1))^2`. Nonnegativity of each term (`gramWeight_nonneg`) gives a
LOWER bound on the whole sum by any single term — the wrong direction for controlling
`R (j+1)` (the Chebyshev error term) itself, which needs an UPPER bound. Confirmed below as a
genuinely compiled fact, to make the direction explicit rather than asserted; grep for any
compiled upper bound on `VTkernel aT` or `canonicalTEnergy` returns zero matches, so there is
also no whole-sum bound to extract a single-term consequence from even if the direction were
reversible (Cauchy-Schwarz-style extraction from a sum bound to a single term is not generally
valid without extra structure in any case). -/

/-- **A single Gram term never exceeds the whole `VTkernel aT` sum (Angle D, made explicit).**
Direct consequence of `gramWeight_nonneg` and `Finset.single_le_sum`: the PSD Gram
representation gives a lower bound on `VTkernel aT X N` by any one term, not an upper bound
on that term — the direction needed to control `R (j+1)` is unavailable from this identity
alone. -/
theorem gramWeight_R_sq_le_VTkernel_aT
    (X : ℝ) (N : ℕ) (hX : X ≤ (p (N + 1) : ℝ)) {j : ℕ} (hj : j ∈ Finset.range N) :
    gramWeight X j * (R (j + 1)) ^ 2 ≤ VTkernel aT X N := by
  rw [VTkernel_aT_eq_sum_weighted_R_sq X N hX]
  exact Finset.single_le_sum
    (fun i _ => mul_nonneg (gramWeight_nonneg X i) (sq_nonneg (R (i + 1)))) hj

/-! ## 8. Angle F — exploiting adjacency (not just disjointness) via Chasles

`scaleBlockIndex_four_mul_disjoint` showed `annulus(x)` and `annulus(4x)` are disjoint. The
maintainer correctly notes disjointness alone doesn't preclude a cross-scale argument: the two
blocks are ADJACENT (`annulus(x) = (x/4,x]`, `annulus(4x) = (x,4x]`, shared boundary `x`), so
their union is the single wide annulus `(x/4,4x]`. This section builds that Chasles identity
directly — no new combinatorial machinery is needed: `scale_block_aT_eq_innovation_sum_add_
boundary` is already stated for a GENERIC `x`, so instantiating it at `x` and at `4*x`
separately (using `(4*x)/4 = x`) and adding produces the union identity for free. -/

/-- **Chasles identity across the two adjacent annulus blocks.** The wide-window cumulative
difference `fullATCumulative (4*x) - fullATCumulative (x/4)` (spanning the UNION `(x/4,4x]` of
the two adjacent blocks) equals the SUM of the two blocks' innovation sums, up to a boundary of
size at most `2` (the two individual boundaries from instantiating `scale_block_aT_eq_
innovation_sum_add_boundary` at `x` and at `4x`). This is the genuine Chasles/adjacency fact
requested: it combines the two blocks additively into one clean wide-window statement, rather
than stopping at their disjointness. -/
theorem scaleBlockInnovationSum_four_mul_add_self_eq_wide_annulus_add_boundary
    (x : ℝ) (hx0 : 0 ≤ x) :
    ∃ boundary : ℝ, |boundary| ≤ 2 ∧
      fullATCumulative (4 * x) - fullATCumulative (x / 4)
        = scaleBlockInnovationSum (4 * x) + scaleBlockInnovationSum x + boundary := by
  have h4x0 : (0:ℝ) ≤ 4 * x := by linarith
  obtain ⟨b1, hb1, heq1⟩ := scale_block_aT_eq_innovation_sum_add_boundary x hx0
  obtain ⟨b2, hb2, heq2⟩ := scale_block_aT_eq_innovation_sum_add_boundary (4 * x) h4x0
  have hquarter : fullATCumulative (4 * x / 4) = fullATCumulative x := by
    congr 1; ring
  unfold scaleBlockInnovationSum
  have hb12 : |b1 + b2| ≤ 2 := by
    rcases abs_le.mp hb1 with ⟨hb1l, hb1u⟩
    rcases abs_le.mp hb2 with ⟨hb2l, hb2u⟩
    rw [abs_le]
    constructor <;> linarith
  refine ⟨b1 + b2, hb12, ?_⟩
  linarith [heq1, heq2, hquarter]

/-- **The wide-window Chasles identity, restated on `delta4FullATCumulative`.** Direct
corollary: `delta4FullATCumulative (4*x) + delta4FullATCumulative x` (the SUM of the two
adjacent blocks' raw cumulative differences) equals `fullATCumulative (4*x) -
fullATCumulative (x/4)`, matching the wide annulus endpoint exactly. Pure telescoping algebra
(`4*x/4 = x`), stated to make the connection to `criticalDelta4U` explicit for composition. -/
theorem delta4FullATCumulative_four_mul_add_self_eq_wide_window (x : ℝ) :
    delta4FullATCumulative (4 * x) + delta4FullATCumulative x
      = fullATCumulative (4 * x) - fullATCumulative (x / 4) := by
  unfold delta4FullATCumulative
  have hquarter : 4 * x / 4 = x := by ring
  rw [hquarter]
  ring

/-! ## 9. Where the Chasles identity actually lands relative to `criticalScaleStateQ`

Composing §8's two results: `delta4FullATCumulative (4*x) + delta4FullATCumulative x =
scaleBlockInnovationSum (4*x) + scaleBlockInnovationSum x + boundary`, `|boundary| ≤ 2` — a
genuine, clean, adjacency-exploiting SUM identity (not merely "disjoint, therefore nothing").

But this identity is a statement about `delta4FullATCumulative (4*x) + delta4FullATCumulative
x` — the SUM of two CONSECUTIVE windows `(x/4,x]` and `(x,4x]`, i.e. at critical-line
coordinates `criticalDelta4U (U+log4)` and `criticalDelta4U U` (consecutive, sharing boundary
`x = exp U`).

`criticalScaleStateQ`, however, is defined as `criticalDelta4U U ^ 2 + criticalDelta4U (U -
log 4) ^ 2`, and the forward step needs `criticalScaleStateQ (U + log 4) - criticalScaleStateQ
U = criticalDelta4U (U + log 4) ^ 2 - criticalDelta4U (U - log 4) ^ 2` — a DIFFERENCE OF
SQUARES between `criticalDelta4U (U + log 4)` (window `(x,4x]`) and `criticalDelta4U (U -
log 4)` (window `(x/16, x/4]`). These two windows are NOT adjacent (they are separated by the
intervening window `(x/4, x]`), so the Chasles/adjacency identity just built — which combines
CONSECUTIVE windows `(x/4,x]` and `(x,4x]` — does not directly telescope the pair that
`criticalScaleStateQ`'s own definition actually compares. This is the precise, Lean-grounded
reason the adjacency fact, while genuine, does not by itself close the forward recurrence AS
`criticalScaleStateQ` IS CURRENTLY DEFINED: the definition skips one window, while the Chasles
identity combines consecutive ones.

The natural quantity the Chasles identity DOES control directly is the sum of two consecutive
raw deltas, `delta4FullATCumulative (4*x) + delta4FullATCumulative x`, equivalently the wide
window `Σ_{n : x/4 < p(n+1) ≤ 4x} innovationJ n` (via `scaleBlockInnovationSum`). The exact
remaining unproved statement, stated precisely rather than left as "none": -/

/- **First unproved internal lemma (stated, not proved, per the maintainer's requirement to
descend to an exact signature).** An unconditional bound on the wide-window innovation sum
that the Chasles identity of §8 reduces the problem to. If this compiled with `d = 0` (a
genuine `O(√x log² x)`-type rate, i.e. exponent `1/2` after the `x = exp U` substitution), it
would compose with §8's identities to give a real bound on `delta4FullATCumulative (4*x) +
delta4FullATCumulative x`, hence (after separately relating the SUM back to the DIFFERENCE
`criticalScaleStateQ` actually needs — itself a further gap, since sum and difference of the
same two quantities carry different information) real forward progress. THIS STATEMENT IS NOT
PROVED — it is recorded here only as a text specification, not committed as a Lean
declaration, per instruction: a `sorry`/incomplete proof is not permitted in this file. Its
exact signature, for the record:

```lean
theorem scale_block_innovation_sum_four_mul_add_self_bound
    (x : ℝ) (hx1 : 1 ≤ x) :
    ∃ C : ℝ, 0 ≤ C ∧
      |scaleBlockInnovationSum (4 * x) + scaleBlockInnovationSum x|
        ≤ C * Real.sqrt x * (Real.log x) ^ 2
```

No proof of this signature is attempted in this file: doing so honestly requires the same
unconditional Chebyshev-error-magnitude content identified as absent from this repo and its
pinned Mathlib in §§5-7 above (Angles A-D) — the Chasles/adjacency recomposition changes the
SHAPE of the target (one clean wide-window sum instead of a polarized cross-product or two
disjoint blocks) but not the underlying analytic content required to bound it. No Lean
declaration is added for it in this file, per instruction against leaving unproved/`sorry`
statements committed. -/

end RhGap
