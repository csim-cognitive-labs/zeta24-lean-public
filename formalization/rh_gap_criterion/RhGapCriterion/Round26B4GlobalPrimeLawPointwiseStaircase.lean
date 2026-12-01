/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.Round26B4GlobalPrimeLawTrend

namespace RhGapCriterion

noncomputable section

/-!
# Pointwise-eventual staircase closure (Tour 10R)

This module closes the "eventual" obligations for the global prime-side
candidate WITHOUT ever uniformizing the cutoff. The recurrence is carried on
the eventual statement itself: `∀ n, ∀ᶠ N, P n N`, never
`∀ᶠ N, ∀ n, P n N`. The latter would silently demand a single cutoff working
simultaneously for every index `n`, which is a strictly stronger and
unjustified hypothesis.
-/

/-- Abstract pointwise-eventual staircase closure: the base holds eventually in
`N`, and each step holds eventually in `N` (for a possibly different tail
depending on `n`). The conclusion is obtained index by index, never through a
single uniform cutoff. -/
theorem eventually_nonneg_of_pointwise_eventual_staircase
    (F : ℕ → ℕ → ℝ)
    (hfour : ∀ᶠ N in Filter.atTop, 0 ≤ F 4 N)
    (hstep : ∀ n, 4 ≤ n → ∀ᶠ N in Filter.atTop, F n N ≤ F (n + 1) N) :
    ∀ n, 4 ≤ n → ∀ᶠ N in Filter.atTop, 0 ≤ F n N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hfour
  | succ k hk ih =>
      filter_upwards [ih, hstep k hk] with N h1 h2
      linarith

/-- The abstract pointwise-eventual staircase closure transported to the limit:
each limiting coefficient from index four onward is nonnegative. -/
theorem limit_nonneg_from_pointwise_eventual_staircase
    (F : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (hfour : ∀ᶠ N in Filter.atTop, 0 ≤ F 4 N)
    (hstep : ∀ n, 4 ≤ n → ∀ᶠ N in Filter.atTop, F n N ≤ F (n + 1) N)
    (hlim : ∀ n, Filter.Tendsto (fun N => F n N) Filter.atTop (nhds (a n))) :
    ∀ n, 4 ≤ n → 0 ≤ a n := by
  intro n hn
  exact ge_of_tendsto (hlim n)
    (eventually_nonneg_of_pointwise_eventual_staircase F hfour hstep n hn)

/-- A sequence converging to a strictly positive limit is eventually
nonnegative (indeed eventually nonnegative is weaker than what is proved:
eventually at least `0`, obtained from eventual strict positivity). -/
theorem eventually_nonneg_of_pos_limit (u : ℕ → ℝ) (a : ℝ)
    (hlim : Filter.Tendsto u Filter.atTop (nhds a)) (ha : 0 < a) :
    ∀ᶠ N in Filter.atTop, 0 ≤ u N :=
  hlim.eventually (eventually_ge_nhds ha)

/-- Two sequences with strictly ordered limits are eventually ordered the
same way. -/
theorem eventually_le_of_lt_limits (u v : ℕ → ℝ) (a b : ℝ)
    (hu : Filter.Tendsto u Filter.atTop (nhds a))
    (hv : Filter.Tendsto v Filter.atTop (nhds b))
    (hab : a < b) :
    ∀ᶠ N in Filter.atTop, u N ≤ v N := by
  have hw : Filter.Tendsto (fun N => v N - u N) Filter.atTop (nhds (b - a)) :=
    hv.sub hu
  have hab' : (0 : ℝ) < b - a := sub_pos.mpr hab
  filter_upwards [hw.eventually (eventually_ge_nhds hab')] with N hN
  linarith

/-- Pendant of `eventually_le_of_lt_limits`: eventual order on the sequences
transports to (non-strict) order on the limits. -/
theorem le_of_eventually_le_limits (u v : ℕ → ℝ) (a b : ℝ)
    (hu : Filter.Tendsto u Filter.atTop (nhds a))
    (hv : Filter.Tendsto v Filter.atTop (nhds b))
    (h : ∀ᶠ N in Filter.atTop, u N ≤ v N) :
    a ≤ b :=
  le_of_tendsto_of_tendsto hu hv h

/-- First exact universal obligation, required only eventually in the cutoff. -/
def PrimeLaguerreBaseFourEventually : Prop :=
  ∀ᶠ N in Filter.atTop, 0 ≤ canonicalFinitePrimeLaguerreScore 4 N

/-- Second exact universal obligation, required only eventually in the cutoff,
separately for each index `n`. -/
def PrimeLaguerreStepEventually : Prop :=
  ∀ n, 4 ≤ n → ∀ᶠ N in Filter.atTop,
    canonicalFinitePrimeLaguerreScore n N ≤ canonicalFinitePrimeLaguerreScore (n + 1) N

/-- The fixed-index limit identity for the concrete prime-side score. -/
def CanonicalPrimeLaguerreLimit (a : ℕ → ℝ) : Prop :=
  ∀ n, Filter.Tendsto (fun N => canonicalFinitePrimeLaguerreScore n N)
    Filter.atTop (nhds (a n))

/-- Concrete instantiation of the pointwise-eventual staircase closure on the
canonical prime-side score. -/
theorem canonicalPrimeLaguerreLimit_nonneg_of_eventual_staircase
    (a : ℕ → ℝ)
    (hfour : PrimeLaguerreBaseFourEventually)
    (hstep : PrimeLaguerreStepEventually)
    (hlim : CanonicalPrimeLaguerreLimit a) :
    ∀ n, 4 ≤ n → 0 ≤ a n :=
  limit_nonneg_from_pointwise_eventual_staircase
    canonicalFinitePrimeLaguerreScore a hfour hstep hlim

/-- The universal (for every `N ≥ 2`) base obligation is in particular
eventual. -/
theorem primeLaguerreBaseFourEventually_of_universal
    (h : PrimeLaguerreBaseFour) : PrimeLaguerreBaseFourEventually := by
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  exact h N hN

/-- The universal (for every `N ≥ 2`) domination obligation is in particular
eventual, index by index. -/
theorem primeLaguerreStepEventually_of_domination
    (h : PrimeLaguerreDomination) : PrimeLaguerreStepEventually := by
  intro n hn
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  exact finitePrimeLaguerreScore_mono_of_domination liArchimedeanTrend n N
    (h N n hN hn)

end

end RhGapCriterion
