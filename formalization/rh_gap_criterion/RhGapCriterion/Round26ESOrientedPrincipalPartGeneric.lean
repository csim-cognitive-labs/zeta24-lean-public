/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26EQCoboundaryLocalUniform

/-!
# Tour 26-ES — an oriented continuation pair's dominant meromorphic behaviour at a pole of `F51`
is inherited GENERICALLY from `F51`

`Round26EQ` proved that `coboundaryChannelLimit` (the cobord channel `tau15 - tau51`) is
holomorphic on the whole open right half-plane `coboundaryDomain = {s | 0 < Re s}` — in
particular at every nontrivial zeta zero. This module draws the purely-analytic consequence: IF
two functions `F15`, `F51` form an "oriented continuation pair" (their difference equals the
cobord channel on `coboundaryDomain`, `IsOrientedContinuationPair`, a named PREDICATE, never
assumed inhabited) AND `F51` has a pole at some point `z` of the half-plane, THEN `F15` has the
SAME meromorphic order and the SAME trailing coefficient as `F51` at `z`. The `zeta`-zero
corollary (S4) uses the zerohood hypothesis `IsNontrivialZetaZero` ONLY to extract `0 < Re ρ`,
exactly as `Round26EQ`'s own TARGET 7 does: the statement is `GENERIC_Z_VALID`, i.e. it says
nothing that is not already true of every point of the half-plane.

No existence of a continuation of the individual sectors `tau15`/`tau51` is assumed anywhere
(`IsOrientedContinuationPair` is a hypothesis name, not a theorem that such a pair exists);
`Re rho = 1/2` is never assumed; `RiemannHypothesis` and `orientedFidelitySurface` are never
mentioned. S5 exhibits ONE canonical way to manufacture such a pair out of an arbitrary
"cross continuation" `Ccross` — again without asserting that any particular `Ccross` exists —
and S6 checks that pair against the raw Dirichlet series on `Re s > 1`, conditionally on `Ccross`
agreeing there with the sum of the two raw sector series (a PARAMETER hypothesis `hC`, not an
existence claim).

## Scope discipline

Purely analytic. `RIEMANN_HYPOTHESIS_PROVED` remains `false`. This module proves nothing about
whether any `IsOrientedContinuationPair` is inhabited, nor about `meromorphicOrderAt` of the
individual sector series `grammarSectorPrimeDirichlet Transform6.tau15/tau51` themselves (which,
per `Round26EQ`'s scope note, have no known meromorphic continuation beyond `Re s > 1`).
-/

noncomputable section

open Filter Topology

namespace RhGap

/-! ## S1 — the coboundary channel is analytic, hence of nonnegative meromorphic order, at every
point of the open right half-plane -/

/-- **The cobord channel is analytic at every point of `coboundaryDomain`.** -/
theorem coboundaryChannelLimit_analyticAt {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ coboundaryChannelLimit z :=
  coboundaryChannelLimit_differentiableOn.analyticAt
    (isOpen_coboundaryDomain.mem_nhds (show z ∈ coboundaryDomain from hz))

/-- **The cobord channel has nonnegative meromorphic order at every point of the open right
half-plane.** Immediate from analyticity (S1) via `AnalyticAt.meromorphicOrderAt_nonneg`. -/
theorem coboundaryChannelLimit_meromorphicOrderAt_nonneg {z : ℂ} (hz : 0 < z.re) :
    0 ≤ meromorphicOrderAt coboundaryChannelLimit z :=
  (coboundaryChannelLimit_analyticAt hz).meromorphicOrderAt_nonneg

/-! ## S2 — the named predicate of an oriented continuation pair -/

/-- Two functions form an ORIENTED PAIR if their difference is EXACTLY the cobord channel on the
open right half-plane. No existence is asserted here: this is a hypothesis name, to be
instantiated (or not) elsewhere. -/
def IsOrientedContinuationPair (F15 F51 : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → F15 s - F51 s = coboundaryChannelLimit s

/-! ## S3 — central theorem: order and trailing-coefficient equality at a generic pole of `F51` -/

/-- **If `F15`, `F51` form an oriented pair and `F51` has a pole at a point `z` of the open right
half-plane, then `F15` has the SAME meromorphic order as `F51` at `z`.** Uses nothing about `z`
beyond `0 < Re z` and the pair hypothesis; in particular it does not assume `z` is a zeta zero. -/
theorem orientedPair_meromorphicOrderAt_eq
    {F15 F51 : ℂ → ℂ} (hpair : IsOrientedContinuationPair F15 F51)
    {z : ℂ} (hz : 0 < z.re)
    (hF51 : MeromorphicAt F51 z)
    (hpole : meromorphicOrderAt F51 z < 0) :
    meromorphicOrderAt F15 z = meromorphicOrderAt F51 z := by
  set H := coboundaryChannelLimit with hHdef
  have heq_nhds : F15 =ᶠ[𝓝 z] (F51 + H) := by
    filter_upwards [isOpen_coboundaryDomain.mem_nhds (show z ∈ coboundaryDomain from hz)]
      with s hs
    have h := hpair s hs
    change F15 s = F51 s + H s
    rw [hHdef]
    linear_combination h
  have heq_nhdsNE : F15 =ᶠ[𝓝[≠] z] (F51 + H) := heq_nhds.filter_mono nhdsWithin_le_nhds
  have hH_analytic : AnalyticAt ℂ H z := coboundaryChannelLimit_analyticAt hz
  have hH_mero : MeromorphicAt H z := hH_analytic.meromorphicAt
  have hH_order_nonneg : 0 ≤ meromorphicOrderAt H z := hH_analytic.meromorphicOrderAt_nonneg
  have hlt : meromorphicOrderAt F51 z < meromorphicOrderAt H z :=
    lt_of_lt_of_le hpole hH_order_nonneg
  have hsum : meromorphicOrderAt (F51 + H) z = meromorphicOrderAt F51 z :=
    meromorphicOrderAt_add_eq_left_of_lt hH_mero hlt
  rw [meromorphicOrderAt_congr heq_nhdsNE, hsum]

/-- **If `F15`, `F51` form an oriented pair and `F51` has a pole at a point `z` of the open right
half-plane, then `F15` has the SAME meromorphic trailing coefficient as `F51` at `z`.** Same
hypotheses as `orientedPair_meromorphicOrderAt_eq`. -/
theorem orientedPair_meromorphicTrailingCoeffAt_eq
    {F15 F51 : ℂ → ℂ} (hpair : IsOrientedContinuationPair F15 F51)
    {z : ℂ} (hz : 0 < z.re)
    (hF51 : MeromorphicAt F51 z)
    (hpole : meromorphicOrderAt F51 z < 0) :
    meromorphicTrailingCoeffAt F15 z = meromorphicTrailingCoeffAt F51 z := by
  set H := coboundaryChannelLimit with hHdef
  have heq_nhds : F15 =ᶠ[𝓝 z] (F51 + H) := by
    filter_upwards [isOpen_coboundaryDomain.mem_nhds (show z ∈ coboundaryDomain from hz)]
      with s hs
    have h := hpair s hs
    change F15 s = F51 s + H s
    rw [hHdef]
    linear_combination h
  have heq_nhdsNE : F15 =ᶠ[𝓝[≠] z] (F51 + H) := heq_nhds.filter_mono nhdsWithin_le_nhds
  have hH_analytic : AnalyticAt ℂ H z := coboundaryChannelLimit_analyticAt hz
  have hH_mero : MeromorphicAt H z := hH_analytic.meromorphicAt
  have hH_order_nonneg : 0 ≤ meromorphicOrderAt H z := hH_analytic.meromorphicOrderAt_nonneg
  have hlt : meromorphicOrderAt F51 z < meromorphicOrderAt H z :=
    lt_of_lt_of_le hpole hH_order_nonneg
  have hsum : meromorphicTrailingCoeffAt (F51 + H) z = meromorphicTrailingCoeffAt F51 z :=
    MeromorphicAt.meromorphicTrailingCoeffAt_add_eq_left_of_lt hH_mero hlt
  rw [meromorphicTrailingCoeffAt_congr_nhdsNE heq_nhdsNE, hsum]

/-! ## S4 — GENERIC_Z_VALID classification: the corollary at a true zeta zero uses zerohood ONLY
to extract `0 < Re ρ` -/

/-- **At a nontrivial zeta zero, `F15` and `F51` share the same trailing coefficient, provided
`F51` has a pole there.** The proof is EXACTLY the one-line application of
`orientedPair_meromorphicTrailingCoeffAt_eq` to `(isNontrivialZetaZero_re_mem_Ioo rho.property).1`
— formal evidence that no provenance beyond `0 < Re ρ` is consumed. -/
theorem orientedPair_trailingCoeff_eq_at_zeta_zero
    {F15 F51 : ℂ → ℂ} (hpair : IsOrientedContinuationPair F15 F51)
    (rho : {z : ℂ // IsNontrivialZetaZero z})
    (hF51 : MeromorphicAt F51 (rho : ℂ))
    (hpole : meromorphicOrderAt F51 (rho : ℂ) < 0) :
    meromorphicTrailingCoeffAt F15 (rho : ℂ)
      = meromorphicTrailingCoeffAt F51 (rho : ℂ) :=
  orientedPair_meromorphicTrailingCoeffAt_eq hpair
    (isNontrivialZetaZero_re_mem_Ioo rho.property).1 hF51 hpole

/-! ## S5 — canonical instantiation by the cross sum (no existence of `Ccross` asserted) -/

/-- Canonical decomposition of a cross continuation into its two oriented components. No
existence of `Ccross` is asserted: this is a PARAMETERIZED definition. -/
noncomputable def orientedTau15Continuation (Ccross : ℂ → ℂ) (s : ℂ) : ℂ :=
  (Ccross s + coboundaryChannelLimit s) / 2

noncomputable def orientedTau51Continuation (Ccross : ℂ → ℂ) (s : ℂ) : ℂ :=
  (Ccross s - coboundaryChannelLimit s) / 2

/-- **`orientedTau15Continuation Ccross` and `orientedTau51Continuation Ccross` always form an
oriented pair**, for ANY `Ccross` — this is a purely algebraic fact about the decomposition,
independent of whether `Ccross` has any analytic meaning. -/
theorem orientedContinuation_isPair (Ccross : ℂ → ℂ) :
    IsOrientedContinuationPair
      (orientedTau15Continuation Ccross) (orientedTau51Continuation Ccross) := by
  intro s _
  unfold orientedTau15Continuation orientedTau51Continuation
  ring

theorem orientedContinuation_add (Ccross : ℂ → ℂ) (s : ℂ) :
    orientedTau15Continuation Ccross s + orientedTau51Continuation Ccross s = Ccross s := by
  unfold orientedTau15Continuation orientedTau51Continuation
  ring

theorem orientedContinuation_sub (Ccross : ℂ → ℂ) (s : ℂ) :
    orientedTau15Continuation Ccross s - orientedTau51Continuation Ccross s
      = coboundaryChannelLimit s := by
  unfold orientedTau15Continuation orientedTau51Continuation
  ring

/-! ## S6 — agreement with the raw series on `Re s > 1`, UNDER a parameter hypothesis on `Ccross`
-/

/-- **On `Re s > 1`, IF `Ccross` agrees there with the sum of the two raw sector Dirichlet
series, THEN `orientedTau15Continuation Ccross` agrees with the raw `tau15` sector series.** The
hypothesis `hC` is a PARAMETER, not an existence claim: no witness `Ccross` satisfying `hC` is
produced or asserted to exist. -/
theorem orientedTau15Continuation_eq_raw_re_gt_one
    {Ccross : ℂ → ℂ}
    (hC : ∀ s : ℂ, 1 < s.re →
      Ccross s = grammarSectorPrimeDirichlet Transform6.tau15 s
                 + grammarSectorPrimeDirichlet Transform6.tau51 s)
    {s : ℂ} (hs : 1 < s.re) :
    orientedTau15Continuation Ccross s = grammarSectorPrimeDirichlet Transform6.tau15 s := by
  unfold orientedTau15Continuation
  rw [hC s hs, coboundaryChannelLimit_eq_sector_difference hs]
  ring

/-- **On `Re s > 1`, IF `Ccross` agrees there with the sum of the two raw sector Dirichlet
series, THEN `orientedTau51Continuation Ccross` agrees with the raw `tau51` sector series.** -/
theorem orientedTau51Continuation_eq_raw_re_gt_one
    {Ccross : ℂ → ℂ}
    (hC : ∀ s : ℂ, 1 < s.re →
      Ccross s = grammarSectorPrimeDirichlet Transform6.tau15 s
                 + grammarSectorPrimeDirichlet Transform6.tau51 s)
    {s : ℂ} (hs : 1 < s.re) :
    orientedTau51Continuation Ccross s = grammarSectorPrimeDirichlet Transform6.tau51 s := by
  unfold orientedTau51Continuation
  rw [hC s hs, coboundaryChannelLimit_eq_sector_difference hs]
  ring

end RhGap

#check RhGap.coboundaryChannelLimit_analyticAt
#check RhGap.coboundaryChannelLimit_meromorphicOrderAt_nonneg
#check RhGap.IsOrientedContinuationPair
#check RhGap.orientedPair_meromorphicOrderAt_eq
#check RhGap.orientedPair_meromorphicTrailingCoeffAt_eq
#check RhGap.orientedPair_trailingCoeff_eq_at_zeta_zero
#check RhGap.orientedTau15Continuation
#check RhGap.orientedTau51Continuation
#check RhGap.orientedContinuation_isPair
#check RhGap.orientedContinuation_add
#check RhGap.orientedContinuation_sub
#check RhGap.orientedTau15Continuation_eq_raw_re_gt_one
#check RhGap.orientedTau51Continuation_eq_raw_re_gt_one

#print axioms RhGap.coboundaryChannelLimit_analyticAt
#print axioms RhGap.orientedPair_meromorphicOrderAt_eq
#print axioms RhGap.orientedPair_meromorphicTrailingCoeffAt_eq
#print axioms RhGap.orientedPair_trailingCoeff_eq_at_zeta_zero
#print axioms RhGap.orientedContinuation_isPair
#print axioms RhGap.orientedTau15Continuation_eq_raw_re_gt_one
#print axioms RhGap.orientedTau51Continuation_eq_raw_re_gt_one
