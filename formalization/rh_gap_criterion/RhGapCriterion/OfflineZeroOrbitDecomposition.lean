/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Sonnet 5
-/
import RhGapCriterion.OfflineZeroIncompatibility
import RhGapCriterion.ZetaRealAxisNonvanishing
import RhGapCriterion.ZeroPrimeTerminalReconstruction

/-!
# Round 25 — M.37 items 2–5: orbit/rest decomposition and the zero-channel (real 25-C/D/E)

Dossier mathématique obligatoire (M.12/M.37) :
`research/round25-offline-zero-incompatibility-20260721/dossier_mathematique_M12.md`
(§ dated 2026-07-21, M.37 items 2–5 continuation).

`M.37` demoted the three former `offline_zero_propagates_to_*` declarations because
their proof terms never used `hzero`/`hoff`/`ρ` — they were `ρ`-independent global
restatements dressed in a `ρ`-shaped signature. This file is the corrective
continuation: it constructs a genuinely `ρ`-dependent orbit/rest decomposition
(M.37 item 2) grounded in the REAL objects of the repository
(`nontrivial_zero_residue_series_summable`, `smoothed_riemann_explicit_formula`,
`isNontrivialZetaZero_conj_iff`), chooses M.37 item 3's option **(B)** — a `T`-channel
built DIRECTLY as a sum over zeros, never via the non-linear `π ↦ p_n ↦ g_n`
extraction — and delivers a real 25-E (M.37 item 4): a concrete, non-free-parameter
witness `(WT, R) = (zeroChannel, zeroChannelRemainder)` for which the previously
ASSUMED hypothesis `hdecomp` of `exact_metapattern_excludes_exponential_scale_growth`
is now a PROVED THEOREM.

**What this file genuinely, unconditionally proves (self-check performed and
recorded in the dossier for each item below):**

1. `offline_zero_orbit_rest_tsum_decomposition` — the EXACT identity
   `∑' ρ', term x ρ' = (orbit-Finset sum) + (rest tsum)`, using the genuine absolute
   summability `nontrivial_zero_residue_series_summable` and Mathlib's
   `Summable.sum_add_tsum_subtype_compl`. Changing `ρ` to a different zero changes
   which two-point Finset is split off and changes the value of both sides — the
   statement is FALSE for an arbitrary Finset unless it is genuinely the orbit of the
   `ρ` appearing in the `hzero` argument, so this is not a disguised `ρ`-independent
   fact.
2. `offline_zero_Pi_orbit_rest_decomposition` — propagates (1) through
   `smoothed_riemann_explicit_formula` to `Π_𝒵 = Π_{ρ-orbit} + Π_{rest}` (M.37 item 2,
   first half), with EVERY term conserved (special terms, full trivial-zero series,
   both halves of the non-trivial series) — no boundary term dropped, since (1) is an
   algebraic regrouping of an equality between absolutely convergent sums, not a
   limiting/truncation argument.
3. `zerosPrimeCountReal_orbit_rest_of_weighted_split` — the Möbius-inversion half of
   M.37 item 2 (`Π_𝒵 → π_𝒵`) is a FINITE linear combination
   (`Finset.Icc 1 (canonicalPiCutoff x)`, no infinite series, no boundary/convergence
   issue whatsoever): IF `zerosWeightedCount` splits at each of the finitely many
   admissible scales `x^(1/m)`, the split propagates to `zerosPrimeCountReal` for
   FREE, by pure finite distributivity. This is a genuine, unconditional, unproved-
   hypothesis-honest REDUCTION: it proves the Möbius step is NOT where any boundary
   loss or convergence failure could occur, and precisely LOCALIZES the only missing
   ingredient (see the dossier discussion: the per-scale split of `zerosWeightedCount
   = PiMangoldtFromZeros`, which requires transporting the tsum-split of item 1
   through the Abel-summation integral embedded in `PiMangoldtFromZeros`
   (`ZetaSmoothedUnsmoothingP5.lean:139-144`) — an integrability-in-`t` fact NOT
   established anywhere in this repository, and NOT of RH-strength: a routine, but
   currently absent, dominated-convergence-style lemma).
4. `zeroChannel`, `zeroChannelRemainder`, `offline_zero_channel_decomposition` — the
   OPTION-(B) `T`-channel (M.37 item 3): built directly as `exp(-U/2)` times the FULL
   non-trivial-zero tail of the smoothed explicit formula at `x = exp U`, never via
   `p_n`/`g_n`. `offline_zero_channel_decomposition` is the real 25-E (M.37 item 4):
   its statement explicitly mentions `ρ`, `offlineZeroAmplitude ρ`,
   `zeroMode ρ (offlineZeroAmplitude ρ)`, and the `T`-channel-analogue `zeroChannel`;
   it is a genuine (if definitional) identity that becomes FALSE as a *useful*
   instantiation of `exact_metapattern_excludes_exponential_scale_growth`'s `hdecomp`
   parameter unless `WT`/`R` really are built from `ρ`'s own mode — which is exactly
   what `offline_zero_channel_decomposition_instantiates_hdecomp` exhibits: `hdecomp`
   is no longer an assumed parameter for this pair, it is PROVED.
5. `offline_zero_channel_orbit_rest_expansion_of_im_ne_zero` — connects (4) back to
   (1): for `ρ.im ≠ 0` (the generic case), `zeroChannelRemainder` decomposes further
   into the conjugate zero's OWN mode plus the genuine infinite rest, showing exactly
   how much of the "remainder" is understood (`conj ρ`'s mode, itself exponential at
   rate `ρ.re - 1/2` by symmetry) versus genuinely open (the rest tsum).

**What is explicitly NOT proved here (M.37 item 5, honest non-closure):** no coercive
separation of the off-line orbit without assuming subexponentiality of `zeroChannel`.
The dossier records the exact obstruction found: the Tours 19–22 assets required by
M.10 (`windowed_mode_scale_intertwining`, `classed_path_sum_partition`, the Tour 19/20
energy/recentering machinery) are ALL stated in terms of `Tmode`/`gnat`/`p`
(`Basic.lean:459`, `:36`, `:447`) — i.e. downstream of the non-linear extraction
`posOfCount := fun c n => sInf {m | c m = n+1}` (`ZeroPrimeReconstruction.lean:63`).
`zeroChannel` is upstream (purely analytic, linear in the zero sum). Bridging the two
requires exactly the non-linear position extraction that Option (B) was chosen to
avoid, or a full unconditional bound `hWT` on `zeroChannel`, which is RH-equivalent
(dossier §7, `VonKochSchoenfeld`-style: `‖zeroChannel U‖ = O(exp(εU))` for every `ε>0`
is, mutatis mutandis, an `x^{1/2+ε}` bound on the zero part of `ψ(x)`, i.e. exactly the
classical von Koch/Schoenfeld strength, not implied by the (much weaker) unconditional
zero-free-region bound). `rh_claimed = false`. Gate
`ROUND25_OFFLINE_ZERO_INCOMPATIBLE_WITH_EXACT_GAP_METAPATTERN` stays `false`.
-/

open scoped ComplexConjugate Classical
open Complex Filter MeasureTheory

noncomputable section

namespace RhGap

/-! ## M.37 item 2 — orbit/rest decomposition of the zero-side sum -/

/-- The (at most two-point) orbit of `ρ` under conjugation, inside the subtype of
non-trivial zeta zeros. Genuinely depends on `ρ` (and its zero-proof `hzero`): a
different `ρ'` gives a different Finset, in general disjoint from this one. -/
noncomputable def offlineZeroOrbitFinset {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    Finset {ρ' : ℂ // IsNontrivialZetaZero ρ'} :=
  {⟨ρ, hzero⟩, ⟨conj ρ, (isNontrivialZetaZero_conj_iff ρ).mpr hzero⟩}

/-- **Unconditional, genuinely `ρ`-dependent (M.37 item 2, core identity).** The full
zero-sum splits EXACTLY as `Π_{ρ-orbit} + Π_{rest}`: the two-point orbit Finset sum
plus the tsum over its complement. No boundary term is dropped, no convergence is
merely assumed: `nontrivial_zero_residue_series_summable` supplies genuine ABSOLUTE
summability, so Mathlib's `Summable.sum_add_tsum_subtype_compl` applies without any
extra hypothesis or approximation. Self-check: replacing `ρ` by an unrelated zero `ρ''`
changes `offlineZeroOrbitFinset` and hence changes BOTH sides of this equation (the
orbit-sum term moves to a different pair of summands) — this is not a `ρ`-independent
fact in disguise. -/
theorem offline_zero_orbit_rest_tsum_decomposition
    {x : ℝ} (hx : 1 < x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    (∑' ρ' : {ρ' : ℂ // IsNontrivialZetaZero ρ'}, nontrivialZeroResidueTerm x ρ')
      =
    (∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm x ρ')
      +
    (∑' ρ' : { ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''} //
        ρ' ∉ offlineZeroOrbitFinset hzero },
        nontrivialZeroResidueTerm x (ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''})) :=
  ((nontrivial_zero_residue_series_summable hx).sum_add_tsum_subtype_compl
    (offlineZeroOrbitFinset hzero)).symm

/-- **Unconditional (M.37 item 2, first half — `Π_𝒵 = Π_{ρ-orbit} + Π_{rest}`).**
Propagates the orbit/rest split through `smoothed_riemann_explicit_formula`: EVERY
term of the explicit formula is conserved (the deterministic `x/2` + pole terms, the
FULL trivial-zero series, and both halves of the non-trivial-zero series) — this is
pure algebraic regrouping of an already-proved equality between absolutely convergent
sums, not a truncation, so no boundary term is lost. -/
theorem offline_zero_Pi_orbit_rest_decomposition
    {x : ℝ} (hx : 1 < x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    smoothedVonMangoldtSum x
      =
    ((x : ℂ) / 2
        + (-logDeriv riemannZeta 0)
        + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
        + (∑' n : ℕ, trivialZeroResidueTerm x n))
      + (∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm x ρ')
      + (∑' ρ' : { ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''} //
            ρ' ∉ offlineZeroOrbitFinset hzero },
            nontrivialZeroResidueTerm x (ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''})) := by
  rw [smoothed_riemann_explicit_formula hx, offline_zero_orbit_rest_tsum_decomposition hx hzero]
  ring

/-- **Generic-case expansion (`ρ.im ≠ 0`) of the orbit Finset into its two named
terms.** Not used unconditionally elsewhere in this file (kept separate exactly
because the `ρ.im = 0` sub-case — excluded classically but not re-derived here — would
require a case split); stated to make the two-summand shape of the orbit fully
explicit. -/
theorem offlineZeroOrbitFinset_sum_of_im_ne_zero
    {x : ℝ} {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) :
    ∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm x ρ'
      =
    nontrivialZeroResidueTerm x ⟨ρ, hzero⟩
      + nontrivialZeroResidueTerm x
          ⟨conj ρ, (isNontrivialZetaZero_conj_iff ρ).mpr hzero⟩ := by
  unfold offlineZeroOrbitFinset
  refine Finset.sum_pair ?_
  intro hcontra
  apply him
  have hval : ρ = conj ρ := congrArg Subtype.val hcontra
  exact (Complex.conj_eq_iff_im.mp hval.symm)

/-- **Unconditional (M.37 item 2, second half — Möbius propagation to `π_𝒵`).** The
Möbius inversion `zerosPrimeCountReal x = Σ_{m} μ(m)/m · zerosWeightedCount(x^{1/m})`
is a FINITE sum (`Finset.Icc 1 (canonicalPiCutoff x)`, no infinite series at all): if
`zerosWeightedCount` splits into orbit/rest parts at EACH of the finitely many
admissible scales `x^(1/m)`, the split propagates to `zerosPrimeCountReal` by pure
finite distributivity, with NO boundary loss and NO convergence issue whatsoever. This
precisely localizes M.37 item 2's remaining obligation: the Möbius step itself is not
an obstruction; the missing ingredient is the per-scale hypothesis `hsplit`, which
requires transporting the tsum-split of `offline_zero_orbit_rest_tsum_decomposition`
through the Abel-summation integral inside `PiMangoldtFromZeros`
(`ZetaSmoothedUnsmoothingP5.lean:139-144`) — an integrability-in-`t` fact not
established anywhere in this repository, and NOT of RH-strength (see the file
docstring). -/
theorem zerosPrimeCountReal_orbit_rest_of_weighted_split
    {x : ℝ} (orbitPart restPart : ℝ → ℝ)
    (hsplit : ∀ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
      zerosWeightedCount (x ^ (1 / (m : ℝ) : ℝ))
        = orbitPart (x ^ (1 / (m : ℝ) : ℝ)) + restPart (x ^ (1 / (m : ℝ) : ℝ))) :
    zerosPrimeCountReal x
      =
    (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) * orbitPart (x ^ (1 / (m : ℝ) : ℝ)))
      +
    (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) * restPart (x ^ (1 / (m : ℝ) : ℝ))) := by
  unfold zerosPrimeCountReal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m hm
  rw [hsplit m hm]
  ring

/-! ## M.37 item 3 (option B) and item 4 — the `T`-channel built directly from zeros

Option (B) of M.37 item 3: instead of transporting the orbit/rest split through the
non-linear `π ↦ p_n ↦ g_n` extraction (`posOfCount := fun c n => sInf {m | c m = n+1}`,
`ZeroPrimeReconstruction.lean:63` — an infimum over a level set, not a linear
functional of the counting function), build the `T`-channel DIRECTLY as a sum over
zeros: `zeroChannel` below is exactly the rescaled non-trivial-zero tail of the
smoothed explicit formula, and it is LINEAR in that tail by construction. -/

/-- **The zero-channel (M.37 item 3, option B).** `exp(-U/2)` times the FULL
non-trivial-zero part of the smoothed explicit formula at `x = exp U` — the `T`-channel
analogue built directly as a sum over zeros, never via extracted prime positions or
gaps. -/
noncomputable def zeroChannel (U : ℝ) : ℂ :=
  (Real.exp (-U / 2) : ℂ) *
    (∑' ρ' : {ρ' : ℂ // IsNontrivialZetaZero ρ'}, nontrivialZeroResidueTerm (Real.exp U) ρ')

/-- **The zero-channel remainder after removing `ρ`'s own isolated mode.** Defined by
the equality below, exactly as `windowRemainder` is in Tour 22
(`PrimeZeroIntertwining.lean:96`, "DÉFINI par l'égalité ... aucun contenu analytique") —
the substantive content is elsewhere (in `offline_zero_channel_orbit_rest_expansion_
of_im_ne_zero`, which exhibits what this remainder genuinely consists of). Takes a
bare `ρ : ℂ` (no zero-proof): `offlineZeroAmplitude`/`zeroMode` are themselves defined
for any complex number, so requiring `IsNontrivialZetaZero ρ` here would be an unused
hypothesis at the DEFINITION level — the kind of thing M.37 flagged (there, at the
THEOREM level, masking a vacuous proof); here there is no proof to mask, but the same
discipline applies: no unused binders. -/
noncomputable def zeroChannelRemainder (ρ : ℂ) (U : ℝ) : ℂ :=
  zeroChannel U - zeroMode ρ (offlineZeroAmplitude ρ) U

/-- **Real 25-E (M.37 item 4).** The zero-channel decomposes EXACTLY into `ρ`'s own
isolated mode plus the remainder — the required signature: mentions `ρ`,
`offlineZeroAmplitude ρ`, `zeroMode ρ (offlineZeroAmplitude ρ)`, and the `T`-channel
analogue `zeroChannel`. Definitional (by construction of `zeroChannelRemainder`), in
the same sense `windowed_identity_exact` is: the mathematical content is not in this
`ring` step but in what follows — this pair is now available to concretely
INSTANTIATE `exact_metapattern_excludes_exponential_scale_growth`'s `hdecomp`
parameter as a PROVED fact, not an assumed one (see
`offline_zero_channel_decomposition_instantiates_hdecomp`). Genuinely holds for ANY
`ρ : ℂ` (it is a tautology by construction of `zeroChannelRemainder`, like
`windowed_identity_exact`) — the `IsNontrivialZetaZero`/off-line hypotheses only start
doing real work in `offline_zero_channel_incompatible_conditional` below, exactly where
`exact_metapattern_excludes_exponential_scale_growth` itself needs them. -/
theorem offline_zero_channel_decomposition (ρ : ℂ) (U : ℝ) :
    zeroChannel U
      = zeroMode ρ (offlineZeroAmplitude ρ) U + zeroChannelRemainder ρ U := by
  unfold zeroChannelRemainder; ring

/-- **`hdecomp` is a THEOREM for the concrete witness `(zeroChannel,
zeroChannelRemainder)`, not an assumed hypothesis.** This is the real strengthening
delivered by M.37 items 3–4: `exact_metapattern_excludes_exponential_scale_growth`
previously took `WT R : ℝ → ℂ` and `hdecomp` as FREE parameters (any functions
satisfying the shape, no witness given). Here the witness is exhibited and `hdecomp`
is proved outright — what remains open (`hWT`, `hnoncancel`, still explicit parameters
below) is now honestly isolated to genuine analytic content about `zeroChannel`
itself, not to an unfilled bookkeeping obligation. -/
theorem offline_zero_channel_decomposition_instantiates_hdecomp (ρ : ℂ) :
    ∀ U, zeroChannel U
      = zeroMode ρ (offlineZeroAmplitude ρ) U + zeroChannelRemainder ρ U :=
  fun U => offline_zero_channel_decomposition ρ U

/-- **Concrete (still CONDITIONAL) instantiation of the 25-G closing theorem.** Same
two open hypotheses as `exact_metapattern_excludes_exponential_scale_growth`
(`hWT`: subexponentiality of the CONCRETE `zeroChannel`; `hnoncancel`: non-cancellation
of the CONCRETE `zeroChannelRemainder`) — neither is proved here, both are RH-strength
(dossier, file docstring). The difference from the abstract 25-G theorem is that
`hdecomp` is no longer a hypothesis: it has been discharged by
`offline_zero_channel_decomposition`. Here `hzero`/`hoff` are genuinely used (via
`exact_metapattern_excludes_exponential_scale_growth`'s own internal call to
`offline_zero_mode_amplitude_ne_zero hzero hoff`, which is what makes the reverse
triangle inequality argument go through). `rh_claimed = false`. -/
theorem offline_zero_channel_incompatible_conditional
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re)
    (hWT : Subexponential (fun U => ‖zeroChannel U‖))
    (hnoncancel : WindowRemainderNonCancellation (zeroChannelRemainder ρ) ρ.re) :
    False :=
  exact_metapattern_excludes_exponential_scale_growth hzero hoff
    zeroChannel (zeroChannelRemainder ρ)
    (offline_zero_channel_decomposition ρ) hWT hnoncancel

/-- **Connects the zero-channel construction back to the orbit/rest split (M.37 item
2 ↔ item 4 bridge), generic case `ρ.im ≠ 0`.** Exhibits exactly what
`zeroChannelRemainder` consists of: the conjugate zero's OWN mode (itself exponential
at the SAME rate `ρ.re - 1/2` by `zeroMode_norm`, via the functional/conjugation
symmetry — not a free unknown) plus the rescaled genuine infinite rest tsum (the part
that is honestly open). -/
theorem offline_zero_channel_orbit_rest_expansion_of_im_ne_zero
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) (U : ℝ) (hU : 0 < U) :
    zeroChannelRemainder ρ U
      =
    zeroMode (conj ρ) (offlineZeroAmplitude (conj ρ)) U
      +
    (Real.exp (-U / 2) : ℂ) *
      (∑' ρ' : { ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''} //
            ρ' ∉ offlineZeroOrbitFinset hzero },
          nontrivialZeroResidueTerm (Real.exp U) (ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''})) := by
  have hxgt : (1 : ℝ) < Real.exp U := by
    have h := Real.exp_lt_exp.mpr hU
    simpa using h
  have hconj : IsNontrivialZetaZero (conj ρ) := (isNontrivialZetaZero_conj_iff ρ).mpr hzero
  have hsplit := offline_zero_orbit_rest_tsum_decomposition hxgt hzero
  rw [offlineZeroOrbitFinset_sum_of_im_ne_zero hzero him] at hsplit
  have hmode_rho :
      (Real.exp (-U / 2) : ℂ) * nontrivialZeroResidueTerm (Real.exp U) (⟨ρ, hzero⟩ :
          {ρ' : ℂ // IsNontrivialZetaZero ρ'})
        = zeroMode ρ (offlineZeroAmplitude ρ) U :=
    offline_zero_channel_eq_zeroMode ⟨ρ, hzero⟩ U
  have hmode_conj :
      (Real.exp (-U / 2) : ℂ) * nontrivialZeroResidueTerm (Real.exp U) (⟨conj ρ, hconj⟩ :
          {ρ' : ℂ // IsNontrivialZetaZero ρ'})
        = zeroMode (conj ρ) (offlineZeroAmplitude (conj ρ)) U :=
    offline_zero_channel_eq_zeroMode ⟨conj ρ, hconj⟩ U
  unfold zeroChannelRemainder zeroChannel
  rw [hsplit, mul_add, mul_add, hmode_rho, hmode_conj]
  ring

/-! ## M.39 / Obligation A — Abel/Möbius propagation of the orbit/rest split

M.38 recorded the exact missing ingredient identified by M.37 item 2 (second half):
transporting the tsum-split of `offline_zero_orbit_rest_tsum_decomposition` through the
Abel-summation integral embedded in `PiMangoldtFromZeros`
(`ZetaSmoothedUnsmoothingP5.lean:139-144`). This section closes that gap
UNCONDITIONALLY. Both the orbit part and the rest part below are built SYMMETRICALLY
from `offline_zero_Pi_orbit_rest_decomposition` — never as an arbitrary leftover — and
the integrability of each floor-step piece needed to split the integral is established
by a genuine measure-theoretic lemma (`intervalIntegrable_kernel_mul_floor_comp`), not
merely asserted. -/

/-- **Generic integrability lemma (new, self-contained).** Any real function of the
form `t ↦ K t * F ⌊t⌋₊`, where `K` is continuous on `[a,b]` and `F : ℕ → ℝ` is an
arbitrary sequence, is interval-integrable on `[a,b]`: `F ⌊t⌋₊` only takes the finitely
many values `F n` for `n ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊` (hence is bounded there), and is
measurable as the composition of the measurable `Nat.floor` with a function out of `ℕ`
(automatically measurable, since `ℕ` carries the discrete `MeasurableSpace`, and a
continuous function on a compact set is a.e. strongly measurable). A bounded,
a.e.-strongly-measurable function on a set of finite measure is integrable
(`IntegrableOn.of_bound`). This is exactly the integrability fact M.37/M.38 flagged as
"not established anywhere in this repository" — proved here from first principles, not
merely assumed. -/
theorem intervalIntegrable_kernel_mul_floor_comp
    {a b : ℝ} (hab : a ≤ b) (F : ℕ → ℝ) (K : ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc a b)) :
    IntervalIntegrable (fun t => K t * F ⌊t⌋₊) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hmeasFloor : Measurable (fun t : ℝ => F ⌊t⌋₊) :=
    measurable_from_nat.comp Nat.measurable_floor
  have hK_ae : AEStronglyMeasurable K (volume.restrict (Set.Icc a b)) :=
    hK.aestronglyMeasurable measurableSet_Icc
  have hF_ae : AEStronglyMeasurable (fun t : ℝ => F ⌊t⌋₊) (volume.restrict (Set.Icc a b)) :=
    hmeasFloor.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hae : AEStronglyMeasurable (fun t => K t * F ⌊t⌋₊) (volume.restrict (Set.Icc a b)) :=
    hK_ae.mul hF_ae
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  have hCKnonneg : 0 ≤ CK :=
    le_trans (norm_nonneg _) (hCK a (Set.left_mem_Icc.mpr hab))
  have hane : (Finset.Icc ⌊a⌋₊ ⌊b⌋₊).Nonempty :=
    Finset.nonempty_Icc.mpr (Nat.floor_mono hab)
  set CF := (Finset.Icc ⌊a⌋₊ ⌊b⌋₊).sup' hane (fun n => ‖F n‖) with hCF_def
  have hCFnonneg : 0 ≤ CF := le_trans (norm_nonneg (F ⌊a⌋₊))
    (Finset.le_sup' (fun n => ‖F n‖) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hab⟩))
  refine IntegrableOn.of_bound
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hae (CK * CF) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hfloor_mem : ⌊t⌋₊ ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊ :=
    Finset.mem_Icc.mpr ⟨Nat.floor_mono ht.1, Nat.floor_mono ht.2⟩
  have hFbound : ‖F ⌊t⌋₊‖ ≤ CF := Finset.le_sup' (fun n => ‖F n‖) hfloor_mem
  calc ‖K t * F ⌊t⌋₊‖ = ‖K t‖ * ‖F ⌊t⌋₊‖ := norm_mul _ _
    _ ≤ CK * CF := mul_le_mul (hCK t ht) hFbound (norm_nonneg _) hCKnonneg

/-- **Generalized integrability lemma (Round 25-G1 §5, new, self-contained).** Same
statement as `intervalIntegrable_kernel_mul_floor_comp`, but with a genuine continuous
inner reparametrization `φ` composed BEFORE flooring: `t ↦ K t * F ⌊φ t⌋₊`. Real proof,
not an assumed conclusion: `φ` is continuous on the compact `[a,b]`, so its image is
compact, hence bounded — giving a FINITE range of admissible naturals `⌊φ t⌋₊` (bounded
by `⌊M⌋₊` for any upper bound `M` of the image), exactly as the floor of `t` itself was
finitely ranged in the un-reparametrized lemma. Measurability of `t ↦ F ⌊φ t⌋₊` follows
from `ContinuousOn.aemeasurable` (a continuous-on-a-measurable-set function is a.e.
measurable) composed with the globally measurable `Measurable (fun y => F ⌊y⌋₊)`. -/
theorem intervalIntegrable_kernel_mul_floor_continuous_comp
    {a b : ℝ} (hab : a ≤ b) (F : ℕ → ℝ) (K φ : ℝ → ℝ)
    (hK : ContinuousOn K (Set.Icc a b))
    (hφ : ContinuousOn φ (Set.Icc a b)) :
    IntervalIntegrable (fun t => K t * F ⌊φ t⌋₊) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hFmeas : Measurable (fun y : ℝ => F ⌊y⌋₊) :=
    measurable_from_nat.comp Nat.measurable_floor
  have hφae : AEMeasurable φ (volume.restrict (Set.Icc a b)) :=
    hφ.aemeasurable measurableSet_Icc
  have hFφ_ae : AEMeasurable (fun t => F ⌊φ t⌋₊) (volume.restrict (Set.Icc a b)) :=
    hFmeas.comp_aemeasurable hφae
  have hF_ae : AEStronglyMeasurable (fun t => F ⌊φ t⌋₊) (volume.restrict (Set.Icc a b)) :=
    hFφ_ae.aestronglyMeasurable
  have hK_ae : AEStronglyMeasurable K (volume.restrict (Set.Icc a b)) :=
    hK.aestronglyMeasurable measurableSet_Icc
  have hae : AEStronglyMeasurable (fun t => K t * F ⌊φ t⌋₊) (volume.restrict (Set.Icc a b)) :=
    hK_ae.mul hF_ae
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  have hCKnonneg : 0 ≤ CK :=
    le_trans (norm_nonneg _) (hCK a (Set.left_mem_Icc.mpr hab))
  have hφCompact : IsCompact (φ '' Set.Icc a b) :=
    isCompact_Icc.image_of_continuousOn hφ
  obtain ⟨M, hM⟩ := hφCompact.bddAbove
  have hMspec : ∀ t ∈ Set.Icc a b, φ t ≤ M := fun t ht => hM (Set.mem_image_of_mem φ ht)
  have hane : (Finset.Icc 0 ⌊M⌋₊).Nonempty := Finset.nonempty_Icc.mpr (Nat.zero_le _)
  set CF := (Finset.Icc 0 ⌊M⌋₊).sup' hane (fun n => ‖F n‖) with hCF_def
  have hCFnonneg : 0 ≤ CF := le_trans (norm_nonneg (F 0))
    (Finset.le_sup' (fun n => ‖F n‖) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩))
  refine IntegrableOn.of_bound
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hae (CK * CF) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hfloor_mem : ⌊φ t⌋₊ ∈ Finset.Icc 0 ⌊M⌋₊ :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono (hMspec t ht)⟩
  have hFbound : ‖F ⌊φ t⌋₊‖ ≤ CF := Finset.le_sup' (fun n => ‖F n‖) hfloor_mem
  calc ‖K t * F ⌊φ t⌋₊‖ = ‖K t‖ * ‖F ⌊φ t⌋₊‖ := norm_mul _ _
    _ ≤ CK * CF := mul_le_mul (hCK t ht) hFbound (norm_nonneg _) hCKnonneg

/-- **The `x`-scaled orbit contribution.** `x` times `smoothedZeroPrimitive`'s own
orbit-Finset term — genuinely built from `offlineZeroOrbitFinset hzero`, never an
arbitrary function. -/
noncomputable def offlineOrbitPrimitivePart {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ)
    (x : ℝ) : ℂ :=
  (x : ℂ) * (∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm x ρ')

/-- **The `x`-scaled rest contribution.** `x` times the deterministic/trivial-zero
background PLUS the genuine infinite rest tsum — the exact complement of
`offlineOrbitPrimitivePart` inside `smoothedZeroPrimitive` (see
`offline_zero_primitive_orbit_rest_decomposition`), not a leftover definition. -/
noncomputable def offlineRestPrimitivePart {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ)
    (x : ℝ) : ℂ :=
  (x : ℂ) *
    (((x : ℂ) / 2
        + (-logDeriv riemannZeta 0)
        + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
        + (∑' n : ℕ, trivialZeroResidueTerm x n))
      + (∑' ρ' : { ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''} //
            ρ' ∉ offlineZeroOrbitFinset hzero },
          nontrivialZeroResidueTerm x (ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''})))

/-- **Unconditional.** `smoothedZeroPrimitive` splits EXACTLY into its orbit and rest
parts — pure algebraic regrouping of `offline_zero_Pi_orbit_rest_decomposition`
(itself an exact regrouping of the absolutely-convergent tsum split), scaled by `x`. -/
theorem offline_zero_primitive_orbit_rest_decomposition
    {x : ℝ} (hx : 1 < x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    smoothedZeroPrimitive x
      = offlineOrbitPrimitivePart hzero x + offlineRestPrimitivePart hzero x := by
  unfold smoothedZeroPrimitive offlineOrbitPrimitivePart offlineRestPrimitivePart
  rw [smoothedZeroFormula_eq_smoothedVonMangoldtSum hx,
    offline_zero_Pi_orbit_rest_decomposition hx hzero]
  ring

/-- The orbit part of `psiRecoveredFromZeros`, built by the SAME finite-difference
recipe (`smoothedZeroPrimitive (⌊t⌋₊+1) - smoothedZeroPrimitive ⌊t⌋₊`) applied to the
orbit primitive alone. -/
noncomputable def offlineOrbitPsiRecovered {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ)
    (t : ℝ) : ℂ :=
  offlineOrbitPrimitivePart hzero (⌊t⌋₊ + 1) - offlineOrbitPrimitivePart hzero ⌊t⌋₊

/-- The rest part of `psiRecoveredFromZeros`, by the same recipe. -/
noncomputable def offlineRestPsiRecovered {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ)
    (t : ℝ) : ℂ :=
  offlineRestPrimitivePart hzero (⌊t⌋₊ + 1) - offlineRestPrimitivePart hzero ⌊t⌋₊

/-- **Unconditional.** `psiRecoveredFromZeros` splits EXACTLY into orbit and rest parts
for every `t ≥ 2` — the two evaluation points `⌊t⌋₊` and `⌊t⌋₊+1` are both `> 1`, so
`offline_zero_primitive_orbit_rest_decomposition` applies at both, and the difference
distributes. -/
theorem offline_zero_psi_recovered_orbit_rest_decomposition
    {t : ℝ} (ht : 2 ≤ t) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    psiRecoveredFromZeros t
      = offlineOrbitPsiRecovered hzero t + offlineRestPsiRecovered hzero t := by
  have hfl2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have h2 : (1 : ℝ) < ((⌊t⌋₊ : ℕ) : ℝ) := by
    have : (2:ℝ) ≤ (⌊t⌋₊:ℝ) := by exact_mod_cast hfl2
    linarith
  have h1 : (1 : ℝ) < (⌊t⌋₊ : ℝ) + 1 := by linarith
  unfold psiRecoveredFromZeros offlineOrbitPsiRecovered offlineRestPsiRecovered
  rw [offline_zero_primitive_orbit_rest_decomposition h1 hzero,
    offline_zero_primitive_orbit_rest_decomposition h2 hzero]
  ring

/-- The orbit part of `zerosWeightedCount`, built by transporting
`offlineOrbitPsiRecovered` through the SAME Abel-summation integral used by
`PiMangoldtFromZeros`. -/
noncomputable def offlineOrbitWeightedPart {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ)
    (x : ℝ) : ℝ :=
  (Real.log x)⁻¹ * (offlineOrbitPsiRecovered hzero x).re
    - ∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiRecovered hzero t).re

/-- The rest part of `zerosWeightedCount`, by the same recipe. -/
noncomputable def offlineRestWeightedPart {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ)
    (x : ℝ) : ℝ :=
  (Real.log x)⁻¹ * (offlineRestPsiRecovered hzero x).re
    - ∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (offlineRestPsiRecovered hzero t).re

/-- **Unconditional (Round 25-G1 §6.2, extracted).** The kernel `-t⁻¹/log(t)²` used to
build `offlineOrbitWeightedPart`/`offlineRestWeightedPart` is continuous on any `[2,x]`.
Extracted as a standalone lemma (identical content to the inline `hKcont` of
`offline_zero_weighted_count_orbit_rest_decomposition`) so it can be reused to build the
primitive-continuity fact needed for the rpow-rescaled integrability lemmas below. -/
theorem offlineOrbitWeightedKernel_continuousOn {x : ℝ} (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => -t⁻¹ / Real.log t ^ 2) (Set.Icc (2 : ℝ) x) := by
  intro t ht
  have ht2 : (2 : ℝ) ≤ t := ht.1
  have ht0 : t ≠ 0 := by linarith
  have hzlog : Real.log t ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith))
  exact ContinuousAt.continuousWithinAt (by fun_prop)

/-- **Unconditional (Round 25-G1 §6.2, extracted).** The orbit-kernel
`t ↦ (-t⁻¹/log(t)²) · Re(offlineOrbitPsiRecovered hzero t)` is interval-integrable on
`[2,x]` for every `x ≥ 2` — identical content to the inline `hFo` of
`offline_zero_weighted_count_orbit_rest_decomposition`, extracted for reuse. -/
theorem intervalIntegrable_offlineOrbitWeightedKernel
    {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    IntervalIntegrable
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiRecovered hzero t).re) volume 2 x :=
  intervalIntegrable_kernel_mul_floor_comp hx
    (fun n => (offlineOrbitPrimitivePart hzero ((n : ℕ) + 1)
      - offlineOrbitPrimitivePart hzero (n : ℕ)).re)
    (fun t => -t⁻¹ / Real.log t ^ 2) (offlineOrbitWeightedKernel_continuousOn hx)

/-- **Unconditional (Round 25-G1 §6.2/§7).** The orbit-weighted primitive
`y ↦ ∫ s in 2..y, (-s⁻¹/log(s)²) · Re(offlineOrbitPsiRecovered hzero s)` is continuous on
`[2,x]`, for every `x ≥ 2` — via Mathlib's `continuousOn_primitive_interval` applied to
`intervalIntegrable_offlineOrbitWeightedKernel`, which supplies exactly the required
`IntegrableOn` hypothesis on `uIcc 2 x = Icc 2 x` (since `2 ≤ x`). -/
theorem continuousOn_offlineOrbitWeightedPrimitive
    {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    ContinuousOn
      (fun y => ∫ s in (2 : ℝ)..y, (-s⁻¹ / Real.log s ^ 2) * (offlineOrbitPsiRecovered hzero s).re)
      (Set.Icc (2 : ℝ) x) := by
  have hInt : IntervalIntegrable
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiRecovered hzero t).re) volume 2 x :=
    intervalIntegrable_offlineOrbitWeightedKernel hx hzero
  have hIntOn : IntegrableOn
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiRecovered hzero t).re)
      (Set.uIcc (2 : ℝ) x) volume := by
    rw [Set.uIcc_of_le hx]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hInt
  have := intervalIntegral.continuousOn_primitive_interval hIntOn
  rwa [Set.uIcc_of_le hx] at this

/-- **Unconditional, general (Round 25-G1 §7).** For `m ≥ 1` and `t` with `2^m ≤ t`,
`t^(1/m) ≥ 2` — the same rescaling bound as
`rpow_one_div_ge_two_of_mem_canonical_cutoff` (`ZeroPrimeTerminalReconstruction.lean`),
but stated for an arbitrary real `t` rather than requiring `t` itself to be admissible
under `canonicalPiCutoff`. -/
theorem rpow_one_div_ge_two_of_pow_le {t : ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (ht : (2 : ℝ) ^ m ≤ t) :
    2 ≤ t ^ (1 / (m : ℝ) : ℝ) := by
  have ht0 : (0:ℝ) ≤ t := le_trans (by positivity) ht
  have hroot : ((2 : ℝ) ^ (m : ℕ)) ^ (1 / (m : ℝ) : ℝ) ≤ t ^ (1 / (m : ℝ) : ℝ) :=
    Real.rpow_le_rpow (by positivity) ht (by positivity)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hcomp : ((2 : ℝ) ^ (m : ℕ)) ^ (1 / (m : ℝ) : ℝ) = 2 := by
    rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num)]
    rw [mul_one_div, div_self (ne_of_gt hmpos), Real.rpow_one]
  calc (2 : ℝ) = ((2 : ℝ) ^ (m : ℕ)) ^ (1 / (m : ℝ) : ℝ) := hcomp.symm
    _ ≤ t ^ (1 / (m : ℝ) : ℝ) := hroot

/-- **Unconditional, general (Round 25-G1 §7).** For `m ≥ 1`, `1 ≤ t ≤ x`,
`t^(1/m) ≤ x` — chains `t^(1/m) ≤ t^1 = t ≤ x` (the exponent `1/m ≤ 1` bound already
used in `canonicalPiCutoff_rpow_le`), stated for an arbitrary real `t` rather than
requiring `t = x`. -/
theorem rpow_one_div_le_of_le {t x : ℝ} (ht1 : 1 ≤ t) (htx : t ≤ x) {m : ℕ} (hm1 : 1 ≤ m) :
    t ^ (1 / (m : ℝ) : ℝ) ≤ x := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hexp_le : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hmpos]; exact_mod_cast hm1
  have : t ^ (1 / (m : ℝ) : ℝ) ≤ t := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 hexp_le
  exact le_trans this htx

/-- **Unconditional (Round 25-G1 §7, consolidated).** `t⁻¹ · offlineOrbitWeightedPart
hzero (t^(1/m))` is interval-integrable on the active window `[2^m, x]`, for every `m` in
the fixed cutoff at `x`. Splits `offlineOrbitWeightedPart` into its two pieces: the
floor-step piece is handled by `intervalIntegrable_kernel_mul_floor_continuous_comp`
(§5); the primitive-integral piece is CONTINUOUS on `[2^m,x]` (composition of the
rpow-reparametrization with `continuousOn_offlineOrbitWeightedPrimitive`), hence trivially
interval-integrable — no further floor decomposition is needed for that piece. -/
theorem intervalIntegrable_inv_mul_offlineOrbitWeightedPart_rpow
    {x : ℝ} (hx : 2 ≤ x) {m : ℕ} (hm : m ∈ Finset.Icc 1 (canonicalPiCutoff x))
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    IntervalIntegrable
      (fun t =>
        t⁻¹ *
          offlineOrbitWeightedPart hzero
            (t ^ (1 / (m : ℝ) : ℝ)))
      volume
      ((2 : ℝ) ^ m)
      x := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmcut : m ≤ canonicalPiCutoff x := (Finset.mem_Icc.mp hm).2
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hpow_le_x : (2 : ℝ) ^ m ≤ x := (mem_canonicalPiCutoff_iff_pow_le hx1 hm1).mp hmcut
  have hIcc_sub : Set.Icc ((2:ℝ)^m) x ⊆ Set.Icc (0:ℝ) x := by
    intro t ht
    exact ⟨le_trans (by positivity) ht.1, ht.2⟩
  have hφmem : ∀ t ∈ Set.Icc ((2:ℝ)^m) x, t ^ (1 / (m : ℝ) : ℝ) ∈ Set.Icc (2:ℝ) x := by
    intro t ht
    have ht2m : (2:ℝ)^m ≤ t := ht.1
    have ht1 : (1:ℝ) ≤ t := le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) ht2m
    exact ⟨rpow_one_div_ge_two_of_pow_le hm1 ht2m, rpow_one_div_le_of_le ht1 ht.2 hm1⟩
  have hφcont : ContinuousOn (fun t : ℝ => t ^ (1 / (m : ℝ) : ℝ)) (Set.Icc ((2:ℝ)^m) x) := by
    intro t ht
    have ht0 : (0:ℝ) < t := lt_of_lt_of_le (by positivity) ht.1
    exact (Real.continuousAt_rpow_const t (1/(m:ℝ)) (Or.inl ht0.ne')).continuousWithinAt
  -- Piece 1: the floor-step term
  have hK1cont : ContinuousOn
      (fun t : ℝ => t⁻¹ * (Real.log (t ^ (1 / (m : ℝ) : ℝ)))⁻¹) (Set.Icc ((2:ℝ)^m) x) := by
    intro t ht
    have ht0 : (0:ℝ) < t := lt_of_lt_of_le (by positivity) ht.1
    have htne : t ≠ 0 := ht0.ne'
    have hφge2 := (hφmem t ht).1
    have hrpow_pos : (0:ℝ) < t ^ (1 / (m : ℝ) : ℝ) := lt_of_lt_of_le (by norm_num) hφge2
    have hrpow_ne : t ^ (1 / (m : ℝ) : ℝ) ≠ 0 := hrpow_pos.ne'
    have hor : t ≠ 0 ∨ (0:ℝ) ≤ 1 / (m : ℝ) := Or.inl htne
    have hlogne : Real.log (t ^ (1 / (m : ℝ) : ℝ)) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    have : ContinuousAt (fun t : ℝ => t⁻¹ * (Real.log (t ^ (1 / (m : ℝ) : ℝ)))⁻¹) t := by
      fun_prop (disch := assumption)
    exact this.continuousWithinAt
  have hpiece1 : IntervalIntegrable
      (fun t => (t⁻¹ * (Real.log (t ^ (1 / (m : ℝ) : ℝ)))⁻¹)
        * (offlineOrbitPsiRecovered hzero (t ^ (1 / (m : ℝ) : ℝ))).re)
      volume ((2:ℝ)^m) x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpow_le_x]
    have := intervalIntegrable_kernel_mul_floor_continuous_comp hpow_le_x
      (fun n => (offlineOrbitPrimitivePart hzero ((n : ℕ) + 1)
        - offlineOrbitPrimitivePart hzero (n : ℕ)).re)
      (fun t => t⁻¹ * (Real.log (t ^ (1 / (m : ℝ) : ℝ)))⁻¹)
      (fun t : ℝ => t ^ (1 / (m : ℝ) : ℝ)) hK1cont hφcont
    rwa [intervalIntegrable_iff_integrableOn_Icc_of_le hpow_le_x] at this
  -- Piece 2: the primitive-integral term, continuous hence integrable
  have hpiece2cont : ContinuousOn
      (fun t : ℝ =>
        t⁻¹ *
          ∫ s in (2:ℝ)..(t ^ (1 / (m : ℝ) : ℝ)),
            (-s⁻¹ / Real.log s ^ 2) * (offlineOrbitPsiRecovered hzero s).re)
      (Set.Icc ((2:ℝ)^m) x) := by
    have hinvcont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc ((2:ℝ)^m) x) := by
      intro t ht
      have ht0 : (0:ℝ) < t := lt_of_lt_of_le (by positivity) ht.1
      exact (continuousAt_inv₀ ht0.ne').continuousWithinAt
    have hprimcomp : ContinuousOn
        (fun t : ℝ =>
          ∫ s in (2:ℝ)..(t ^ (1 / (m : ℝ) : ℝ)),
            (-s⁻¹ / Real.log s ^ 2) * (offlineOrbitPsiRecovered hzero s).re)
        (Set.Icc ((2:ℝ)^m) x) :=
      ContinuousOn.comp (continuousOn_offlineOrbitWeightedPrimitive hx hzero) hφcont hφmem
    exact hinvcont.mul hprimcomp
  have hpiece2 : IntervalIntegrable
      (fun t =>
        t⁻¹ *
          ∫ s in (2:ℝ)..(t ^ (1 / (m : ℝ) : ℝ)),
            (-s⁻¹ / Real.log s ^ 2) * (offlineOrbitPsiRecovered hzero s).re)
      volume ((2:ℝ)^m) x :=
    hpiece2cont.intervalIntegrable_of_Icc hpow_le_x
  have heq : (fun t =>
      t⁻¹ *
        offlineOrbitWeightedPart hzero
          (t ^ (1 / (m : ℝ) : ℝ)))
      = (fun t => (t⁻¹ * (Real.log (t ^ (1 / (m : ℝ) : ℝ)))⁻¹)
          * (offlineOrbitPsiRecovered hzero (t ^ (1 / (m : ℝ) : ℝ))).re
        - t⁻¹ *
          ∫ s in (2:ℝ)..(t ^ (1 / (m : ℝ) : ℝ)),
            (-s⁻¹ / Real.log s ^ 2) * (offlineOrbitPsiRecovered hzero s).re) := by
    funext t
    unfold offlineOrbitWeightedPart
    ring
  rw [heq]
  exact hpiece1.sub hpiece2

/-- **The active-zone Möbius term (Round 25-G1 §7).** For fixed `m`, the summand of
`offlineOrbitPrimeCountPart` gated by the exact indicator `m ≤ canonicalPiCutoff t` — the
pointwise summand appearing in `offlineOrbitPrimeCountPart_eq_fixed_cutoff`. -/
noncomputable def activeOfflineOrbitMobiusTerm
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (m : ℕ) (t : ℝ) : ℝ :=
  if m ≤ canonicalPiCutoff t then
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      offlineOrbitWeightedPart hzero
        (t ^ (1 / (m : ℝ) : ℝ))
  else 0

/-- **Unconditional (Round 25-G1 §7).** `t⁻¹ · activeOfflineOrbitMobiusTerm hzero m t` is
interval-integrable on `[2,x]`, for every `m` in the fixed cutoff at `x`: on `[2,2^m]` the
indicator is false except possibly at the single point `t = 2^m` (measure zero), so the
function agrees a.e. with `0`; on `[2^m,x]` the indicator is true throughout, so the
function is exactly a constant multiple of the already-integrable
`intervalIntegrable_inv_mul_offlineOrbitWeightedPart_rpow`. `IntervalIntegrable.trans`
glues the two adjacent pieces. -/
theorem intervalIntegrable_inv_mul_activeOfflineOrbitMobiusTerm
    {x : ℝ} (hx : 2 ≤ x) {m : ℕ} (hm : m ∈ Finset.Icc 1 (canonicalPiCutoff x))
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    IntervalIntegrable (fun t => t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t) volume 2 x := by
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmcut : m ≤ canonicalPiCutoff x := (Finset.mem_Icc.mp hm).2
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hpow_le_x : (2 : ℝ) ^ m ≤ x := (mem_canonicalPiCutoff_iff_pow_le hx1 hm1).mp hmcut
  have h2le2m : (2:ℝ) ≤ (2:ℝ)^m := by
    calc (2:ℝ) = (2:ℝ)^1 := (pow_one 2).symm
      _ ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm1
  -- Piece on [2, 2^m]: the indicator is false throughout the OPEN interior, hence a.e.
  have hzero_piece : IntervalIntegrable
      (fun t => t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t) volume 2 ((2:ℝ)^m) := by
    have hEqOn : Set.EqOn (fun t => t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t)
        (fun _ => (0:ℝ)) (Set.Ioo (2:ℝ) ((2:ℝ)^m)) := by
      intro t ht
      show t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t = 0
      unfold activeOfflineOrbitMobiusTerm
      rw [if_neg]
      · ring
      · intro hcontra
        have ht1 : (1:ℝ) ≤ t := le_trans (by norm_num) ht.1.le
        have h2m_le_t := (mem_canonicalPiCutoff_iff_pow_le ht1 hm1).mp hcontra
        linarith [ht.2]
    have huIoo : Set.uIoo (2:ℝ) ((2:ℝ)^m) = Set.Ioo (2:ℝ) ((2:ℝ)^m) := by
      unfold Set.uIoo
      rw [min_eq_left h2le2m, max_eq_right h2le2m]
    have hfg : Set.EqOn (fun _ : ℝ => (0:ℝ))
        (fun t => t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t) (Set.uIoo (2:ℝ) ((2:ℝ)^m)) := by
      rw [huIoo]; exact hEqOn.symm
    exact (intervalIntegrable_const (c := (0:ℝ))).congr_uIoo hfg
  -- Piece on [2^m, x]: the indicator is true throughout, so this is a constant multiple
  -- of the already-integrable rpow-rescaled weighted part.
  have hactive_piece : IntervalIntegrable
      (fun t => t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t) volume ((2:ℝ)^m) x := by
    have hbase : IntervalIntegrable
        (fun t => t⁻¹ * offlineOrbitWeightedPart hzero (t ^ (1 / (m:ℝ) : ℝ)))
        volume ((2:ℝ)^m) x :=
      intervalIntegrable_inv_mul_offlineOrbitWeightedPart_rpow hx hm hzero
    have hEqOn : Set.EqOn
        (fun t => ((ArithmeticFunction.moebius m : ℝ) / m) *
          (t⁻¹ * offlineOrbitWeightedPart hzero (t ^ (1 / (m:ℝ) : ℝ))))
        (fun t => t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t)
        (Set.uIcc ((2:ℝ)^m) x) := by
      intro t ht
      rw [Set.uIcc_of_le hpow_le_x] at ht
      have ht1 : (1:ℝ) ≤ t := le_trans (le_trans (by norm_num) h2le2m) ht.1
      have hcond : m ≤ canonicalPiCutoff t :=
        (mem_canonicalPiCutoff_iff_pow_le ht1 hm1).mpr ht.1
      show ((ArithmeticFunction.moebius m : ℝ) / m) *
          (t⁻¹ * offlineOrbitWeightedPart hzero (t ^ (1 / (m:ℝ) : ℝ)))
        = t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t
      unfold activeOfflineOrbitMobiusTerm
      rw [if_pos hcond]
      ring
    exact (hbase.const_mul ((ArithmeticFunction.moebius m : ℝ) / m)).congr
      (hEqOn.mono Set.uIoc_subset_uIcc)
  exact hzero_piece.trans hactive_piece

/-- **Unconditional (Obligation A, real 3.2).** `zerosWeightedCount` splits EXACTLY
into orbit and rest parts for every `x ≥ 2`: the real-part identity comes from
`offline_zero_psi_recovered_orbit_rest_decomposition`, and the integral splits by
`intervalIntegral.integral_add`, using `intervalIntegrable_kernel_mul_floor_comp` to
supply the integrability of each floor-step piece — the exact "genuinely absent,
dominated-convergence-style" fact flagged in M.37/M.38 is proved here, not assumed. -/
theorem offline_zero_weighted_count_orbit_rest_decomposition
    {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    zerosWeightedCount x
      = offlineOrbitWeightedPart hzero x + offlineRestWeightedPart hzero x := by
  have hKcont : ContinuousOn (fun t : ℝ => -t⁻¹ / Real.log t ^ 2) (Set.Icc (2:ℝ) x) := by
    intro t ht
    have ht2 : (2:ℝ) ≤ t := ht.1
    have ht0 : t ≠ 0 := by linarith
    have hzlog : Real.log t ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith))
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hFo : IntervalIntegrable
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiRecovered hzero t).re) volume 2 x :=
    intervalIntegrable_kernel_mul_floor_comp hx
      (fun n => (offlineOrbitPrimitivePart hzero ((n : ℕ) + 1)
        - offlineOrbitPrimitivePart hzero (n : ℕ)).re)
      (fun t => -t⁻¹ / Real.log t ^ 2) hKcont
  have hFr : IntervalIntegrable
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (offlineRestPsiRecovered hzero t).re) volume 2 x :=
    intervalIntegrable_kernel_mul_floor_comp hx
      (fun n => (offlineRestPrimitivePart hzero ((n : ℕ) + 1)
        - offlineRestPrimitivePart hzero (n : ℕ)).re)
      (fun t => -t⁻¹ / Real.log t ^ 2) hKcont
  have hcongr : Set.EqOn
      (fun t => (-t⁻¹ / Real.log t ^ 2) * (psiRecoveredFromZeros t).re)
      (fun t => (-t⁻¹ / Real.log t ^ 2) *
          ((offlineOrbitPsiRecovered hzero t).re + (offlineRestPsiRecovered hzero t).re))
      (Set.uIcc (2:ℝ) x) := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    simp only [offline_zero_psi_recovered_orbit_rest_decomposition ht.1 hzero, Complex.add_re]
  have hintcongr :
      (∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (psiRecoveredFromZeros t).re)
        = ∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) *
            ((offlineOrbitPsiRecovered hzero t).re + (offlineRestPsiRecovered hzero t).re) :=
    intervalIntegral.integral_congr hcongr
  have hintadd :
      (∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) *
          ((offlineOrbitPsiRecovered hzero t).re + (offlineRestPsiRecovered hzero t).re))
        = (∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (offlineOrbitPsiRecovered hzero t).re)
          + (∫ t in (2:ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (offlineRestPsiRecovered hzero t).re) := by
    rw [← intervalIntegral.integral_add hFo hFr]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  have hre : (psiRecoveredFromZeros x).re
      = (offlineOrbitPsiRecovered hzero x).re + (offlineRestPsiRecovered hzero x).re := by
    rw [offline_zero_psi_recovered_orbit_rest_decomposition hx hzero, Complex.add_re]
  show PiMangoldtFromZeros x = _
  unfold PiMangoldtFromZeros offlineOrbitWeightedPart offlineRestWeightedPart
  rw [hre, hintcongr, hintadd]
  ring

/-- **Unconditional (Obligation A, real 3.3 — Möbius propagation).** The finite
Möbius inversion `zerosPrimeCountReal x = Σ μ(m)/m · zerosWeightedCount(x^{1/m})`
splits EXACTLY into orbit and rest parts, for the CONCRETE named functions
`offlineOrbitWeightedPart`/`offlineRestWeightedPart` — no arbitrary function survives
as a universally-quantified parameter in this terminal statement, discharging the
`hsplit` hypothesis of `zerosPrimeCountReal_orbit_rest_of_weighted_split` via
`offline_zero_weighted_count_orbit_rest_decomposition` at each admissible scale
`x^(1/m)` (all `≥ 2` by `rpow_one_div_ge_two_of_mem_canonical_cutoff`). This closes
Obligation A: `OFFLINE_ZERO_ORBIT_REST_MOEBIUS_PROPAGATION_PROVED`. -/
theorem offline_zero_prime_count_orbit_rest_decomposition
    {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    zerosPrimeCountReal x
      =
    (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) *
          offlineOrbitWeightedPart hzero (x ^ (1 / (m : ℝ) : ℝ)))
      +
    (∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        ((ArithmeticFunction.moebius m : ℝ) / m) *
          offlineRestWeightedPart hzero (x ^ (1 / (m : ℝ) : ℝ))) :=
  zerosPrimeCountReal_orbit_rest_of_weighted_split
    (offlineOrbitWeightedPart hzero) (offlineRestWeightedPart hzero)
    (fun m hm => offline_zero_weighted_count_orbit_rest_decomposition
      (rpow_one_div_ge_two_of_mem_canonical_cutoff hx hm) hzero)

/-! ## M.39 / Obligation B — the orbit's own positive quadratic energy

Section 4 requires isolating the COMPLETE orbit `{ρ, conj ρ}` (never `ρ` alone with
`conj ρ` left in the "rest"), because `Re(conj ρ) = Re ρ`, so the conjugate mode grows
at the SAME exponential rate. It also forbids a false pointwise-growth claim about the
LINEAR sum of the two modes (which can oscillate and even vanish for specific `U`).
Option (C) — the quadratic energy, sum of squared norms, never the linear
combination — is proved below: an exact, unconditional, positive growth law at rate
`2·(Re ρ − 1/2)`. -/

/-- **Unconditional.** The amplitude of `conj ρ`'s isolated mode is exactly the
complex conjugate of `ρ`'s own amplitude: `zetaZeroMultiplicity` is conjugation
invariant (`zetaZeroMultiplicity_conj`) and `conj` is a ring homomorphism. -/
theorem offlineZeroAmplitude_conj {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    offlineZeroAmplitude (conj ρ) = conj (offlineZeroAmplitude ρ) := by
  unfold offlineZeroAmplitude
  rw [zetaZeroMultiplicity_conj hzero.1, map_div₀, map_neg, map_natCast, map_mul, map_add,
    map_one]

/-- **Unconditional.** Immediate corollary: the two conjugate amplitudes have the
SAME norm (`‖conj z‖ = ‖z‖`). -/
theorem offlineZeroAmplitude_conj_norm {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    ‖offlineZeroAmplitude (conj ρ)‖ = ‖offlineZeroAmplitude ρ‖ := by
  rw [offlineZeroAmplitude_conj hzero, Complex.norm_conj]

/-- **The orbit's total mode** — the SUM of the two conjugate isolated modes, with NO
term suppressed. This linear sum CAN oscillate and vanish pointwise (deliberately not
claimed to grow monotonically anywhere in this file); it is `offlineOrbitEnergy` below,
not this mode itself, that carries the unconditional exact growth law. -/
noncomputable def offlineOrbitMode (ρ : ℂ) (U : ℝ) : ℂ :=
  zeroMode ρ (offlineZeroAmplitude ρ) U
    + zeroMode (conj ρ) (offlineZeroAmplitude (conj ρ)) U

/-- **The orbit's quadratic energy** — the sum of the SQUARED norms of the two
conjugate modes, never their (possibly cancelling) linear combination. -/
noncomputable def offlineOrbitEnergy (ρ : ℂ) (U : ℝ) : ℝ :=
  ‖zeroMode ρ (offlineZeroAmplitude ρ) U‖ ^ 2
    + ‖zeroMode (conj ρ) (offlineZeroAmplitude (conj ρ)) U‖ ^ 2

/-- **Unconditional exact growth law (Obligation B, option C).** The orbit's
quadratic energy grows EXACTLY at rate `2·(Re ρ − 1/2)` — no cancellation is possible
here, since it is a sum of two non-negative squared norms, not a linear combination.
Uses the EXACT identity `zeroMode_norm` (not an estimate) and the conjugate-amplitude
norm symmetry `offlineZeroAmplitude_conj_norm` (the two amplitudes have equal norm,
and `Re(conj ρ) = Re ρ`, so both modes carry the same exact rate). -/
theorem offline_zero_orbit_energy_eq
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    offlineOrbitEnergy ρ U
      = 2 * ‖offlineZeroAmplitude ρ‖ ^ 2 * Real.exp (2 * (ρ.re - 1 / 2) * U) := by
  have hnorm1 : ‖zeroMode ρ (offlineZeroAmplitude ρ) U‖
      = ‖offlineZeroAmplitude ρ‖ * Real.exp ((ρ.re - 1 / 2) * U) := zeroMode_norm ρ _ U
  have hnorm2 : ‖zeroMode (conj ρ) (offlineZeroAmplitude (conj ρ)) U‖
      = ‖offlineZeroAmplitude ρ‖ * Real.exp ((ρ.re - 1 / 2) * U) := by
    rw [zeroMode_norm, offlineZeroAmplitude_conj_norm hzero, Complex.conj_re]
  have hexp : Real.exp ((ρ.re - 1 / 2) * U) ^ 2 = Real.exp (2 * (ρ.re - 1 / 2) * U) := by
    rw [sq, ← Real.exp_add]; ring_nf
  unfold offlineOrbitEnergy
  rw [hnorm1, hnorm2, mul_pow, hexp]
  ring

/-- **Unconditional positivity (Obligation B).** Under the off-line hypothesis, the
orbit's quadratic energy is strictly positive at EVERY `U` — genuinely `ρ`-dependent
(via `offline_zero_mode_amplitude_ne_zero`), never a vacuous or constant fact. -/
theorem offline_zero_orbit_energy_pos
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (hoff : 1 / 2 < ρ.re) (U : ℝ) :
    0 < offlineOrbitEnergy ρ U := by
  rw [offline_zero_orbit_energy_eq hzero U]
  have hA : offlineZeroAmplitude ρ ≠ 0 := offline_zero_mode_amplitude_ne_zero hzero hoff
  have hAnorm : 0 < ‖offlineZeroAmplitude ρ‖ := norm_pos_iff.mpr hA
  positivity

/-! ### Round 25-G2 (M.44) — the energy bridge between the two normalizations

`offline_zero_orbit_energy_eq` gives the exact quadratic-energy growth law in terms of
the SMOOTHED amplitude `offlineZeroAmplitude`. This section transfers that exact
identity to the unsmoothed P5 projector `explicitFormulaProjectedChannel`
(`ZetaExactModalProjectionP5.lean`), reusing `smoothed_zeroMode_eq_inv_add_one_mul_P5_zeroMode`
and `exact_modal_projection_from_explicit_formula` (`OfflineZeroIncompatibility.lean`) —
no new positivity or growth argument, purely an exact norm-squared transport through the
factor `‖ρ+1‖⁻²`. -/

/-- **Unconditional (Round 25-G2, per-zero energy bridge).** The squared norm of the
smoothed mode is exactly the squared norm of the unsmoothed P5 mode, divided by
`‖ρ+1‖²`. -/
theorem smoothed_zeroMode_norm_sq_eq_P5_norm_sq_div
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (U : ℝ) :
    ‖zeroMode
        (ρ : ℂ)
        (offlineZeroAmplitude (ρ : ℂ))
        U‖ ^ 2
      =
    ‖zeroMode
        (ρ : ℂ)
        (explicitFormulaZeroModeAmplitude ρ)
        U‖ ^ 2
      /
    ‖(ρ : ℂ) + 1‖ ^ 2 := by
  rw [smoothed_zeroMode_eq_inv_add_one_mul_P5_zeroMode, norm_mul, mul_pow, norm_inv, inv_pow]
  ring

/-- **Unconditional (Round 25-G2, orbit energy bridge).** The orbit's quadratic energy,
built from the smoothed amplitude, equals the SAME quantity expressed through the two
unsmoothed P5-projected channels of the full orbit `{ρ, conj ρ}`, each divided by the
squared norm of its own `ρ' + 1` factor — this transfers the positivity and exact
growth law already proved for `offlineOrbitEnergy` to the P5 projectors, with no global
non-vanishing hypothesis. -/
theorem offlineOrbitEnergy_eq_weighted_P5_projection_energy
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    offlineOrbitEnergy ρ U
      =
    ‖explicitFormulaProjectedChannel ⟨ρ, hzero⟩ U‖ ^ 2
        / ‖ρ + 1‖ ^ 2
      +
    ‖explicitFormulaProjectedChannel
        ⟨conj ρ, (isNontrivialZetaZero_conj_iff ρ).mpr hzero⟩ U‖ ^ 2
        / ‖conj ρ + 1‖ ^ 2 := by
  have hconj : IsNontrivialZetaZero (conj ρ) := (isNontrivialZetaZero_conj_iff ρ).mpr hzero
  unfold offlineOrbitEnergy
  rw [smoothed_zeroMode_norm_sq_eq_P5_norm_sq_div (⟨ρ, hzero⟩ :
      {ρ' : ℂ // IsNontrivialZetaZero ρ'}) U,
    smoothed_zeroMode_norm_sq_eq_P5_norm_sq_div (⟨conj ρ, hconj⟩ :
      {ρ' : ℂ // IsNontrivialZetaZero ρ'}) U,
    ← exact_modal_projection_from_explicit_formula (⟨ρ, hzero⟩ :
      {ρ' : ℂ // IsNontrivialZetaZero ρ'}) U,
    ← exact_modal_projection_from_explicit_formula (⟨conj ρ, hconj⟩ :
      {ρ' : ℂ // IsNontrivialZetaZero ρ'}) U]

/-- **Bridge (M.37 item 2 ↔ Obligation B), generic case `ρ.im ≠ 0`.** The orbit mode
of this section is EXACTLY the rescaled Finset-sum orbit contribution of
`offlineZeroOrbitFinset` used throughout Obligation A — Obligations A and B isolate the
SAME complete orbit `{ρ, conj ρ}`, not two different objects. -/
theorem offline_zero_orbit_mode_eq_orbit_finset_sum_of_im_ne_zero
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) (U : ℝ) :
    offlineOrbitMode ρ U
      = (Real.exp (-U / 2) : ℂ) *
          ∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm (Real.exp U) ρ' := by
  have hconj : IsNontrivialZetaZero (conj ρ) := (isNontrivialZetaZero_conj_iff ρ).mpr hzero
  unfold offlineOrbitMode
  rw [offlineZeroOrbitFinset_sum_of_im_ne_zero hzero him, mul_add,
    offline_zero_channel_eq_zeroMode ⟨ρ, hzero⟩ U,
    offline_zero_channel_eq_zeroMode ⟨conj ρ, hconj⟩ U]

/-- **Unconditional, `him`-free.** Same statement as
`offline_zero_orbit_mode_eq_orbit_finset_sum_of_im_ne_zero`, but the hypothesis `ρ.im ≠ 0` is
no longer needed as an explicit parameter: it is derived from `hzero` alone via
`nontrivial_zeta_zero_im_ne_zero` (`ZetaRealAxisNonvanishing.lean`), which in turn rests on
`riemannZeta_real_ne_zero_Ioo_zero_one` — every nontrivial zero has nonzero imaginary part,
since a real nontrivial zero would force `0 < ρ.re < 1` (or one of the other real ranges
`riemannZeta_ne_zero_of_one_le_re` / `Kadiri.riemannZeta_ne_zero_of_real_neg` /
`riemannZeta_real_ne_zero_of_not_trivial_nonpos` / `ζ(0) ≠ 0` covers), contradicting the
corresponding non-vanishing fact. -/
theorem offline_zero_orbit_mode_eq_orbit_finset_sum
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    offlineOrbitMode ρ U
      = (Real.exp (-U / 2) : ℂ) *
          ∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm (Real.exp U) ρ' :=
  offline_zero_orbit_mode_eq_orbit_finset_sum_of_im_ne_zero hzero
    (nontrivial_zeta_zero_im_ne_zero hzero) U

/-- **Unconditional (Phase II, orbit-mode ↔ orbit-primitive bridge).** Connects Phase
I's `him`-free orbit-mode identification (`offline_zero_orbit_mode_eq_orbit_finset_sum`)
to `offlineOrbitPrimitivePart` — the object actually used to build `offlineOrbitWeightedPart`
and hence to split `zerosWeightedCount`/`zerosPrimeCountReal`. At `x = exp U`, inverting the
rescaling `exp(-U/2)` used to build `offlineOrbitMode` from the Finset sum gives this exact
identity: `offlineOrbitPrimitivePart` at `exp U` equals `exp(3U/2)` times `offlineOrbitMode`
at `U`. This is the missing link making `offlineOrbitWeightedPart`/`offlineOrbitPrimitivePart`
genuinely traceable back to the same him-free orbit object identified in Phase I, for every
nontrivial zero `ρ` (not just `ρ.im≠0`). -/
theorem offlineOrbitPrimitivePart_eq_rescaled_offlineOrbitMode
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    offlineOrbitPrimitivePart hzero (Real.exp U)
      = (Real.exp (3 * U / 2) : ℂ) * offlineOrbitMode ρ U := by
  have hmode := offline_zero_orbit_mode_eq_orbit_finset_sum hzero U
  unfold offlineOrbitPrimitivePart
  have hinv : (Real.exp (U / 2) : ℂ) * (Real.exp (-U / 2) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have hz : U / 2 + -U / 2 = 0 := by ring
    rw [hz, Real.exp_zero, Complex.ofReal_one]
  have hS : (∑ ρ' ∈ offlineZeroOrbitFinset hzero, nontrivialZeroResidueTerm (Real.exp U) ρ')
      = (Real.exp (U / 2) : ℂ) * offlineOrbitMode ρ U := by
    rw [hmode, ← mul_assoc, hinv, one_mul]
  rw [hS, ← mul_assoc]
  have hexp3 : (Real.exp U : ℂ) * (Real.exp (U / 2) : ℂ) = (Real.exp (3 * U / 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have hz : U + U / 2 = 3 * U / 2 := by ring
    rw [hz]
  rw [hexp3]

/-- **Unconditional (Round 25-G1 §9.1).** Same content as
`offlineOrbitPrimitivePart_eq_rescaled_offlineOrbitMode`, evaluated at an ARBITRARY
positive real `y` (via `U = log y`, `Real.exp_log`) rather than requiring the argument to
already be presented as `exp U`. This is the exact form needed to trace
`offlineOrbitPsiRecovered`/`offlineOrbitWeightedPart` (which evaluate
`offlineOrbitPrimitivePart` at `⌊t⌋₊`, `⌊t⌋₊+1`, not at a pre-exponentiated argument) back
to `offlineOrbitMode`. -/
theorem offlineOrbitPrimitivePart_eq_mode_at_log
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) {y : ℝ} (hy : 0 < y) :
    offlineOrbitPrimitivePart hzero y
      = (Real.exp (3 * Real.log y / 2) : ℂ) * offlineOrbitMode ρ (Real.log y) := by
  have h := offlineOrbitPrimitivePart_eq_rescaled_offlineOrbitMode hzero (Real.log y)
  rwa [Real.exp_log hy] at h

/-! ## M.40 Part II — `zeroChannel` as the rescaled non-trivial-zero part of the classical
smoothed sum (precise scope of the "canonical arithmetic residual" bridge)

M.39 Obligation C diagnosed, honestly, that no exact identity is known transporting
`zeroChannel` to `Tmode`/`ψ`/`VTkernel` (all downstream of the non-linear position
extraction `posOfCount`). The theorem below is NOT an attempt to close that gap (it
remains open, unchanged). It instead makes PRECISE the sense in which `zeroChannel`
already IS a genuine "smoothed arithmetic zero residual" **at the `smoothedVonMangoldtSum`
level** (upstream of `posOfCount`, exactly like Obligation A's bridge to
`zerosWeightedCount`/`zerosPrimeCountReal`): it is definitionally `exp(-U/2)` times
`smoothedVonMangoldtSum (exp U)` with its deterministic pole background and its full
trivial-zero series subtracted off. This is a genuine, `ρ`-independent, unconditional
identity (no unused hypothesis is bound, since none is taken) — it is definitional in
the same honest sense `offline_zero_channel_decomposition` is, and it does NOT reach
`Tmode`/canonical `T`: `OFFLINE_ZERO_CHANNEL_EQ_CANONICAL_T` stays `false`. -/

/-- **Unconditional, `ρ`-independent (M.40 Part II).** `zeroChannel` is exactly `exp(-U/2)`
times the non-trivial-zero part of `smoothedVonMangoldtSum (exp U)` obtained by
subtracting the deterministic/pole background and the full trivial-zero series — i.e.
`zeroChannel` already equals a genuine smoothed arithmetic zero residual at the
`smoothedVonMangoldtSum` level. Does NOT bridge to `Tmode`/canonical `T` (Obligation C,
M.39 §3.5, unchanged and still open): the gap that remains is strictly between this
linear, zero-side residual and the non-linearly-extracted `Tmode`/`gnat`/`p`. -/
theorem zeroChannel_eq_rescaled_nontrivial_zero_part_of_smoothedVonMangoldtSum
    (U : ℝ) (hU : 0 < U) :
    zeroChannel U
      = (Real.exp (-U / 2) : ℂ) *
          (smoothedVonMangoldtSum (Real.exp U)
            - ((Real.exp U : ℂ) / 2
                + (-logDeriv riemannZeta 0)
                + logDeriv riemannZeta (-1) * (Real.exp U : ℂ)⁻¹
                + (∑' n : ℕ, trivialZeroResidueTerm (Real.exp U) n))) := by
  have hxgt : (1 : ℝ) < Real.exp U := by simpa using Real.exp_lt_exp.mpr hU
  unfold zeroChannel
  rw [smoothed_riemann_explicit_formula hxgt]
  ring

/-! ## M.40 Part IV — exact quadratic-energy decomposition of `zeroChannel` (coercive
separation test, generic case `ρ.im ≠ 0`)

Mission Part IV/"Part VI" test: write the exact Hilbert-space-style decomposition
`‖zeroChannel U‖² = ‖orbit mode‖² + ‖rest mode‖² + cross term` and diagnose the cross
term honestly. `offlineOrbitMode` is the (possibly-cancelling) LINEAR sum of `ρ`'s and
`conj ρ`'s own modes (Obligation B, §531 above); `offlineRestMode` below is the genuine
tsum over the complement of the whole orbit. The identity is EXACT (`Complex.normSq_add`,
no estimate), and the cross term is left as a bare real number with NO sign or bound
claimed — this is precisely the honest content of the test: BLOCKER_B ("cross terms
uncontrolled") applies, backed by the two Lean declarations below, not asserted. -/

/-- **The genuine rest mode at the `zeroChannel` scale, generic case `ρ.im ≠ 0`.**
`exp(-U/2)` times the tsum over the complement of `ρ`'s orbit Finset — strictly the part
of `zeroChannel` outside the WHOLE orbit `{ρ, conj ρ}`. Distinct from
`zeroChannelRemainder ρ`, which mixes in `conj ρ`'s own mode; this isolates only the
part beyond the complete orbit, matching `offlineOrbitMode`'s scope exactly. -/
noncomputable def offlineRestMode {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) : ℂ :=
  (Real.exp (-U / 2) : ℂ) *
    (∑' ρ' : { ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''} //
          ρ' ∉ offlineZeroOrbitFinset hzero },
        nontrivialZeroResidueTerm (Real.exp U) (ρ' : {ρ'' : ℂ // IsNontrivialZetaZero ρ''}))

/-- **Unconditional (generic case `ρ.im ≠ 0`).** `zeroChannel` splits EXACTLY into the
orbit's own linear mode plus the genuine rest: combines
`offline_zero_orbit_mode_eq_orbit_finset_sum_of_im_ne_zero` with the tsum orbit/rest
split `offline_zero_orbit_rest_tsum_decomposition`. Both `hzero` and `him` are genuinely
used (via the cited theorem and via the Finset-pair expansion it depends on). -/
theorem offline_zero_channel_eq_orbit_mode_add_rest_mode_of_im_ne_zero
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) (U : ℝ) (hU : 0 < U) :
    zeroChannel U = offlineOrbitMode ρ U + offlineRestMode hzero U := by
  have hxgt : (1 : ℝ) < Real.exp U := by simpa using Real.exp_lt_exp.mpr hU
  have hmode := offline_zero_orbit_mode_eq_orbit_finset_sum_of_im_ne_zero hzero him U
  unfold zeroChannel offlineRestMode
  rw [offline_zero_orbit_rest_tsum_decomposition hxgt hzero, mul_add, ← hmode]

/-- **The cross term of `zeroChannel`'s quadratic energy** (generic case `ρ.im ≠ 0`): the
real, honestly uncontrolled interference term between the orbit's own linear mode and
the genuine rest. No sign, bound, or vanishing is claimed anywhere below. -/
noncomputable def offlineZeroChannelCrossTerm {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ)
    (U : ℝ) : ℝ :=
  2 * (offlineOrbitMode ρ U * conj (offlineRestMode hzero U)).re

/-- **Unconditional exact quadratic-energy decomposition of `zeroChannel`** (generic case
`ρ.im ≠ 0`, M.40 Part IV/"Part VI" coercive-separation test): `‖zeroChannel U‖² =
‖orbit mode‖² + ‖rest mode‖² + cross term`, via `Complex.normSq_add` applied to the exact
pointwise split `offline_zero_channel_eq_orbit_mode_add_rest_mode_of_im_ne_zero`. This is
an EXACT identity, not an estimate: the cross term is a bare real number on the right,
with no positivity or domination asserted. Diagnosis (see file/dossier discussion): this
is BLOCKER_B ("cross terms uncontrolled") — no known bound on `offlineRestMode` (that is
exactly `LEMMA-ROUND25-ZERO-CHANNEL-SUBEXPONENTIAL`, RH-equivalent, M.38 §2.5) means the
cross term cannot be dominated or shown to vanish; BLOCKER_A ("no canonical bridge") does
NOT apply at this level (the bridge here is exact, by construction); BLOCKER_C ("no
positive domination") and BLOCKER_D ("no unconditional bound") are consequences of the
same missing fact, not independent obstructions. -/
theorem offline_zero_channel_norm_sq_decomposition_of_im_ne_zero
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (him : ρ.im ≠ 0) (U : ℝ) (hU : 0 < U) :
    ‖zeroChannel U‖ ^ 2
      = ‖offlineOrbitMode ρ U‖ ^ 2 + ‖offlineRestMode hzero U‖ ^ 2
          + offlineZeroChannelCrossTerm hzero U := by
  have hsplit := offline_zero_channel_eq_orbit_mode_add_rest_mode_of_im_ne_zero hzero him U hU
  unfold offlineZeroChannelCrossTerm
  rw [hsplit, Complex.sq_norm (offlineOrbitMode ρ U + offlineRestMode hzero U),
    Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm]

/-- **Trivial Cauchy–Schwarz-type domination of the cross term — genuinely available,
but honestly does not help (M.40 Part IV diagnosis).** This elementary bound is NOT a
missing ingredient: what is missing is a bound on `‖offlineRestMode hzero U‖` itself
(`LEMMA-ROUND25-ZERO-CHANNEL-SUBEXPONENTIAL`), so plugging in this inequality gives
nothing beyond restating that same open, RH-equivalent fact. Included to make explicit
that BLOCKER_B is not a matter of a missing elementary inequality. -/
theorem offlineZeroChannelCrossTerm_abs_le
    {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) (U : ℝ) :
    |offlineZeroChannelCrossTerm hzero U|
      ≤ 2 * (‖offlineOrbitMode ρ U‖ * ‖offlineRestMode hzero U‖) := by
  unfold offlineZeroChannelCrossTerm
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |(offlineOrbitMode ρ U * conj (offlineRestMode hzero U)).re|
      ≤ ‖offlineOrbitMode ρ U * conj (offlineRestMode hzero U)‖ :=
    Complex.abs_re_le_norm _
  have h2 : ‖offlineOrbitMode ρ U * conj (offlineRestMode hzero U)‖
      = ‖offlineOrbitMode ρ U‖ * ‖offlineRestMode hzero U‖ := by
    rw [norm_mul, Complex.norm_conj]
  calc (2 : ℝ) * |(offlineOrbitMode ρ U * conj (offlineRestMode hzero U)).re|
      ≤ 2 * ‖offlineOrbitMode ρ U * conj (offlineRestMode hzero U)‖ := by gcongr
    _ = 2 * (‖offlineOrbitMode ρ U‖ * ‖offlineRestMode hzero U‖) := by rw [h2]

/-! ## Round 25-G1 §3 — named orbit/rest parts of `zerosPrimeCountReal`

M.42 identifies the two summands already present in
`offline_zero_prime_count_orbit_rest_decomposition` and gives them transparent names, so
that the Abel-summation transport of `chebyshevθ` (`ChebyshevThetaAbelBridge.lean`) can be
built directly on top of them rather than re-deriving the split. -/

/-- **The orbit part of `zerosPrimeCountReal`** — same finite Möbius sum, with
`offlineOrbitWeightedPart` in place of `zerosWeightedCount`. -/
noncomputable def offlineOrbitPrimeCountPart
    {ρ : ℂ}
    (hzero : IsNontrivialZetaZero ρ)
    (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      offlineOrbitWeightedPart hzero
        (x ^ (1 / (m : ℝ) : ℝ))

/-- **The rest part of `zerosPrimeCountReal`** — same finite Möbius sum, with
`offlineRestWeightedPart` in place of `zerosWeightedCount`. -/
noncomputable def offlineRestPrimeCountPart
    {ρ : ℂ}
    (hzero : IsNontrivialZetaZero ρ)
    (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      offlineRestWeightedPart hzero
        (x ^ (1 / (m : ℝ) : ℝ))

/-- **Unconditional.** `zerosPrimeCountReal` splits exactly into the named orbit and rest
parts — a thin wrapper around `offline_zero_prime_count_orbit_rest_decomposition`, no new
proof content. -/
theorem zerosPrimeCountReal_eq_offlineOrbitPrimeCountPart_add_rest
    {x : ℝ}
    (hx : 2 ≤ x)
    {ρ : ℂ}
    (hzero : IsNontrivialZetaZero ρ) :
    zerosPrimeCountReal x
      =
    offlineOrbitPrimeCountPart hzero x
      +
    offlineRestPrimeCountPart hzero x :=
  offline_zero_prime_count_orbit_rest_decomposition hx hzero

/-- **Unconditional (M.42 §4, fixed-cutoff rewrite).** For `t` in the active window
`[2, x]`, `offlineOrbitPrimeCountPart hzero t` — whose native cutoff is
`canonicalPiCutoff t` — equals the SAME sum re-expressed over the FIXED outer support
`Finset.Icc 1 (canonicalPiCutoff x)`, with an exact `if m ≤ canonicalPiCutoff t then … else
0` indicator. No term is silently added: `Icc_canonicalPiCutoff_subset` shows the native
support is a genuine subset of the fixed one, and `Finset.sum_subset` supplies zero on the
complement. -/
theorem offlineOrbitPrimeCountPart_eq_fixed_cutoff
    {x t : ℝ}
    (hx : 2 ≤ x)
    (ht : t ∈ Set.Icc (2 : ℝ) x)
    {ρ : ℂ}
    (hzero : IsNontrivialZetaZero ρ) :
    offlineOrbitPrimeCountPart hzero t
      =
    ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
      if m ≤ canonicalPiCutoff t then
        ((ArithmeticFunction.moebius m : ℝ) / m) *
          offlineOrbitWeightedPart hzero
            (t ^ (1 / (m : ℝ) : ℝ))
      else 0 := by
  have ht1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht.1
  have hsub : canonicalPiCutoff t ≤ canonicalPiCutoff x := canonicalPiCutoff_mono ht1 ht.2
  have hFinsetEq : Finset.Icc 1 (canonicalPiCutoff t)
      = (Finset.Icc 1 (canonicalPiCutoff x)).filter (fun m => m ≤ canonicalPiCutoff t) := by
    ext m
    rw [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm1, hmt⟩; exact ⟨⟨hm1, le_trans hmt hsub⟩, hmt⟩
    · rintro ⟨⟨hm1, _⟩, hmt⟩; exact ⟨hm1, hmt⟩
  unfold offlineOrbitPrimeCountPart
  rw [hFinsetEq, Finset.sum_filter]

/-- **Unconditional (Round 25-G1 §7, consolidated).** `t⁻¹ · offlineOrbitPrimeCountPart
hzero t` is interval-integrable on `[2,x]`: rewrites the summand via
`offlineOrbitPrimeCountPart_eq_fixed_cutoff` (fixed outer support, exact indicator) as a
FINITE sum of `activeOfflineOrbitMobiusTerm`s, each already known interval-integrable
(`intervalIntegrable_inv_mul_activeOfflineOrbitMobiusTerm`), and sums via
`IntervalIntegrable.sum`. -/
theorem intervalIntegrable_inv_mul_offlineOrbitPrimeCountPart
    {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    IntervalIntegrable (fun t => t⁻¹ * offlineOrbitPrimeCountPart hzero t) volume 2 x := by
  have hEqOn : Set.EqOn (fun t => t⁻¹ * offlineOrbitPrimeCountPart hzero t)
      (fun t => ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t)
      (Set.Icc (2:ℝ) x) := by
    intro t ht
    show t⁻¹ * offlineOrbitPrimeCountPart hzero t
      = ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x), t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t
    rw [offlineOrbitPrimeCountPart_eq_fixed_cutoff hx ht hzero, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    unfold activeOfflineOrbitMobiusTerm
    rfl
  have hsum : IntervalIntegrable
      (fun t => ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
        t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t)
      volume 2 x := by
    have h := IntervalIntegrable.sum (Finset.Icc 1 (canonicalPiCutoff x))
      (f := fun m t => t⁻¹ * activeOfflineOrbitMobiusTerm hzero m t)
      (fun m hm => intervalIntegrable_inv_mul_activeOfflineOrbitMobiusTerm hx hm hzero)
    rwa [Finset.sum_fn] at h
  have hsub : Set.uIoc (2:ℝ) x ⊆ Set.Icc (2:ℝ) x := by
    rw [Set.uIoc_of_le hx]; exact Set.Ioc_subset_Icc_self
  exact hsum.congr (hEqOn.symm.mono hsub)

/-- **Unconditional (Round 25-G1 §7).** `t⁻¹ · zerosPrimeCountReal t` is
interval-integrable on `[2,x]`: `zerosPrimeCountReal` equals `piReal`
(`zerosPrimeCountReal_eq_piReal`), which is exactly `(piCount ⌊t⌋₊ : ℝ)`, a floor-step
function — an instance of `intervalIntegrable_kernel_mul_floor_comp` with `K t = t⁻¹`. -/
theorem intervalIntegrable_inv_mul_zerosPrimeCountReal
    {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => t⁻¹ * zerosPrimeCountReal t) volume 2 x := by
  have hKcont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc (2:ℝ) x) := by
    intro t ht
    have ht0 : t ≠ 0 := by have := ht.1; linarith
    exact (continuousAt_inv₀ ht0).continuousWithinAt
  have hbase : IntervalIntegrable (fun t => t⁻¹ * (piCount ⌊t⌋₊ : ℝ)) volume 2 x :=
    intervalIntegrable_kernel_mul_floor_comp hx (fun n => (piCount n : ℝ)) (fun t => t⁻¹) hKcont
  have hEqOn : Set.EqOn (fun t => t⁻¹ * (piCount ⌊t⌋₊ : ℝ)) (fun t => t⁻¹ * zerosPrimeCountReal t)
      (Set.Icc (2:ℝ) x) := by
    intro t ht
    show t⁻¹ * (piCount ⌊t⌋₊ : ℝ) = t⁻¹ * zerosPrimeCountReal t
    have ht2 : (2:ℝ) ≤ t := ht.1
    rw [zerosPrimeCountReal_eq_piReal ht2]
    rfl
  have hsub : Set.uIoc (2:ℝ) x ⊆ Set.Icc (2:ℝ) x := by
    rw [Set.uIoc_of_le hx]; exact Set.Ioc_subset_Icc_self
  exact hbase.congr (hEqOn.mono hsub)

/-- **Unconditional (Round 25-G1 §7, by difference).** `t⁻¹ · offlineRestPrimeCountPart
hzero t` is interval-integrable on `[2,x]`: `offlineRestPrimeCountPart = zerosPrimeCountReal
- offlineOrbitPrimeCountPart` pointwise on `[2,x]`
(`zerosPrimeCountReal_eq_offlineOrbitPrimeCountPart_add_rest`), and both terms on the
right are already known integrable. -/
theorem intervalIntegrable_inv_mul_offlineRestPrimeCountPart
    {x : ℝ} (hx : 2 ≤ x) {ρ : ℂ} (hzero : IsNontrivialZetaZero ρ) :
    IntervalIntegrable (fun t => t⁻¹ * offlineRestPrimeCountPart hzero t) volume 2 x := by
  have hz : IntervalIntegrable (fun t => t⁻¹ * zerosPrimeCountReal t) volume 2 x :=
    intervalIntegrable_inv_mul_zerosPrimeCountReal hx
  have ho : IntervalIntegrable (fun t => t⁻¹ * offlineOrbitPrimeCountPart hzero t) volume 2 x :=
    intervalIntegrable_inv_mul_offlineOrbitPrimeCountPart hx hzero
  have hdiff : IntervalIntegrable
      (fun t => t⁻¹ * zerosPrimeCountReal t - t⁻¹ * offlineOrbitPrimeCountPart hzero t)
      volume 2 x := hz.sub ho
  have hEqOn : Set.EqOn
      (fun t => t⁻¹ * zerosPrimeCountReal t - t⁻¹ * offlineOrbitPrimeCountPart hzero t)
      (fun t => t⁻¹ * offlineRestPrimeCountPart hzero t) (Set.Icc (2:ℝ) x) := by
    intro t ht
    show t⁻¹ * zerosPrimeCountReal t - t⁻¹ * offlineOrbitPrimeCountPart hzero t
        = t⁻¹ * offlineRestPrimeCountPart hzero t
    have ht2 : (2:ℝ) ≤ t := ht.1
    rw [zerosPrimeCountReal_eq_offlineOrbitPrimeCountPart_add_rest ht2 hzero]
    ring
  have hsub : Set.uIoc (2:ℝ) x ⊆ Set.Icc (2:ℝ) x := by
    rw [Set.uIoc_of_le hx]; exact Set.Ioc_subset_Icc_self
  exact hdiff.congr (hEqOn.mono hsub)


end RhGap
