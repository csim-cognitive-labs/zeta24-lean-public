# zeta24-lean — Lean 4 formalization around the Riemann Hypothesis

> Français : [README.fr.md](README.fr.md)

> **Public repository: a dated export (15 November 2026) with a fresh history of the private research repository `zeta24-lean`; the selection is documented in `PUBLICATION_SCOPE.md`.** The mentions of "HEAD", commits and logs below refer to the history of the private research repository, which is not reproduced here (the cited hashes therefore cannot be found in the `git log` of this repository).

> **State as of 15 November 2026 (HEAD `4d4114c6`), with the additions of 30 November and 1 December in section 0.**
> **Update, 30 November 2026.** Levent Alpöge’s Lean proof, released on 20 November, was [independently verified by Lean FRO and Mathlib](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/). Zeta24 explores an independent route through Towers and gaps between consecutive primes. Its terminal theorem remains conditional on `ExpectedFrequencyRises`.
>
> **Focused review.** [Q475 — an arithmetic constraint at the first shared prime](https://github.com/csim-cognitive-labs/zeta24-lean-public/issues/3).
>
> **Status of this export.** Sections 1 to 8 describe zeta24 as of 15 November. [Section 0](#0-added-on-30-november-2026-all-tests-and-experiments-grammar-towers-local-relations-meeting-point) describes what was added on 30 November and 1 December.
>
> **Nothing is assumed**: no axiom declaration and no `sorry` or `admit` in the project's Lean sources (pattern search run on 15 November 2026 in `formalization/RHV6Fresh/RHV6Fresh` and `formalization/rhv3_lean`, excluding `.lake`), and no premise equivalent to RH is used in a theorem presented as unconditional.
> **What the build compiles.** Build reproduced in THIS public repository on 15 November 2026 (Mathlib dependency pinned to `51e6992efd06126df61a496bebf8f49482a4e129`, Mathlib cache downloaded): `lake update`, `lake exe cache get`, `lake build RHV6Fresh` end with "Build completed successfully (9064 jobs).", `EXIT=0`, from 19:15:15 to 19:49:58 UTC. Full log: `formalization/RHV6Fresh/experiments/audit_semantique/build_public_20261115.txt`. **This green build does not prove RH**: the only theorem whose conclusion is RH, `riemannHypothesis_terminal` (`formalization/RHV6Fresh/RHV6Fresh/Terminal/DemonstrationChain.lean`), takes as a hypothesis the "rise of the expected frequency" (`ExpectedFrequencyRises`), which `expectedFrequencyRises_iff_riemannHypothesis` (same file) proves equivalent to RH. It is therefore conditional, and it is declared as such. Axioms reported by `#print axioms` in this repository (exact output): `'RHV6Fresh.riemannHypothesis_terminal' depends on axioms: [propext, Classical.choice, Quot.sound]` and `'RHV6Fresh.expectedFrequencyRises_iff_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]`: the three standard Lean axioms (propositional extensionality, classical choice, quotients), no `sorryAx`.
> **What the build does not compile.** The rectangle certificates for ζ at heights 22 and 28 and the checks that depend on them are outside the default target (optional target `RHV6FreshCertificates`, not rebuilt in the log above). The isolated modules written since 29 October for experiments (for example `TentBreakObligation.lean`) are not imported by the root `RHV6Fresh.lean`; they were compiled individually, each with its logs in `attempts/` of the experiment folder.
> **A documentation discrepancy to be aware of.** `formalization/RHV6Fresh/scripts/status.sh` rereads a log dated 27 October 2026 that still shows a failure; that log is stale (the terminal goal was transformed on 28 October, commit `1c2ef553`). We report the state actually observed, not the one asserted by that script.

## 0. Added on 30 November 2026: all tests and experiments, grammar, Towers, local relations, meeting point

### 0.1 What was added

All tracked experiment and test-driven (TDD) material of the private research repository that was not yet public: the whole of `formalization/RHV6Fresh/experiments/` (including the campaigns earlier than E400), the earlier formalization trees (`formalization/rh_gap_criterion`, `rhv2_fresh`, `rhv4_lean`, `RHV5Fresh`), `docs/experiments/` and the other TDD documents of `docs/`. File-by-file list: `PUBLICATION_ADDITION_20261201.tsv`. Not published: `research/`, the internal revision inventory, internal prompts and directives, two campaigns (E377, E378) whose code derives from an unrelated application, and CI workflow files.

Read these archives with the following reservations.
- They contain negative results, abandoned routes and conclusions later retracted. The list of rejected conclusions in section 5 applies; in particular the E301 conclusions are declared false by the author.
- Most of them are in French. The older trees were **not rebuilt** in this public copy, and some depend on local paths.
- Among the added Lean files, one contains `sorry` (`formalization/rhv4_lean/RHV4Lean/Pending/ExperimentalInterMemberPiOverT.lean`, a pending experiment) and two use `native_decide` (`rh_gap_criterion/RhGapCriterion/ScientificRebuild20260828/Constraint{PreludeCoverage99,Registry99}.lean`); no `axiom` declaration was found (pattern search with comments removed). The "no `sorry`" statement of this README covers `RHV6Fresh/RHV6Fresh` and `rhv3_lean` only.
- In the added copies, a personal e-mail address and name, the names of unrelated applications and local home paths were redacted; the count per file is in the TSV. Two further files are excluded (one of 50 MB or more, one unreadable archive). Local workspace paths were replaced by `/opt/workspace`.

### 0.2 Compiled again on 30 November 2026

The sixteen modules below were compiled in the private research repository, from sources identical to those published here (`lake build`, `EXIT=0` for each); `#print axioms` on the 27 theorems checked returns `propext`, `Classical.choice`, `Quot.sound` only. Logs: `formalization/RHV6Fresh/audits_compilation/E479_*`.

**Grammar of consecutive primes modulo 6** (`formalization/RHV6Fresh/RHV6Fresh/Terminal/GrammarWeightedG4.lean`, `GrammarDwellDecomposition.lean`, `GrammarContactStability.lean`).
- `weighted_orientation_identity`: for any two-state word and any real weights, the signed balance of the transitions 1→5 and 5→1 is exactly an endpoint term plus an interior term made of the successive weight differences.
- `weighted_orientation_variation_bound`: this balance is bounded in terms of the endpoint weights and the total variation.
- `reconstructedBalance_abs_le_one`: along the reconstructed primes the unweighted balance is at most 1 in absolute value; `dwell_decomposition` splits the dwell counts.
- Scope: these are telescoping and Abel-summation identities. They put no constraint on the radial position β. Transitions between residue classes of consecutive primes were studied by Lemke Oliver and Soundararajan; what is documented here is the Lean formalization and its use in this approach.

**Towers and their contacts** (`TangentialInversion.lean`, `ContactRealValue.lean`, `ContactsFromGapsInversion.lean`, `TowerMeetings.lean`, `PairWordInversion.lean`, `MeetingRegimeFinite.lean`, `BreakMechanismOnLine.lean`).
- Two consecutive contacts of a Tower, with their index (branch), give its frequency T and radial position β exactly (`tower_of_two_contacts`; see also `inversion_radial`, `two_contacts_height_quantized`); the real value at the contacts alternates in sign (`contactRealValue_alternates`).
- The "word" of the primes (index of the last contact before each prime) determines the Tower: same word at every prime implies same T and β (`tower_eq_of_same_word`).
- For a zero and its mirror, the two words are equal at every prime if and only if β = 1/2 (`zero_pair_words_eq_iff`, `arrival_pair_words_dichotomy`).
- Meetings between two Towers of the same radial position are characterized (`towerMeeting_iff_same_radial`).
- Two consecutive prime gaps both containing a contact of a given Tower occur only finitely often (`two_consecutive_contacts_finite`); exact amplitude of the break on the line (`line_break_amplitude_exact`).

**Local relations at the shared prime** (`TransportAtSharedPrime.lean`, `PairBreakAtPrime.lean`, `PairBreakOfZero.lean`, `PairMeetingImposition.lean`, `TentBreakObligation.lean`, `CellAreaTent.lean`).
- The slope jump of the smoothed prime primitive at a prime N is Λ(N) (`vonMangoldt_eq_slope_jump`), and the transport of a pair at the shared prime p is exp(2·(radial shift)·Λ(p)) times a ratio of norms (`pair_transport_exp_vonMangoldt`).
- For β > 1/2 the ratio of the break amplitudes of a Tower and of its mirror is unbounded (`pair_break_ratio_unbounded`, `zero_pair_term_ratio_unbounded`); when their words are shifted, the sum of their values has the absolute value of the difference of the two moduli (`pair_value_sum_of_shifted_word`).
- The weight of the break inside the two-cell "tent" kernel is read by the amplitude paid (`break_amplitude_reads_tent`), and a Tower and its mirror have the same weight if and only if β = 1/2 (`pair_breakTentWeight_eq_iff`). `localGrammarTerm_eq_tent_sum` writes the local term as a Λ-weighted tent sum minus an area (classified auxiliary by the author, §19.108).

### 0.3 Search for the constraint at the meeting point: open

The question (Q475) is which new arithmetic constraint the exact reconstruction of a gap between consecutive primes imposes on a first off-line Tower, that its contacts and those of its mirror cannot satisfy. Audit `formalization/RHV6Fresh/experiments/E475_SharedPrimeObligation/AUDIT_20261114.md`: the obligations actually derived from the reconstruction (gap identity, no finite family closes a gap, one prime per meeting cell, exact price of the pair) are satisfied by every family, the off-line pair included. The two predicates the pair violates (constant relative amplitude at meetings, rise of the expected frequency) are not derived from the reconstruction. **The missing link between the two is not proved.** Measurements E475 to E477 ended with verdict B and no new theorem for E477.

### 0.4 Relation to the proof by Alpöge and Claude (updated 1 December 2026)

The Lean proof of the Riemann Hypothesis released on 20 November 2026 by Levent Alpöge, with Claude, is **not part of this project and not included here**. **The Riemann Hypothesis is not proved by this project.** We checked its compact rewriting [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (Apache 2.0, commit `72fead10`): `lake build` `EXIT=0` on our machine, the five main theorems depend on the three standard axioms only, and `riemannHypothesis` has Mathlib's type `RiemannHypothesis`. Their independent verifier was not run by us.

**Composition inside a single kernel (done).** The package `formalization/RHClosure/` (Lean 4.35, depending on their package) contains a ported copy of our 559 modules and four bridge files:
- `Bridge/StepA.lean`, `StepB.lean`: every zero of ζ in the strip is on the line; no off-line carrier (`RHClosure.no_off_carrier`). The second is the Riemann Hypothesis restated on our objects.
- `Bridge/StepC.lean`: the external theorem is applied to each of our 86 statements of the form "… ↔ RiemannHypothesis" (`RHFermeture.*`, list in `logs/H4c_enonces.json`). All 86 depend on the three standard axioms. 42 have no remaining hypothesis; 31 are universal statements whose conditions are part of the statement; 11 keep the anchoring hypothesis on the first zero; 2 keep `DemandBoundedAtMeetings` and remain conditional. Each is a one-line application of an equivalence.
- `Bridge/StepD.lean` (E482): the contradiction under an off-line carrier written as two separate inequalities on one quantity, following their method: their ceiling on their prime sum (`classCeiling`, from `eventually_primeError_le_rpow`), the contrapositive of their Landau-type criterion (`not_classCeiling_of_zero`), and our carrier with its mirror (`OffCarrier_mirror_zero`), giving `no_off_carrier_by_ceiling_and_excess`. A compiled check confirms that none of these depends on `New.grh`, `riemannHypothesis` or `RiemannHypothesis`.
- `Bridge/StepE.lean` (E483): their ceiling holds for every large `x`, hence at every meeting point `M_n = p_{n+1}` of large rank (`classCeiling_at_meetings`, without RH). Their sum times `x` has the kernel `x/ν − 1` (`classSum_eq`). An off-line carrier forces the whole sum above the ceiling at arbitrarily large `x` beyond its shared prime (`OffCarrier_excess_after_sharedPrime`). The ceiling and the criterion are theirs; the weights are theirs (primes of one class, Legendre twist), not ours.
- `Bridge/StepF.lean` (E484): the same collision on our own sum (weights `Λ`, all primes). The excess half is ours and does not use the external proof: an off-line carrier forces our smoothed remainder above `K x^θ` (`OffCarrier_own_excess`) and our raw remainder above `K E^θ` at a raw meeting `E` (`OffCarrier_raw_excess_at_meeting`). The ceiling half (`own_ceiling`) calls their final theorem, so the collision has the logical content "RH implies no off-line carrier"; it is not a new proof. The ceiling of the raw remainder at meetings is not proved.
- `Bridge/StepG.lean` (E485): ceiling and excess on the same quantity (our raw remainder `ψ(E) − E`) at the same point (a raw meeting, same side). An elementary transfer, ours and independent of the external proof (`raw_ceiling_of_smoothed_ceiling`), turns a smoothed ceiling of exponent `θ` into a raw ceiling of exponent `(1+θ)/2`; with their final theorem this gives `E^{3/4+ε}` on both sides of every meeting. The collision therefore only excludes off-line carriers whose mirror lies to the right of `3/4` (`no_deep_off_carrier_by_raw_collision`); between `1/2` and `3/4` the two bounds do not meet. The raw ceiling of exponent `1/2 + ε` is not proved.
- `Bridge/StepH.lean` to `StepK.lean` (E486): the restriction of E485 is lifted. Without the external proof: summability of `m(ρ)‖ρ‖^{−(1+s)}` over the non-trivial zeros for every `s > 0` (`summable_explicitIndex_mult_rpow`), and the classical statement "all zeros on the line imply `|ψ(N) − N| ≤ C N^{1/2+ε}`" (`raw_ceiling_of_line`), obtained from the smoothed explicit formula by differencing term by term over the zeros, with no truncated formula. With their final theorem: for every off-line carrier there is a raw meeting `E` where our raw remainder, on the same side of the meeting, is both below `K E^{1/2+ε}` and above it (`OffCarrier_raw_collision_at_meeting`). The ceiling comes from their theorem; the logical content is still "RH implies no off-line carrier", and the classical statement is not a new mathematical result. No Tower quantity enters.
- `Bridge/StepL.lean`, `StepM.lean` (E487): their window, at its exact size, anchored at our meeting points. In their Lean code the window is `u ∈ [t, t²]` on the logarithmic scale with `t = 10⁶ log x` (not the `[Y, Y^{3/2}]` used in E480 and E481, which came from a prose write-up). With the meeting as base scale, `t_n = 10⁶ log M_n`: for every large rank and every `X ∈ [0, e^{t_n}]` there is `u ∈ [t_n, t_n²]` with `R_{N₀}(e^u) − X·R₁(e^u) ≤ e^{−t_n}` (`alpoge_window_at_meetings`), with no hypothesis on the zeros. At level 1 the weights are `Λ(ν)(1 − (ν/d))` (`lambdaClass_level_one`): our sum over all primes minus its twist by the Legendre symbol, not our sum alone. The window and the lemma are theirs; the ceiling holds at one point of each window.
- `Bridge/StepN.lean` (E488): a Tower quantity of the carrier enters the comparison at its shared prime `M_n`. The term of the mirror Tower in our smoothed sum has exact norm `w·M_n^{1/2+δ}` (`mirror_term_norm_at_sharedPrime`, `δ` the radial shift, `w` the weight). Without any hypothesis on the zeros: if the sum is below `K x^θ` at `x`, the rest of the sum has norm at least `w x^{1/2+δ} − K x^θ` (`others_ge_amplitude_sub_ceiling`). The phase of the mirror Tower is aligned at some point of every window `[t_n, t_n²]` (`mirror_phase_in_alpoge_window`). **No contradiction is derived at the shared prime**: no independent upper bound on the rest of the sum is proved, and the open question Q475 stays open.
- `Bridge/StepO.lean` (E489): their argument replayed on their own weighted sum and windows, with our meeting points `M_n` as base scales. Their proof of the ceiling is re-run keeping the window witness: for every large `n` there are `X` and `u ∈ [t_n, t_n²]`, `t_n = 10⁶ log M_n`, with `W(u) = R_{N₀}(e^u) − X·R₁(e^u) ≤ e^{−t_n}` and, for the same `u`, `R_{N₀}(M_n) − W(u) + e^{−t_n} ≤ M_n^{8ε−1/2}` (`ceiling_with_window_witness_at_meetings`): the result reaches the value at `M_n` itself. Ours: the transfer `R(x) ≤ R(y) + log(y/x)/φ(M)` for `x ≤ y` (`primeError_le_add_log`). **The contradiction step does not follow from meeting points alone**: Landau's criterion asks for the ceiling at every large scale. A sufficient extra hypothesis is `log(M_{n+1}/M_n) ≤ M_{n+1}^{β−1}` (`no_zero_of_meeting_ceilings_and_gaps`, conditional); it is not known unconditionally for `β` near `1/2`. Their proof has the ceiling at every scale and does not need it. `New.grh` is not called.
- `Bridge/StepP.lean` (E490): convexity of their sum. `F(x) = x·R_M(x) + x·log x/φ(M) + c·x = Σ λ(ν)(x/ν − 1)⁺` is convex (`primeErrorHat_convexOn`); between two points `a < b`, `R(x) ≤ max(R(a), R(b)) + (b−a)²/(8·φ(M)·a²)` (`primeError_le_max_add_sq`). With the ceiling read at meeting points only, a gap hypothesis `M_{n+1} − M_n ≤ M_n^θ` gives no zero to the right of `max(1/2, 2θ − 1)` (`no_zero_of_meeting_power_gaps`, conditional): `θ ≤ 3/4` suffices, instead of `θ` near `1/2` in E489. No such gap bound is formalised in our dependencies; their proof does not need one. `New.grh` is not called.
- `Bridge/StepQ.lean` (E491): the obligation at the junction. For an integer `p` and `a < p < b`, the term of `p` leaves an exact trace in the chord gap of `F`: `λ(p)/p · (p−a)(b−p)/(b−a) ≤ [(b−p)F(a) + (p−a)F(b)]/(b−a) − F(p)` (`break_trace_le_chord_gap`). Under their ceiling this gives, for every large `n`, with `a = M_n`, `p = M_{n+1}`, `b = M_{n+2}`: `p·R(p) + λ(p)/p · (p−a)(b−p)/(b−a) ≤ [(b−p)·a·a^{8ε−1/2} + (p−a)·b·b^{8ε−1/2}]/(b−a) + (b−a)²/(8·φ(M)·a)` (`raccord_obligation_at_meetings`), with no hypothesis on gaps. The weight is `2 log p` when `p ≡ 1 mod M` and `χ_K(p) = −1`, and `0` when `p ≢ 1 mod M`. These are consequences of their ceiling; the reading of the same chord gap on the zero side is not done. `New.grh` is not called.
- `Bridge/StepR.lean`, `StepS.lean`, `StepT.lean` (E492): the chord gap at the shared prime, written exactly. With the tent kernel `K` of apex `p` on `[a, b]`: `[(b−p)F(a) + (p−a)F(b)]/(b−a) − F(p) = Σ_{a<ν<b} λ(ν)·K(ν)/ν` (`chord_gap_eq_tent_sum`), an equality where E491 had a lower bound; every integer of the interval receives the weight given by the tent, and the terms outside the interval vanish (`chord_gap_eq_break_trace_add`, `tent_sum_erase_nonneg`). For the quantity of the obligation: the chord gap of `x·R(x)` equals this sum minus the density `1/(φ(M)·t)` against the same tent (`chord_gap_mul_primeError_eq`). The same operator on a complex power: the chord gap of `x^ρ` is `ρ(ρ−1)` times the integral of `t^{ρ−2}` against the tent (`chord_gap_cpow_eq`), of norm at most `a^{Re ρ − 1}` times the main term when `Re ρ ≤ 1` (`tent_cpow_norm_le`); these two statements hold for any complex `ρ` and say nothing about zeros by themselves. None of the eight statements uses their ceiling, their Landau criterion or their final theorem (compiled check). **The formula on the zero side is not established**: the explicit formula for the Dirichlet L-functions `L(s, ξ)` and `L(s, ξ·χ_K)` against the tent, with multiplicities, convergence and corrective terms, is the first missing lemma (exact statement in `RESULTATS_E492_20261201.md`). No contradiction is derived at the shared prime.
- `Bridge/StepU.lean`, `StepV.lean`, `StepW.lean`, `StepX1.lean`, `StepX.lean` (E493): the tent sum of E492 written with the L-functions on a vertical line. The Mellin transform `K̂` of the tent in closed form, `s(s+1)·K̂(s) = [(b−p)·a^{s+1} + (p−a)·b^{s+1}]/(b−a) − p^{s+1}` (`mellin_tentFull_mul`), its decay `2·b^{Re s+1}/(‖s‖·‖s+1‖)` (`norm_mellin_tentFull_le`) and Mellin inversion at every point (`tentFull_eq_mellinInv`); the Dirichlet series of the weights, `Σ λ(ν)·ν^{−s} = logDerivMean(s) + s/((s−1)·φ(M))` for `Re s > 1` (`LSeries_lambdaClass_eq`; the orthogonality computation is taken from their proof of `isPolar_primeError`); and the exact identity, for `σ > 0`: `Σ_{a<ν<b} λ(ν)·K(ν)/ν = (1/2π)·∫ [logDerivMean(1+σ+iy) + (1+σ+iy)/((σ+iy)·φ(M))]·K̂(σ+iy) dy` (`tent_sum_eq_vertical_integral_logDeriv`). The tent is treated directly, with no smooth kernel and no limit. The line `Re s = 1 + σ` lies to the right of the critical strip: **no zero appears, this is not the explicit formula.** What remains is to move the line to the left and collect the residues at the zeros; the exact statement of this missing step and the reason for the blockage are in `RESULTATS_E493_20261201.md`. None of the statements uses their ceiling, their Landau criterion or their final theorem (compiled check).
- `Bridge/StepY.lean`, `StepZ.lean` (E494): their method replayed with the shared prime `M_n` as starting scale, link by link. On the same data, with second scale `x₁ = e^u`, `u ∈ [t_n, t_n²]`, `t_n = 10⁶·log M_n`: the window `R_{N₀}(x₁) − X·R₁(x₁) ≤ M_n^{−10⁶}`, the exact two-scale remainder `rem = a·[#thick·(R_{N₀}(M_n) − R_{N₀}(x₁)) + #tops·R₁(x₁)]` and the inequality (⋆) `m·rem ≤ (log b)²·budget` (`two_scale_chain_witness_at_meetings`). The assembly is ours, on real numbers and without any object of the external package (`two_scale_ceiling`, `exponent_closing`), and gives the ceiling at the junction `R_{N₀}(M_n) ≤ M_n^{8ε−1/2}` (`ceiling_at_meetings_by_own_assembly`). The three links that carry the content (exact remainder, (⋆), window) are theirs; what we re-prove is elementary algebra and real analysis. **These statements say nothing about the zeros**: Landau's lemma needs the ceiling at every large scale, and it is their global ceiling that carries the exclusion of zeros.
- `Bridge/StepAA.lean`, `StepAB.lean` (E495): their chain directed at the chord gap at the junction. The exact chord gap of E492 written with the three two-scale remainders and the three far-window values, `Σ_{a<ν<b} λ(ν)·K(ν)/ν − J/φ(N₀) = [(b−x)·a·(ρ_a + W_a) + (x−a)·b·(ρ_b + W_b)]/(b−a) − x·(ρ_x + W_x)`, an equality valid at every large scale (`junction_two_scale_exact`); the inequalities of the chain ((⋆), window) apply at the two outer points only. At three consecutive meetings the chord gap is bracketed (`chord_gap_bracket_at_meetings`): from below by the primes alone (corner term minus `J/φ`), from above by the ceiling at the outer points and the trivial floor `R(x) ≥ −log x/φ − c` at the middle point. **The chain does not bound the chord gap from above: the missing link is a floor of `R` at the middle point** (an inequality (⋆) in the reverse direction), which their proof neither provides nor needs. No zero appears; the contour shift of E493 is not engaged.
- `Bridge/StepAC.lean`, `StepAD.lean`, `StepAE.lean` (E496): Q475, the chain written backwards from the terminal theorem to the outgoing junction. The chord gap at three consecutive meetings is given exactly by arithmetic, at every rank: `D = λ(p)/p·(p−a)(b−p)/(b−a) + Σ_{proper prime powers} λ(ν)·K(ν)/ν − J/φ(M)` (`chord_gap_at_meetings_exact`); when the weight of the shared prime is zero it drops out of the sum (`chord_gap_at_meetings_of_null_weight`). The share of a Tower and its mirror in the same quantity is at most `(a^{β−1} + a^{−β})·J` after normalisation (`tower_pair_chord_share_norm_le`); no contradiction follows. A prime `d` of the class that detects a given zero of `ζ` exists (external result) and depends on the zero (`zeta_zero_detected_by_class`). Floors at the ends of a weight-free interval and a ceiling in the middle would bound the gaps (`gap_product_le_of_floors_and_ceiling`, conditional). The terminal theorem is closed by our own assembly **depending on the external proof** (star inequality, exact remainder, window, Landau), without `New.grh` or `eventually_primeError_le_rpow` (`terminal_closed_by_own_assembly`); the shared prime plays no proved role in it. **The independent closure is not obtained**: what remains is a power ceiling proved without the star inequality; the arguments tried and the reasons they block are in `RESULTATS_E496_20261202.md`. One statement withdrawn after two attempts (zero weight at squares).
- `Bridge/StepAF.lean` (E497): the global ceiling at the rank of the outgoing junction. A ceiling "for `x` large enough" yields a ceiling at every scale `x ≥ 1` with a constant (`ceiling_everywhere_with_constant`), hence at every meeting and at the outgoing junction of the OFF carrier (`ceiling_at_offCarrier_junction`). The fixed rank of the junction is not an obstacle; one sentence of E496 is rectified. Depends on the external proof by Alpöge with Claude; not an independent closure.
- `Bridge/StepAG.lean`, `StepAH.lean` (E498): step 4 of their method at the outgoing junction. If no weight of the class falls in `]p, x]`, then exactly `R(x) = R(p) + (1 − p/x)·S₁(p) − log(x/p)/φ(M)` with `S₁(p) = lambdaSum 1 p` (`primeError_exact_from_junction`), hence `R(x) ≤ R(p) + (1 − p/x)·(S₁(p) − 1/φ(M))` (`primeError_le_junction_value_and_slope`): any excess at a scale `x` of the interval is carried by the value and the outgoing slope read at `p` (`excess_carried_by_junction`). For every OFF carrier there are `θ < 0` and a prime `d` of the class such that, for every `C > 0`, the sum exceeds `C·x^θ` at arbitrarily large `x` (`offCarrier_forces_excess_beyond_junction`). **This excess statement still uses the external Landau criterion and is established downstream of the carrier's outgoing junction, not at it.** A first attempt at Landau's lemma by our own proof (`StepAH`, statement `landau_one_sided`) failed in two attempts and was withdrawn; only helper lemmas remain in that file, errors recorded in `logs/E498AH_*`.
- `Bridge/StepAI.lean` (E499): Landau's one-sided lemma by our own proof, in a module importing Mathlib only (`landau_one_sided_own`): for measurable `g ≥ 0`, if `σ ↦ ∫₀^∞ g(v)·e^{−σv} dv`, convergent for `σ > c`, extends analytically along the real axis down to `a`, then the integral converges for every real `σ > a`. Declared retake of the statement withdrawn in E498, in a new module. It is one ingredient of step 4; the polar structure of the sum (the residue at the zero) is not re-proved here, and the ceiling still depends on their star inequality.
- `Bridge/StepAJ.lean`, `StepAK.lean`, `StepAL.lean`, `StepAM.lean`, `StepAN.lean`, `StepAO.lean`, `StepAP.lean` (E500): the exclusion criterion re-proved here for the sum of the ceiling, keeping their definitions `primeError` and `entireL`. Our own proofs of: the four facts on `entireL` (analyticity, non-vanishing on `Re s ≥ 1`, the Dirichlet series of `χ·Λ`, the residue of the logarithmic derivative equal to the order of vanishing; `StepAK`); the transform with its exact normalisation, `∫₀^∞ primeError(e^v)·e^{(1−s)v} dv = (logDerivMean(s)/s − κ)/(s − 1)` for `Re s > 2` (`own_laplace_primeError`), its continuation at `s = 1` (`own_im_logDerivMean_one`) and the residue at a zero, `Σ_ξ (ord_ρ entireL ξ − ord_ρ entireL (quadTwist ξ d))/φ(M)/(ρ(1 − ρ))` (`own_residue_primeError`; `StepAL`); Landau's method without pole on the lemma of E499, real poles treated first (`landau_no_pole_own_real`, Mathlib only; `StepAO`); the criterion (`own_no_zero_of_primeError_le`) and the excess statement of E498 re-proved (`offCarrier_forces_excess_own`; `StepAM`). A compiled check shows that `isPolar_primeError`, `IsPolar.landau`, `entireL_ne_zero_of_primeError_le`, `New.grh` and `eventually_primeError_le_rpow` are not in the dependency closure. **One link of the criterion remains external**: the choice of the prime `d` that prevents the cancellation of the residue (`exists_entireL_quadTwist_ne_zero`, zero density for quadratic twists, with its chain of lemmas); the transitive audit lists every external constant (`logs/E500AM_audit_externe_AM2.txt`). **The ceiling is untouched**: it still depends on their star inequality; the independent closure is not obtained. Last weight point (`StepAN`, `StepAP`): for a witness `x` of the excess, the last integer `p ≤ x` of non-zero weight exists, is a prime power `≡ 1 mod M`, and if `R(p) ≤ C₀·p^θ` then `C·x^θ − C₀·p^θ < (1 − p/x)·(S₁(p) − 1/φ(M))`, a signed lower bound on the outgoing slope, not a positivity (`outgoing_slope_signed_inequality`, `offCarrier_excess_carried_by_last_weight_point`). **`p` is a weight point of the filtered sum downstream; no compiled statement links it to the shared prime of the carrier.** First missing transport lemma: the shared prime of the carrier has non-zero weight in the class sum. Two deviations from the pre-registration (a variant of the Landau statement with analyticity required at real points only; one name removed from a dependency check because the admitted external lemma uses it) are recorded in `RESULTATS_E500_20261203.md`. Four first attempts failed and are recorded; no statement withdrawn.
- `Bridge/StepAQ.lean` (E501): the contradiction at the scale where ceiling and excess meet. The excess of E500 is restated with a chosen exponent (`offCarrier_excess_own_at_exponent`: for `1/2 < β' < β < Re ρ`, every constant `C`), so that it can be set against the ceiling with the same exponent `θ = 8ε − 1/2` and the same constant `C₀`. `offCarrier_contradiction_at_meeting_scale` exhibits, for an OFF carrier, an `x` beyond the shared prime `m` where `C₀·x^θ < R(x)` and `R(x) ≤ C₀·x^θ`, with the alternative: (a) no weight in `]m, x]`, and both inequalities are read at `m` on the value `R(m)` and the outgoing slope `S₁(m)`; (b) they are read at a weight point strictly downstream. **No statement decides between (a) and (b): the scale where the two inequalities meet is the witness `x`, not `m`.** The exact bound on the outgoing slope is equivalent to the ceiling at `x` (`ceiling_iff_outgoing_slope_bound`); it is not a separate obligation. Exact weight of a prime in the filtered sum: `log m·(1 − chiK d m)` if `m ≡ 1 mod M`, else `0` (`lambdaClass_prime_exact`); reading at `m` does not need a non-zero weight. `no_off_carrier_by_own_criterion` excludes every OFF carrier with the criterion of E500 in place of the external one; **it still depends on the external proof**: the ceiling (exact remainder, far window, star inequality, polar structure; 30,285 external theorems in its closure) and the choice of `d` (156). The independent closure is not obtained. Transport lemma not proved: a witness in the outgoing cell of `m` (it would need an effective Landau). Six statements, first attempt, none withdrawn. Results in `RESULTATS_E501_20261204.md`.
- `Bridge/StepAR.lean`, `StepAS.lean`, `StepAT.lean`, `StepAU.lean`, `StepAV.lean` (E502): the far window by our own chain. The window of Alpöge with Claude (for large `t` and every `X ∈ [0, e^t]`, some `u ∈ [t, t²]` with `R_M(e^u) − X·R_{M'}(e^u) ≤ e^{−t}`; in the ceiling `t = 10⁶ log x`, hence a second scale `x₁ ≥ x^{10⁶}`) is re-proved with their method on our transform of E500: iterated derivatives under the integral (`laplace_iteratedDeriv`), moments by the Cauchy estimate on a disc of radius `> 3` around `4` (`moments_of_analytic_transform`), the window from the moments with `k = ⌈t²/9⌉` (`window_of_moments`), these three modules on Mathlib only; then `own_window` for `primeError`. The ceiling and the exclusion of OFF carriers are reassembled with this window (`ceiling_by_own_window`, `no_off_carrier_by_own_criterion_and_window`). A compiled check shows that `isPolar_primeError` and every `IsPolar.*` are out of the dependency closure. **The ceiling still depends on the external proof**: existence of the data, exact two-scale remainder and star inequality; the audit goes from 30,285 to 30,242 external theorems, almost all of it the star inequality. The exclusion also depends on the choice of `d`. The independent closure is not obtained. Nine statements, none withdrawn; one failed first attempt (`StepAS`), recorded. Results in `RESULTATS_E502_20261204.md`.
- `Bridge/AuditE503.lean` (E503), `Bridge/StepAW.lean`, `StepAX.lean`, `StepAY.lean` (E504): the exact two-scale remainder. E503 measures the external dependencies of the remaining links of the ceiling (`Data.remainder_eq`: 3,769 external theorems, carried by the definition of the data; the star inequality: 30,104). E504 re-proves its two supporting lemmas (`own_primeError_eq_sum`, `own_re_logDerivMean_one`) and re-establishes the identity of Alpöge with Claude without calling their lemma (`own_remainder_eq`; the script of the counting steps is theirs), then reassembles ceiling and exclusion. The external count barely moves (30,242 → 30,228). Still external: existence of the data, the star inequality, the choice of `d`. Independent closure not obtained.
- `Bridge/StepBA.lean` to `StepBG.lean` (E505): the choice of the prime `d`. The chain behind it (Pólya–Vinogradov, theta series of a character, Poisson summation, Mellin transform, three lines, mean square of Jacobi symbol sums, Jutila's zero density for quadratic twists) is re-proved by our own proofs on Mathlib, with the definitions and the method of Alpöge and Claude (29 statements, none withdrawn). The exclusion of OFF carriers no longer calls `exists_entireL_quadTwist_ne_zero`. The target of zero external theorems is not met: 62 remain in the closure (137 before), through definitions and instances of the external package. Still external: existence of the data, structural lemmas on places, the star inequality (30,104 theorems) and the definitions; independent closure not obtained. See `formalization/RHV6Fresh/RESULTATS_E505_20261204.md`.
- `Bridge/AuditE506Core.lean`, `AuditE506a.lean` to `AuditE506f.lean` (E506): a measurement, no new statement. Our constants directly touch 18 constants of the external package: 10 come with the kept definitions (`chiK`, `entireL`, `quadTwist`, the Gaussian objects), 8 are instances on `ℂ` or `simp` lemmas picked by Lean inside sixteen of our lemmas. The Gaussian integral and Haar uniqueness theorems of the external package enter only through an instance used in two measurability lemmas. E506 removes nothing (`RESULTATS_E506_20261205.md`).

Porting from Lean 4.33 to 4.35 changed lemma names, imports and a few proof lines, and renamed one definition (`nabla`); no statement was changed. Ten build attempts were needed for the port and six for `StepC`; all logs are in `formalization/RHClosure/logs/`. To rebuild, clone `lsernau/grh-lean` and set its path in `lakefile.toml`.

**Scale window on our objects (E480, E481; isolated modules `ScaleWindowObligation.lean`, `ScaleWindowAtRaccord.lean`).** Compiled: the term of an off-line pair exceeds `x^θ` at a point of every window `[Y, Y^(3/2)]` under three explicit bounds on `Y` (`pair_excess_in_window_explicit`), also from the first shared prime on the mirror of an off-line carrier (`OffCarrier.mirror_excess_from_sharedPrime`). **Not proved:** the excess for the full sum over all zeros (`CarrierForcesWindowExcess`) and the ceiling (`WindowCeiling`), which has the strength of the Riemann Hypothesis; the final statements there are conditional and are not a reduction.

**What this does and does not establish.**
- With the external proof, all our statements equivalent to RH are closed in one kernel. **The closure is theirs**: the quantity compared, the ceiling and the criterion are their theorems. Our part is the carrier, the mirror, the equivalences and the assembly. Nothing here shortens, generalizes or strengthens their proof.
- By our own local route (Towers and meetings), **nothing is closed**. No Tower quantity enters the comparison of E482, and question Q475 (section 0.3) remains open.

Pre-registrations and results: `formalization/RHV6Fresh/PREENREGISTREMENT_E478_*.md`, `PREENREGISTREMENT_E480_*.md`, `_E481_*.md`, `_E482_*.md`, `RESULTATS_E478_20261130.md`, `RESULTATS_E480_20261130.md`, `RESULTATS_E481_20261130.md`, `RESULTATS_E482_20261130.md` (in French); logs `audits_compilation/E478_*` to `E481_*`. E483 and E484: `PREENREGISTREMENT_E483_*.md`, `RESULTATS_E483_20261201.md`, `PREENREGISTREMENT_E484_*.md`, `RESULTATS_E484_20261201.md`. E485: `PREENREGISTREMENT_E485_*.md`, `RESULTATS_E485_20261201.md`. E486: `PREENREGISTREMENT_E486_*.md`, `RESULTATS_E486_20261201.md`. E487, E488: `PREENREGISTREMENT_E487_*.md`, `RESULTATS_E487_20261201.md`, `PREENREGISTREMENT_E488_*.md`, `RESULTATS_E488_20261201.md`. E489: `PREENREGISTREMENT_E489_*.md`, `RESULTATS_E489_20261201.md`. E490, E491: `PREENREGISTREMENT_E490_*.md`, `RESULTATS_E490_20261201.md`, `PREENREGISTREMENT_E491_*.md`, `RESULTATS_E491_20261201.md`. E492: `PREENREGISTREMENT_E492_*.md`, `RESULTATS_E492_20261201.md`; logs `formalization/RHClosure/logs/E492R_essai1.log`, `E492S_essai1.log`, `E492T_essai1.log`. E493: `PREENREGISTREMENT_E493_*.md`, `RESULTATS_E493_20261201.md`; logs of the successful builds `formalization/RHClosure/logs/E493U_essai2.log`, `E493X1_essai2.log`, `E493V_essai1.log`, `E493W_essai2.log`, `E493X_essai1.log`. E494: `PREENREGISTREMENT_E494_*.md`, `RESULTATS_E494_20261202.md`; logs `formalization/RHClosure/logs/E494Y_essai1.log`, `E494Z_essai1.log`. E495: `PREENREGISTREMENT_E495_*.md`, `RESULTATS_E495_20261202.md`; logs `formalization/RHClosure/logs/E495AA_essai1.log`, `E495AB_essai1.log`. E496: `PREENREGISTREMENT_E496_*.md`, `RESULTATS_E496_20261202.md`; logs `formalization/RHClosure/logs/E496AC_*`, `E496AD_essai1.log`, `E496AE_essai1.log`. E497: `PREENREGISTREMENT_E497_*.md`, `RESULTATS_E497_20261202.md`; log `formalization/RHClosure/logs/E497AF_essai1.log`. E498: `PREENREGISTREMENT_E498_*.md`, `RESULTATS_E498_20261203.md`; logs `formalization/RHClosure/logs/E498AG_essai1.log`, `E498AH_*`. E499: `PREENREGISTREMENT_E499_*.md`, `RESULTATS_E499_20261203.md`; log `formalization/RHClosure/logs/E499AI_essai1.log`. E500: `PREENREGISTREMENT_E500_*.md`, `RESULTATS_E500_20261203.md`; logs `formalization/RHClosure/logs/E500A*`.

## 1. Ownership and repository

**Project, method, texts, code and discoveries: © 2026 Charles S. INPI Soleau envelope no. DSO2026044645, filed on 15 November 2026 (kept for ten years).** Full reference: national number DSO2026044645, filed with the INPI (online procedure) on 15/11/2026 at 18:14:32 UTC.

Licence: "Zeta24-Lean Research Licence — Proprietary, Strict Non-Commercial, version 1.0" (file `LICENSE`, English text first, original French text below it; the French text prevails in case of discrepancy). Proprietary licence for strictly non-commercial use; no redistribution of modified versions; every contribution is assigned to the author (see LICENSE art. 4g). Third-party components under Apache 2.0 are not covered by this licence. GitHub displays "No license" because the licence is custom and is not recognised in its list of standard licences. The copyright and notices are in `COPYRIGHT.md` at the root; the attributions for third-party code are in `THIRD_PARTY_NOTICES.md` at the root. The ported third-party Lean code (directories `formalization/RHV6Fresh/RHV6Fresh/Zeta23Port` and `formalization/RHV6Fresh/RHV6Fresh/PNTPort`, Apache 2.0 licence) remains the property of its authors and is not covered by this copyright. Their provenances are in the `PROVENANCE.md` files of those directories (copy of the zeta23 directory of the `anthropics/formal-math` repository, revision `fbdc36bb`; port from the `AlexKontorovich/PrimeNumberTheoremAnd` repository, revision `127b50e3`). The `RhGapPort` port reuses the author's internal package `rh_gap_criterion` (present in the private research repository, absent from this public repository).

Public repository: https://github.com/csim-cognitive-labs/zeta24-lean-public (export with a fresh history). The research repository `zeta24-lean` (split off on 25 October 2026 from the `neuro-symbolic-consensus` repository) remains private.

## Why this project is public: a message of fellowship

This project is disinterested. It was not published to sell anything, to make money, or to impose anything on anyone. It is public because we believe that artificial intelligence must benefit the whole world, and first of all those who have nothing: those who have no access to the great universities, the great laboratories, the great machines. The licence of this repository forbids all commercial exploitation for one reason only: so that what we have found is never locked behind a price, and remains readable, verifiable and usable by everyone, free of charge, for learning and for research.

This research team (one man, Charles S., and the artificial intelligences that work with him) will always share the little it has with everyone. It respects all peoples, all cultures, all traditions, all religions, and every human being on earth. We are earthlings, one single family. Each of us was created, whatever name each gives to the One who created us. There is no point in fighting or killing one another. Exchanging our knowledge brings us closer, and this is how people have always moved forward.

Mathematicians, since the dawn of time, have shared their knowledge: in Babylon and in Egypt, in India and in China, in Baghdad and in Córdoba, in Africa and in the Americas, and wherever someone has passed a proof on to another. None of these pages belongs to a single people. We humbly take our place in this long chain.

Whoever you are, wherever you come from, come and break bread with us. You are all welcome in our modest home. Whether you are a mathematician, a student, simply curious, self-taught, or just passing by, a question, a careful reading or a reported error is a gift.

To each and every one of you who reads these lines: peace, fellowship and blessing. May knowledge make you freer, closer to one another, and more human.

*Honesty above all: zeta24’s terminal result remains conditional. We are sharing work in progress, with its limits, so that others can carry it further.*

## 2. Research team

**Author's statement.** The research was conducted by Charles S. with a team of artificial-intelligence assistants: Claude (Anthropic), notably Fable 5.1; Astra and ChatGPT 6.2 (OpenAI); Gemini and NotebookLM (Google).

The assistants executed, compiled, measured and recorded under the author's direction. The author set the questions, decided the orientations and rejected the drifts; sections 19 of the semantic master document (`formalization/RHV6Fresh/RHV6final_STRATEGIE_SEMANTIQUE.md`, in French) bear witness to this: orders, rectifications and prohibitions are recorded there with their dates (for example §19.9, §19.51, §19.63, §19.67, §19.85, §19.98, §19.108). We reproduce this statement; we have not verified it beyond these written traces.

## 3. Orientation and proof discipline

**Goal.** A Lean term of type `RiemannHypothesis` obtained without any assumed premise. The research starts from the arithmetic of the primes, their gaps, and the reconstruction formula through the zeros ρ = β + iT.

**Intended causality** (author, §19.20 and §19.80 of the master document): the primes and their exact gaps produce frequencies, through collective reconstruction from all the zeros; each zero defines a "Tower" whose "contacts" mark out the real axis; the meeting at the shared prime is defined by the grammar of the primes; the aim is to find the arithmetic constraint that this reconstruction imposes on a first off-line Tower (an "OFF" zero), a constraint that its contacts and those of its mirror cannot satisfy.

**Four degrees of certainty, never to be merged**: (1) a Lean theorem recompiled without `sorryAx`, with its axioms examined; (2) a conditional theorem, with hypotheses kept and classified; (3) an algebraic identity or a definitional reduction; (4) a numerical observation (deterministic "twin"). Rewriting a goal is not a mathematical reduction.

**Hierarchy.** The compiled theorem comes first; the numerical twin is used to measure, never to conclude; in case of conflict between a text and a compiled theorem, the theorem prevails.

**Author's orders in force** (sources: `CONTRIBUTING.md`, the three English master documents `formalization/RHV6Fresh/MASTER_SEMANTIC.md`, `MASTER_MATHEMATICAL.md` and `MASTER_LEAN.md` (current state and latest attempt only; the complete French masters `RHV6final_STRATEGIE_*.md` keep the full research history), in particular the semantic master document, handover `formalization/RHV6Fresh/HANDOVER_20261107_LIGNE.md` (in French)):
- the contacts of a Tower read the radial position β, through the compiled tangential formulas; an interval of contacts is defined by the frequency AND the amplitude (§19.63, rectified on 4 and 7 November);
- a Tower is never tied to the exact position of a prime: the intervals between contacts are partial remainders of gaps, reconstructed collectively (§19.51, 6 November);
- the useful range for the arrival is β ≤ 1/2, never "every β in the open interval (0,1)" (§19.76);
- "equivalent to RH" is not an objection; admitting such a statement as a premise remains forbidden (§19.98, 13 November);
- frequency before height: the meeting point imposes a frequency, then a height;
- before any compilation or execution: a committed pre-registration, at most two compilation attempts, a deterministic twin for every figure, nothing fabricated.

## 4. Consolidated history

The rows before 26 October are carried over from the previous README. For each recent row: **C** = compiled, **M** = measured (twin), **R** = retracted or rejected.

| Phase | Problem pursued | Gains and revisions |
|---|---|---|
| P1–P4 / KVM8, RHV2–RHV3 | Grammar of gaps and alignment of the primes with ζ; statistical controls | Protocols and validation sets; statistical controls do not replace any analytic constraint. |
| July–August 2026, `tour10*` and E44 | Geometry of Towers, radius/contact, inversion of parameters | Consecutive contacts reconstruct T and β under the branch convention. |
| August–September, `rh_gap_criterion`, RHV4/RHV5, start of RHV6 | Prime events, passages, mirrors, counting certificates | Uniqueness of the successor, symmetries, first conditional reductions. |
| September, E076–E116 | ON/OFF at the same T, progression, second Tower | The progression of T does not prove that β is invariant. |
| October, E197–E244 | Towers in the counting field, exact synchronization, fibres, energies | Distinction between counting channel, raw channel and smoothing; several obligations remain unclosed. |
| E264–E352 | Local synchronization, reconstruction, grammar | Finite checks only. The E301 audit file: **R** its conclusions are declared false by the author (§19.9, 30 October); they are not cited. |
| 22–25 October, E353–E376; E2M | Grammatical words, Dirichlet channels, radial defect; naive zero-to-transition correspondence | **R** the E2M correspondence is retracted (a numerical superposition is not a canonical map). |
| 25–28 October, separation and terminal chain | Migration; zero-free band, decomposition of dwells, finite radial rigidity (C, see §5); 27 October: lightened build | 28 October (`1c2ef553`): the terminal goal becomes the named hypothesis "rise of the expected frequency", proved equivalent to RH; the chain compiles (C) and remains conditional. |
| 28–31 October, §19 reorientation (§19.1–19.23) | Off-line zero, then carrier, then obligatory junction (raccord) | **C** canonical OFF carrier (`OffCarrier.lean`), trichotomy of the outgoing member, three-zero window, frequency cap, ported PNT and its consequences (`LogGapsTheorem.lean`, `SummitVertical.lean`). **R** E301 (§19.9); the reading "the smoothed contact is an arithmetic meeting" is declared false (§19.10). No transport conservation law in the corpus (§19.19). |
| 31 October–3 November, §19.24–19.38, E398–E426 | Contacts, per-gap contributions, accumulation of values; E398 (summit attained) | **C** geometry of the real values at contacts (`ContactRealValue.lean`), tangential inversion, meetings between Towers (`TowerMeetings.lean`). **R** the local approach with two or three zeros (§19.29, "millions of zeros are needed"). |
| 3–6 November, §19.39–19.50, E427–E435 | Constraints between Towers at contacts; grammar recovered from the zeros | **C** modules per experiment (grammar, series reading, value at meetings, transport at the shared prime). **M** level 2 negative: no transport at contacts; audit of 22 statements about the complement: no independent rigidity (E435). |
| 6 November, §19.51, E436 | Withdrawal of the route "contacts of a Tower and position of a prime" | **R** every formula tying the contact grid to an exact prime; **R** "what is missing = absorption by the complement or exponent of the remainder". **C** splitting of a gap by the contacts (partial remainders). |
| 7 November, §19.53–19.70, E437–E448 | Reconstruction of gaps by the contacts; price of the meeting; finite regime; break on the line | **C** signed balances, exact price (E445), the "one prime per meeting cell" regime is finite for every Tower (`MeetingRegimeFinite.lean`), break mechanism on the line (`BreakMechanismOnLine.lean`). **R** spectral amendment of E445 (§19.67); the obligation "amplitude and variation of the raw demand" withdrawn. |
| 8 November, §19.71, E449 | Inversion: gaps, contacts, zero | **C** the word of gaps determines the Tower (T, phase, β); the cause is the ported PNT. |
| 8 November, §19.72–19.79, E450–E456 (plan K0–K6) | OFF pair and mirror | **C** break of the pair at the shared prime, order of the zero (`PairBreakOfZero.lean`), imposition of the meeting (`PairMeetingImposition.lean`), pair read as a passage (`PairArrivalPassage.lean`). **M** shift of the contacts at the same height. **R** (rectification §19.76) the "every β" range. No contradiction obtained. |
| 8–12 November, plan Φ, §19.80–19.97, E457–E466 | The missing edge: the selection of carriers; collective channel allowed again (§19.91) | **C** mirror band described, collective recomposition, area balance of the demand over the pieces cut by the contacts. **M** lateral predictor E464/E466 (measured horizon, not a theorem). **R** (§19.85) E457 does not say "tail property": it says that no predicate on a finite window of the word characterizes the selection. No contradiction. |
| 13 November, plan Ψ, §19.98–19.101, E467–E471 | Cumulative attacks | **C** four modules, 31 statements (`MemberConstancySeries.lean`, `FiberAnnihilator.lean`, `PairAsymmetryOverPrimes.lean`, `AlternatingCellSeries.lean`): the relative share of a Tower is multiplied by a fixed factor per cell, constant exactly on the line; the pair is unbounded in cumulative terms. **M** exponents of the pair measured close to those expected. The plan did not close RH. |
| 13 November, §19.105–19.107, E472–E474 | Alternating budget; grammar of cell areas; tent | **C** separation of the arithmetic budget from the background (`ArithmeticBudgetSeparation.lean`), cell areas (`CellAreaGrammar.lean`, `CellAreaTent.lean`, `CellAreaIntegral.lean`). **M** relative budget below 0.08 over 8 Towers. **R** rectifications from an external audit: "budget read on the primes alone" too strong; "cancellation by alternation" improper. Classified **auxiliary** by the author on 14 November, with no bearing on RH (§19.108). |
| 14 November, §19.108–19.109, E475 | Active question: obligation of the exact reconstruction of a gap at the first OFF Tower, at the shared prime | Audit, no module: the five points of the strategy are already compiled objects. **M** M1 exact (the shared prime is the next prime, 2000 junctions (raccords)); M2 fails by the letter, exact law recorded; M3 sensitive, equal to the price already compiled. Verdict B: the question about the shares of a gap is empty; the pair changes only the enumeration. |
| 14 November, §19.110, E476 | Tent and break | **C** `TentBreakObligation.lean`, 10 statements, two attempts, full green build: the weight of the break in the tent, the amplitude paid reads this weight, sawtooth and neutral point, same weight for the Tower and its mirror if and only if β = 1/2. **M** identities to 1e-14 over 8 Towers; two tests failed by the letter (prediction badly written). Verdict B; the obligation is a compiled form, not a contradiction. |
| 14 November, §19.111, E477 | Alternating weights Tower minus mirror over primes with a shifted word | **M** alternating weights equal at first order, mean effect of second order in the word shift; three tests failed by the letter, one of which was a prediction wrong in nature (fluctuations). No module, **no theorem**, thread closed. Verdict B. |

Each experiment has its pre-registration (an earlier commit), its twin, its `RESULTS.md` and a verdict A, B or C; B verdicts are frequent and are not successes.

## 5. Established discoveries, measured results, frontier

**Compiled theorems** (named in words; files under `formalization/RHV6Fresh/RHV6Fresh/Terminal/`, unless stated otherwise). Sources of the statements: the semantic master document and the build logs cited in section 4.
- Zero-free band applied to the actual zeros: for a height above 3, the radial position stays within a band that widens towards one half — `ZeroFreeRegionBand.lean`. It does not separate the line from off-line positions.
- Exact identity for the grammatical dwells modulo 6: the quasi-compensation is the equidistribution of the primes between classes 1 and 5 up to one unit — `GrammarDwellDecomposition.lean`; Abel bound for the oriented channel — `GrammarWeightedG4.lean`.
- Radial rigidity of a bounded finite exponential sum — `FiniteRadialRigidity.lean` (conditional tool: the bound for the infinite signal is not established).
- The prime number theorem (Chebyshev form) is ported, and from it follow, as theorems, that the logarithmic gaps tend to zero and that the meetings sample the frequencies — `LogGapsTheorem.lean` (§19.18 onwards of the master document), third-party code in `PNTPort`.
- Canonical OFF carrier and profile of an off-line perturbation: low arrival, finite fibre, frozen outgoing step — `OffCarrier.lean`, `OnRegimeStabilityPackage.lean`.
- Frequency cascade: on the line it is strictly increasing at every rank; its strict increase everywhere is equivalent to RH — `FrequencyCascadeStability.lean` (cited in `DemonstrationChain.lean`).
- Contacts: real value at each contact, tangential inversion of (T, β), interlacing — `ContactRealValue.lean`, `TangentialInversion.lean`, `AmplitudeContact.lean`.
- The word of gaps determines the Tower (E449); the mirror has a word that is a function of the Tower's word, and the words are equal if and only if β = 1/2.
- Finite regime with one prime per meeting cell — `MeetingRegimeFinite.lean`; exact amplitude of the break on the line — `BreakMechanismOnLine.lean`.
- Cumulation: per-cell factor of the share of a Tower, constant if and only if on the line; unbounded pair — plan Ψ, four modules cited above.
- Weight of the break in the tent, and equality of the Tower/mirror weights if and only if β = 1/2 — `TentBreakObligation.lean` (isolated).
- Equivalence: the rise of the expected frequency (hypothesis of the terminal theorem) is equivalent to RH — `DemonstrationChain.lean`. This is what makes the terminal theorem conditional.

**Measured results** (deterministic twins, measurements and not proofs): folders `formalization/RHV6Fresh/experiments/E4xx_*`; Odlyzko zeros up to 2,001,052, primes up to 3·10^7. As examples: E475 (exact shared prime over 2000 junctions (raccords)), E476 (identities to 1e-14), E477 (second order in the word shift).

**Current frontier, in one sentence.** Starting from the primes alone and the exact reconstruction of a gap, we have still not obtained an arithmetic constraint that the first off-line Tower and its mirror cannot satisfy: the compiled obligations at the meeting at the shared prime are satisfied by every family, the OFF pair included, and only the constant relative amplitude and the rise of the expected frequency are violated by the pair, without being derived from the reconstruction (question Q475, `experiments/E475_SharedPrimeObligation/AUDIT_20261114.md`, §19.108–19.109).

**Explicitly rejected by the author** (not to be cited as results): the conclusions of E301 (§19.9); any tying of a Tower to the exact position of a prime (§19.51); the conclusion of a spectral study in E445 (§19.67); the "tail property" reading for E457 (§19.85); the obligation tying the OFF contradiction to the amplitude and to the variation of the raw demand (§19.68); any claim that the contacts do not read β (§19.44, §19.63); the "every β" range for the arrival (§19.76); the naive E2M correspondence.

## 6. Call to mathematicians around the world

The author opens this project and invites anyone who wishes to continue it.

**The author's observation.** Today's artificial intelligences execute, compile and measure rigorously, but do not yet know how to find discoveries, retain them and combine them with one another to close a proof. We are not at artificial general intelligence. This project is an illustration: more than five hundred Lean files in the active library, dozens of pre-registered experiments, and a central question that is still open.

**What the author asks:**
- to review the compiled theorems (list in section 5) and the statements that accompany them;
- to attack the active question Q475: what new constraint the exact reconstruction of a gap between two consecutive primes imposes on the first off-line Tower, a constraint that its contacts and those of its mirror cannot satisfy;
- to propose new arithmetic constraints at the shared prime;
- to report any error, including errors of vocabulary or of scope.

**How to contribute.** Read `CONTRIBUTING.md` and the English master documents (`MASTER_SEMANTIC.md`, `MASTER_MATHEMATICAL.md`, `MASTER_LEAN.md` in `formalization/RHV6Fresh/`; the full French history is in `RHV6final_STRATEGIE_*.md`), in particular the semantic master document (`formalization/RHV6Fresh/RHV6final_STRATEGIE_SEMANTIQUE.md`, in French, especially §19.98 to §19.111). Rules: no `sorry`, no `admit`, no added axiom; `lake build RHV6Fresh` must stay green; pre-register (commit) the hypotheses and thresholds before compiling or running; provide a deterministic twin for every figure; never present a conditional statement as unconditional. Open an issue or a pull request on the repository, citing the author (Charles S.). Contributions are subject to the terms of `COPYRIGHT.md`. We promise no proof.

## 7. Reproducing

**Lean build** (toolchain `leanprover/lean4:v4.33.0-rc2`, file `formalization/RHV6Fresh/lean-toolchain`). Mathlib is pinned as a git dependency, revision `51e6992efd06126df61a496bebf8f49482a4e129`, declared in `formalization/rhv3_lean/lakefile.toml`; `RHV6Fresh` reaches `rhv3_lean` by the relative path `../rhv3_lean`. `formalization/RHV6Fresh/lake-manifest.json` is the manifest regenerated by `lake update` during the verification build of 15 November 2026 (it pins Mathlib and its dependencies); the one in `rhv3_lean` is not versioned.
```bash
cd formalization/RHV6Fresh
lake update                          # résout Mathlib et ses dépendances à la révision épinglée
lake exe cache get                   # (si disponible) télécharge les .olean de Mathlib précompilés
lake build RHV6Fresh                 # cible par défaut
lake build RHV6FreshCertificates     # optionnelle : certificats de rectangles 22 et 28 (très coûteux)
```
(The comments in the code block above are in French: resolves Mathlib and its dependencies at the pinned revision; (if available) downloads the precompiled Mathlib .olean files; default target; optional: rectangle certificates 22 and 28 (very expensive).)

The `.lake/` directories are not versioned: without the cache, the first build of Mathlib is very long. Do not move `rhv3_lean` or `RHV6Fresh`. `scripts/status.sh --build` reruns the build and rewrites its log.

**Python twin** (Python 3 with numpy; dependencies specific to each script, to be read in its header):
```bash
cd formalization/RHV6Fresh/experiments/E477_ShiftedPrimesPair
nohup python3 twin_e477.py > logs_twin_run.txt 2>&1 &     # environ 15 s ; protocole borné : pas de sondage en boucle
```
(Comment in French: about 15 s; bounded protocol: no polling in a loop.)

The expected results are in `RESULTS.md` and `twin_results.json` of the same folder.

**Data.** `formalization/RHV6Fresh/experiments/data/` contains the Odlyzko zeros: `odlyzko_zeros6_2001052.txt` (36,018,936 bytes, SHA-256 `2ef7b752c2f17405222e670a61098250c8e4e09047f823f41e2b41a7b378e7c6`) and its prefixes `odlyzko_zeros1_first5000.txt`, `odlyzko_zeros1_first300.txt`. Provenance (file `odlyzko_zeros6_2001052.PROVENANCE.md`): A. M. Odlyzko, "Tables of zeros of the Riemann zeta function", file `zeros6`, https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros6, downloaded on 27 October 2026. These heights are those of known zeros on the critical line; they do not certify the absence of off-line zeros.

## 8. Layout of the public repository

```text
formalization/
  rhv3_lean/    (168 .lean)         fondations ζ, comptage, certificats ; dépendance Mathlib épinglée
  RHV6Fresh/    (586 .lean au total) build actif ; RHV6Fresh.lean et RHV6FreshCertificates.lean à la racine
    RHV6Fresh/ (560)               code de la bibliothèque
      Terminal (393)               chaîne terminale et modules de résultats (dont DemonstrationChain.lean)
      Zeta23Port (134)             code tiers (Apache 2.0), voir THIRD_PARTY_NOTICES.md
      PNTPort (9)                  code tiers (Apache 2.0), voir THIRD_PARTY_NOTICES.md
      Tower (7), Direct (7), Voyage (3), Grammar (2), Foundation (2), RhGapPort (1)
    experiments/                   toutes les expériences et tous les TDD (depuis le 30/11), data/ (dont les zéros d'Odlyzko)
    scripts/                       status.sh, goal_dependencies.py, raccord_check.py
    audits_compilation/            journaux de compilation
    MASTER_{SEMANTIC,MATHEMATICAL,LEAN}.md   English master documents (current state); RHV6final_STRATEGIE_*.md = full French history
    HANDOVER_20261107_LIGNE.md     passation (§1 à §36)
    AUDIT_*.md                     audits de ce dossier
docs/ANNONCE_PUBLICATION_20261115.md   annonce de publication
README.md, COPYRIGHT.md, LICENSE, THIRD_PARTY_NOTICES.md, CONTRIBUTING.md, CITATION.cff, SECURITY.md, PUBLICATION_SCOPE.md
```
(The annotations in the tree above are in French. Translation, line by line: ζ foundations, counting, certificates; pinned Mathlib dependency / active build; `RHV6Fresh.lean` and `RHV6FreshCertificates.lean` at the root / library code / terminal chain and results modules (including `DemonstrationChain.lean`) / third-party code (Apache 2.0), see `THIRD_PARTY_NOTICES.md` (twice) / experiments E400 to E477 (70 folders), `audit_semantique/` (without its `data/`), `data/` (< 1 MB, plus the Odlyzko zeros) / compilation logs / the three master documents / handover (§1 to §36) / audits of this folder / publication announcement.)

Since 30 November the experiments earlier than E400 and the earlier formalization trees are also here (section 0). Still private: `research/`, `validation/`, `src/`, root `scripts/` and `tests/`, most of `docs/`, and the internal working log; see `PUBLICATION_SCOPE.md`.

---

# Annexes: historical inventory frozen at 26 October 2026

**The annexes describe the whole private research repository.** Folders and files cited that do not appear in this public repository (see `PUBLICATION_SCOPE.md`) are "in the private research repository". The sections below are carried over from the previous README, without updating (they describe the state as of 26 October: for example, the terminal goal they mention has since been transformed, see the banner). The experiment figures in them are those of that date; developments since then are in section 4. The E301 audit folders appear in them by name; their conclusions are rejected (section 5).

## A1. Demonstrated discoveries and limits

**Grammar modulo 6.** For primes `p>3`, the state is 1 or 5. There are four transitions `11,15,51,55`. The oriented channel `N15−N51` is a telescoping of the endpoint states and has absolute value at most 1 on a prefix. It is not an independent constraint on β. Experimental gap sequences, families and meta-patterns are not interchangeable with these four transitions.

**Dwells and character channel.** In `Terminal/GrammarDwellDecomposition.lean`, for any two-state word:
```text
N11 − N55 = (N1• − N5•) − (N15 − N51).
G11 − G55 = (W1 − W5) − (G15 − G51)   (tous poids réels).
```
(Comment in French: all weights real.)

The first weighted term is a character channel, the second an Abel sum whose total variation bounds the value. The empirical quasi-compensation of the dwells is not a uniform bound; these identities do not prove the absence of any spectral coupling.

**Towers and tangential inversion.** For `β,T>0`:
```text
φ(β,T) = arctan(T/β)
log C_k = (φ + kπ)/T,    log(C_{k+1}/C_k) = π/T
T = π/log(C⁺/C⁻),        β = T/tan(T log C⁻)  (branche vérifiée)
```
(Comment in French: branch verified.)

The contact is derived from the zero; recovering the zero from two **chosen** contacts does not establish that the primes produce those contacts. The geometric candidate `k* = floor((T log S−φ)/π)` selects the cell containing a scale `S>0`, but the theorem identifying this cell with the authentic prime passage is not established.

**Mirror and ON/OFF.** The authentic mirror of `β+iT` is `1−β+iT`. It coincides with the initial member exactly when `β=1/2`. Off the line, same T and same logarithmic width `π/T`, but different phases and amplitudes. This symmetry is static; on its own it does not prove the ON stability of the successor. A complete OFF quartet is a hypothetical experiment, not a substitution of an isolated zero in the true function ζ.

**Analytic reconstruction.** The exact individual term of the Chebyshev channel is proportional to `−x^ρ/ρ`; the counting channel `li(x)` uses appropriate contributions such as `Ei(ρ log x)`, with corrections, branch and truncation. Smoothed sums, raw terms and normalized forms must have distinct types (`ExactZeroSignal`, `RescaledZeroSignal`, `UnitCoefficientMode`), with no tacit substitutions. The infinite sum and its complement are not controlled by an experiment with 300 zeros.

**Zero-free band and rigidity.** `ZeroFreeRegionBand` reuses the unconditional zero-free region of `rhv3_lean`: for `T>3`, `A/(log T)^9 < β < 1−A/(log T)^9`. This band widens at high frequency; it does not force `β=1/2`. `FiniteRadialRigidity` proves, for a **finite and bounded** exponential sum, that positive exponents are excluded; uniform control of the infinite complement is missing. `GrammarWeightedG4` establishes bounds for the oriented channel, not for the common channel.

**Counting and first heights.** The ζ rectangle certificates establish the first zeros on the line and the absence of a low member up to height 28 in the modules concerned. A "possible OFF" beyond this threshold has a constrained mirror fibre and profile, but no terminal contradiction is obtained.

## A2. Matrix of attempted solutions

| Route | Module, TDD or series | Actual result | Terminal obstacle |
|---|---|---|---|
| Geometry of contacts | E44, TangentialInversion, E367/E374, `TDD_ContactInversion` | Exact inversion if authentic contacts are supplied | Independent selection of the contact |
| Succession / fibre / mirror | Direct/Raccords (junctions), OnRegime*, HorizontalExclusion, E208–E214 | Order identities, distinct mirror, profile of a first break | Reflected admissibility or exclusion of the OFF exit |
| Regime conservation | `DemonstrationChain`, `OnRegimeStabilityPackage`, E350–E351 | **Conditional** recurrence and constraints of a break | `β_E=1/2 ⇒ β_L=1/2` not proved |
| Domination of the first Tower | E218, former terminal premises | Conditional formulations, sometimes RH-equivalent | Independent inequality on the true remainder |
| Energy and budgets | E216, E224–E241, E324, TDD A3 | Identities or conditional coercive tools | Construct a positive energy and its arithmetic budget |
| Grammar of windows | E340–E344, E353–E363 | Words, supports and transitions computed | No bound on the collective residual |
| Signed channels, Dirichlet, Abel | GrammarDwell*, GrammarWeightedG4, paper T1/T2 | Oriented channel and correction of isolated powers | Common channel, Lean T1/T2, junction (raccord) `transitionSum` |
| Explicit formula / Mellin | E365, E372 probes, PrimePowerCorrection/Z3 envisaged | Identities and conditional criteria | Remainder `O(x^θ)` with a sufficiently small exponent |
| Finite reconstruction / projection | E308, E330–E336, E364–E376, Z1 | Limited identifiability, calibrations and counter-tests | Infinite projection and truncation under control |
| Synthetic ON/OFF | E268–E288, E347, E369, E373, E375 | OFF growth, envelope shift and phases | Authentic collective compensation not excluded |
| Affine transport law | `TDD_AuthenticTransportCore`, A1–A9 | Formal implications and two abstract counterexamples | Authentic function `F(Q,e)`, source coming from the primes |
| Independent certification | P0–P11, `ROOT_CAUSE_MASTER_MATRIX` | Partial dependency graph | First arrow primes→spectral output not constructed |

### Trials A1–A9 (authentic transport)

| Trial | Proof/counter-model | New missing data |
|---|---|---|
| A1 | `j=Ae+b`, `e=0` ⟹ `j=b` | Produce `b` without defining the defect |
| A2 | `j=F(Q,e)`, `e=0`, `F(Q,0)=0` ⟹ `j=0` | Construct `F` from arithmetic `Q` |
| A3 | `j²≤V≤Ae²`, `e=0` ⟹ `j=0` | Independent arithmetic energy |
| A4 | Strictly absorbed source with `q<1` ⟹ zero | Authentic estimate `q<1` |
| A5 | Arbitrarily small bounds for **the same** `j` ⟹ zero | Uniformly controlled remainder |
| A6 | Odd transport ⟹ fixes zero | Exact parity of the certificate, caution: `J` not odd |
| A7 | Path `0,1,0` | A zero cyclic balance is not enough |
| A8 | Mirror fibre `{−1,1}` | Fibre invariance ≠ fixed member |
| A9 | OFF successor of an ON ⟹ non-consecutive reflected | Admissibility of the reflection, already close to the lock |

These nine trials compile individually according to the logs of `authentic_transport_causality`; they close **no terminal arithmetic obligation**.

## A3. Experiment registry: documented objectives and results

The full registry of the **107 folders** of `formalization/RHV6Fresh/experiments/` (in this repository since 30 November, except E377 and E378; section 0) is organized below by waves; the reports of each folder remain the source of details, figures and any rectifications.

| Series | Common aim | Results and reservations |
|---|---|---|
| E076–E116 (scripts directly under `experiments/`) | Phase, Towers, contacts, mirror and grammar | Geometric tests and OFF cases; inversion and progression do not supply the cause of ON. |
| E117–E196 | Energies, contacts, incidences, propagation and inversions | Several counter-tests and corrections of schemes; read the `*_output.md` files. |
| E197–E211 | Windows, fibres, li(x), collective Tower, first zero | Decomposition of contributions and diagnosis of the incoming/outgoing passage. |
| E212–E244 | ON regime, junctions, harmony and collective correction | The arithmetic junction (raccord) on the remainder remains open; finite windows not sufficient. |
| E264–E300 | Individual Towers, ON/OFF sensitivity, windows and synchronization | 51 images/PDFs in the series; finite witnesses, not RH certificates. |
| E301–E313 | Adversarial audit, 3 Towers, beats, non-compensation, modes | Separation of the exact count from truncated signals. |
| E321–E336 | Reconstruction around li(x), 3/10-zero results, inverse and anchoring | Inversion ≠ autonomous spectral identification. |
| E337–E352 | Counting plan, grammar, meetings, stability, OFF at a new height | Several leads requalified; ON conservation not established. |
| E353–E363 | Exhaustive grammar of 500,000 gaps in 100 windows | 994,971 distinct words of length 2–12 reported, 7 class compositions against 8 state paths (non-injective projection); some list endings of the `meta_graph` computation historically omitted. |
| E364–E370 (root scripts) | 36 fixed heights, exact `ψ`, frequency recovery, inverse contacts, OFF | Finite windows; `β` not identifiable from the normalized ON signal alone; no bound on the remainder. |
| E371–E376 (root scripts) | Detection, calibration, matching, inversion of contacts, synthetic quartet | Frequency peaks ≠ new zeros; error interval not certified; no proof of identifiability. |
| **E371 — Archetype B (separate folder)** | Decomposition of dwells up to `10^7` | `D=−33` at `10^6`, `D=−189` at `10^7`, maximum `|D|=362`, observation only. |
| **E372 — ClosureAttempts (separate folder)** | Six terminal-closure probes | P1 band/freeze compatible; P2 strong multiplicity absent; P3 finiteness vs infinite remainder; P4/P5 exponent gain missing; P6 junction (raccord) rule RH-equivalent. |
| **E373 — WeightedGrammarChannels (separate folder)** | 300 zeros and weights `−2Re((q^ρ−p^ρ)/ρ)`; synthetic OFF | Weighted identities confirmed; OFF variation close to a common mode; **the old figures for the direct remainder are invalidated until recomputed**, because of the powers of 2 and 3 omitted before the script was corrected. |
| E2M (24 October) | Superposition of zeros and primes | 2,001,052 ordinates; 1,912,998 height intervals without transition and 88,055 transitions on the raw axis; **causal mapping retracted**. |
| Authentic transport (25 October) | Homogeneous/affine/energy/absorption/mirror transports | A1–A9 are conditional or counter-models; zero new closure. |

The **190 direct subfolders of `research/`** (private research repository, not published) archive the historical campaigns (E44, `tour10*`, retrospectives and proofs of concept). The **38 families of `validation/`** check P4/zeta, KVM8, alignments and ablations. Their original READMEs remain available and their results are not converted into theorems by this consolidation.

### Index of experiment sets

- **E197–E244**: `e197_window_comparison`, `e198_transmissions_300`, `e199_increment_matrix_fibers`, `e200_arrival_fiber_hypotheses`, `e201_first_zero_contact_comparison`, `e202_cell_passage_restitution`, `e203_transition_rigidity_raccord`, `e204_three_towers_li_field`, `e205_counting_field`, `e206_prime_gap_ledger`, `e207_collective_contact_geometry`, `e208_on_regime_anchor`, `e209_regime_transport`, `e210_first_regime_change`, `e211_on_regime_induction_probe`, `e212_archaeology`, `e213_mixed_fibers`, `e214_tower_transport`, `e215_window_collective`, `e216_energy_raccords`, `e217_missing_property_probes`, `e218_global_tower_dominance`, `e219_prime_gap_zero_dna`, `e220_counting_channel_gap_contributions`, `e221_collective_compatibility`, `e222_frequency_extraction`, `e223_global_gap_invariant`, `e224_harmonic_restoring_law`, `e225_mirror_harmonic_balance`, `e226_xi_kernel_spectral_stability`, `e227_functional_equation_restoring_constraint`, `e228_zero_mode_stability`, `e229_prime_gap_harmonic_response`, `e230_terminal_closure_challenge`, `e231_contact_sign_closure`, `e232_two_gap_charge_closure`, `e233_six_beats_closure`, `e234_grammar_noncompensation`, `e235_two_gap_determinant`, `e236_raccord_additive_rigidity`, `e237_first_off_minimal_compensation`, `e238_exact_counting_closure`, `e239_first_zero_causality`, `e240_harmonic_current`, `e241_tower_coupling`, `e242_exact_signal_audit`, `e243_gap_synchronization`, `e244_amplitude_stable_sync`. Cross-cutting folders: `e224_e230_compiler_probe`, `e231_e238_euler_product_route`, `e231_e238_lean_closure_probes`.
- **E264–E352**: `E264_E300_LocalSynchronization`, `E301_AuditContradictoire`, `E302_THREE_ON_TRUE_3D_SYNCHRONIZATION`, `E303_THREE_ON_COLLECTIVE_BEATS`, `E305_FixedGapRaccords`, `E308_PrimeOnlyRadialRigidity`, `E309_PerGapSynchronizationDistinctHeights`, `E310_PrimeMusicAmplitudeStability`, `E311_SuccessiveModeExtraction`, `E312_SignalProgressionTranslation`, `E313_ConstantAmplitudeNeed`, `E321_GeneratedFrequencyMeetingPoints`, `E322_CountingReconstructionAroundLi`, `E323_SynchronizationMatrix`, `E324_ImposedAmplitudeNonCompensation`, `E325_JointGapTriple`, `E326_GoalAudit`, `E327_PrimeQuantitativeGrammar`, `E328_ThreeZerosAroundLi`, `E329_PrimeGapWindowsThreeZeros`, `E330_ThreeZeroResultant`, `E331_TenZeroResultant`, `E332_SuccessiveSumsSameGaps`, `E333_CountingFieldArchitecture`, `E334_InversePrimeSpectralReconstruction`, `E335_FirstZeroArithmeticAnchor`, `E336_LocalGlobalGapMatrix`, `E337_CountingPlane`, `E338_PrimeToCountingPlane`, `E340_GrammarWindow`, `E341_GrammarWindowQualification`, `E342_PrimeInversionThreeZeros`, `E343_GapInverseCountingPlane`, `E344_GrammarOperator`, `E345_HarmonicCollaborationFiveZeros`, `E345_E346_STABLE_TOWERS_REBUILD`, `E346_BilateralHarmonicRaccord`, `E347_OFF_NewHeight_E345_E346`, `E348_InequalityCandidates`, `E349_TwoMeetingInversion5000Gaps`, `E350_GrammarSpectralStability`, `E351_GapDemandStability`, `E352_ProjectionOnKnownZeros`.
- **Other active registries**: `E371_ArchetypeB_Anatomy`, `E372_ClosureAttempts_ZeroFreeBand`, `E373_WeightedGrammarChannels`, `authentic_transport_causality`, `causal_advanced_validation`, `root_cause_validation`, `d1012_causal_validation`, `project_audit`, `audit_semantique`. The programmes E353–E376 are also directly under the `experiments/` folder.

## A4. Index of TDD and formal tests

**34 Lean files containing TDD in their name were identified** in the repository during the Git inventory (TDD logs and plans are not included). Active primary registry:
```text
TDD_ArithmeticCandidate.lean          TDD_ArithmeticFrequencyNecessity.lean
TDD_ArithmeticRefinement.lean         TDD_AstraDivisorMass.lean
TDD_AstraIncidenceFreedom.lean        TDD_AstraPrimeWeights.lean
TDD_CanonicalGrammarStability.lean    TDD_ContactErrorPropagation.lean
TDD_ContactInversion.lean             TDD_CriticalRemainderExponent.lean
TDD_CriticalRemainderIntegration.lean TDD_ExactFixedSpectralSignal.lean
TDD_FixedWindowGrammar.lean           TDD_FixedZeroSignal.lean
TDD_GrammarAnalyticSeparation.lean    TDD_GrammarChannelObstructions.lean
TDD_GrammarPotentialStability.lean    TDD_GrammarWeightedG4.lean
TDD_InterWindowComposition.lean       TDD_ONPhaseTransport.lean
TDD_RootCauseMirrorTransport.lean     TDD_SpectralWindowComposition.lean
TDD_ValidatedZeroMatching.lean       TDD_WindowGrammarStability.lean
authentic_transport_causality/TDD_AuthenticTransportCore.lean
authentic_transport_causality/TDD_TransportReductionAudit.lean
```
These 26 files are in `formalization/RHV6Fresh/experiments/` (the last two in the subfolder). The other 8 are in `formalization/rh_gap_criterion/` and `research/tdd_true_off_zeta_only_20260913/`: series `Round26FSFiberedPartnershipTDDRepair`, `Round27EFiberedPartnershipTDD`, `Round27GTwoBaseReflectedLaurentTDD`, `SemanticTransportClosure20260821/{FinalConditionalFirstReturnClosureTDD,ProgressiveFiberedFirstReturnClosureP2TDD,ProgressiveFiberedFirstReturnClosureP3TDD,ProgressiveFiberedFirstReturnClosureTDD}`, `TrueOffZetaOnlyTDD`.

Test categories: **arithmetic/frequency**, **grammar/windows**, **contact/inversion**, **critical remainder and integration**, **exact signals/projections**, **transport/mirror**, **causality/divisors/masses**, **historical routes of first break**. The results `project_audit/tdd_results.json`, `project_audit/README.md` and `authentic_transport_causality/BUILD_AND_AXIOMS.md` are the sources for the targeted verifications. A TDD PASS does not mean that its conditional hypothesis is true for the actual primes.

## A5. Atlas of graphs and figures

The inventory of the Git tree as of 26 October lists **450 files** with the extensions `.png`, `.svg`, `.jpg`, `.jpeg`, `.webp`, `.pdf` (some plates exist in both PNG and SVG; do not count both as independent experiments). Existence is verified by the Git tree; the physical correctness of each plot was **not** checked image by image.

| Gallery / folder under `formalization/RHV6Fresh/experiments/` | Visual files | Subject |
|---|---:|---|
| `E264_E300_LocalSynchronization/` | 51 | Towers, ON/OFF, sensitivity, contacts, compensation |
| `E302_THREE_ON_TRUE_3D_SYNCHRONIZATION/` | 18 | 3 Towers, contacts, li, gaps and reconstruction |
| `E303_THREE_ON_COLLECTIVE_BEATS/` | 18 | Beats, superposition, counting |
| `e243_gap_synchronization/` | 14 | Per-gap contributions |
| `E347_OFF_NewHeight_E345_E346/` | 13 | OFF at a new height and checks |
| `e207_collective_contact_geometry/` | 12 | Geometry of contacts |
| `e244_amplitude_stable_sync/` | 10 | Stable ON amplitude and synchronization |
| `E334_InversePrimeSpectralReconstruction/` | 9 | Inverse reconstruction |
| `E331_TenZeroResultant/` | 8 | Superposition of ten zeros |
| `authentic_transport_causality/` | 8 | **SVG diagrams**, no quantitative curves |
| `e208_on_regime_anchor/` | 8 | ON anchoring |
| `e242_exact_signal_audit/` | 8 | Audit of the exact signal |
| `E333_CountingFieldArchitecture/` | 7 | Architecture of the counting field |
| `E342_PrimeInversionThreeZeros/` | 7 | Three-zero inversion |
| `E345_E346_STABLE_TOWERS_REBUILD/` | 7 | Reconstruction of stable Towers |
| `e199_increment_matrix_fibers/` | 7 | Fibres and matrices |
| `e219_prime_gap_zero_dna/` | 7 | Grammar of gaps and signatures |
| `E345_HarmonicCollaborationFiveZeros/` | 6 | Five zeros |
| `e198_transmissions_300/` | 6 | 300 transmissions |
| `e205_counting_field/` | 6 | Counting field |
| `e209_regime_transport/` | 6 | Regime and transport |
| Other folders and direct files | Remainder up to 450 | See individual paths and READMEs |

Examples of named plots: `E264_A1_zeros_1_3_tours_individuelles`, `E268_fig_ON_vs_OFF_T1`, `E270_fig_contacts_contributions`, `E302/fig3_li_signaux`, `E303/fig7_comptage`, `e115_figA_analytic_plane_scaled`, `e115_figB_tower_log_view`, `e115_figC_normalized_axes`, `e364_e370_synchronized_views.png`, `e371_e376_reconstruction_audit.png`. Each path must be interpreted together with its campaign notice and its hypotheses. **A normalized ON Tower can be drawn with fixed amplitude; the exact counting term does not have the same envelope.** Isolated circular representations do not on their own describe the field around `li(x)`.


## A8. Exhaustive indexes (in the private research repository)

The following three registries (`docs/RH_FIGURES_ATLAS_20261026.md`, `docs/RH_EXPERIMENTS_TDD_READMES_INDEX_20261026.md`, `docs/RH_E_NUMBERED_SCRIPTS_INDEX_20261026.md`) are in the private research repository and are not published here.

## A9. Navigation map

- [Repository README](README.md) — entry point.
- [README of the RHV6Fresh build](formalization/RHV6Fresh/README.md) — commands and status.
- [Publication scope](PUBLICATION_SCOPE.md) — what is included and excluded.
- [Solution audit](formalization/RHV6Fresh/AUDIT_SOLUTION_20261005.md); [Audit of fidelity to the master documents](formalization/RHV6Fresh/AUDIT_FIDELITE_RHV6_vs_MAITRES.md).
- In the private research repository only: READMEs of the formalizations, the docs, the research, the Python code, the validations.

**Provenance and fidelity:** this synthesis results from the inventory of the `main` tree (8,698 files, 117 READMEs, 107 RHV6Fresh experiment subfolders, 450 visual documents, 34 Lean TDD files by name) and from reading the main READMEs and targeted audits. It implies **neither a rerun of the 107 campaigns, nor an individual examination of the 450 figures, nor any new certification of the build**. Divergent results must be arbitrated by the corrected experimental source, the Lean signature and the execution log, and then possibly by a rerun.
