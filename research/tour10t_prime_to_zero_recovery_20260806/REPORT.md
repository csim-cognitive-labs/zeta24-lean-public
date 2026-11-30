# Tour 10T Report — recovering ζ zero ordinates from primes only

All numbers below are read directly from `summary.json`, `runtime.json`, and
the sealed CSVs in this directory; none are asserted without a file to back
them.

## Stage 5

Sealed files: `recovery_seal_stage5.json`, `recovered_zeros_unvalidated_stage5.csv`
(identical content to the plain `recovery_seal.json` /
`recovered_zeros_unvalidated.csv`, which hold the stage-5 run).
Validated: `recovered_zeros_stage5.csv`, `summary_stage5.json`.

- **5 / 5 recovered**, `tol = 0.082373` rad.
- Errors (rank 1..5): `0.001855, 0.001026, 0.001006, 0.000314, 0.002693`.
- **Max abs error: 0.002693**, median: 0.001026.
- Stability (float64 vs longdouble D(u) precision run): all 5 ranks stable
  to `< 2e-5` rad (see `stability_across_precisions` column of
  `recovered_zeros_unvalidated_stage5.csv`).
- Internal (least-squares) residual RMS: 3.1098 (the 5-frequency model does
  not, and is not expected to, explain all of `O(u)`'s variance — many
  higher zeros beyond rank 5 still contribute measurably to `O(u)` at
  `sigma=0.03`; an oracle fit using the first 10 well-separated frequencies
  drops the residual further, confirming this is expected under-fitting by
  design, not a bug).
- Wall time: 2.74 s, peak RSS 279 MB, 99% CPU, 1 worker.

## Stage 100

Sealed files: `recovery_seal_stage100.json`,
`recovered_zeros_unvalidated_stage100.csv`. Validated:
`recovered_zeros_stage100.csv`, `summary_stage100.json`.

- ESPRIT (matrix-pencil) model order 1500 on the `sigma=0.004` grid
  (31,031 samples) found **54 genuine candidates** (amplitude-filtered,
  `n_genuine_esprit_candidates_found = 54`), NOT 100. Per the task's explicit
  rule, **no synthetic/evenly-spaced frequency was ever substituted** for the
  missing 46 — the CSV honestly contains exactly 54 rows.
  (An earlier internal run DID pad the missing ranks with synthetic
  evenly-spaced initial guesses that survived nonlinear refinement into a
  plausible-looking but fabricated frequency list; this was caught during
  review, discarded, and the pipeline code (`run_recovery.py`) was fixed to
  never pad. The discarded run's wall time is disclosed in `runtime.json` for
  honesty about total compute spent; its numbers are not used anywhere else
  in this report.)
- Matching by rank (no permutation, no dropping) against the 54 checked
  ranks: **22 / 54 recovered** within `tol = 0.080993` rad.
- **First unrecovered rank: 23.**
- Max abs error over the 54 checked ranks: **93.16** rad (this large value
  is a downstream effect of ranks 1-22 being followed by a *gap* — i.e. one
  or more true zeros the pipeline never found a candidate for — after which
  every later recovered_rank is compared against the WRONG certified rank by
  construction of the by-rank rule; it is not a per-frequency estimation
  error).
- Restricting to the exact, uninterrupted PREFIX (ranks 1-22, before the
  first gap): max abs error **0.009379**, median abs error **0.001725**.
- Stability (float64 vs longdouble D(u), only 3 refinement iterations
  affordable at this scale): max abs diff over the 54 ranks = **0.393** rad,
  i.e. NOT uniformly stable to the requested tolerance at this compute
  budget — the higher-rank refinements (rank > ~20) had not fully converged
  in either precision run when the 900 s stage-100 compute cap forced a stop
  at `max_nfev=6` (primary) / `max_nfev=3` (stability pass).
- `n_von_mangoldt_entries = 1,000,664` (1,000,000 primes + 664 higher
  prime powers `p^k, k>=2, p^k<=15,485,863`).

### The exact first limiting cause (verified, not asserted)

The census stops at the millionth prime, `X_max = 15,485,863`, which forces
`u_hi_full = log(X_max) = 16.555438`. Combined with the boundary-truncation
correction found during the mandatory unit-check (section 4b of
`PREREGISTRATION.md`, margin `10*sigma`), the STAGE-100 usable window is

```
u_hi_eff = 16.555438 - 10*0.004 = 16.515438
window   = u_hi_eff - u_lo = 16.515438 - 1.0 = 15.515438
```

giving a Fourier/Rayleigh frequency-resolution floor of

```
2*pi / window = 6.283185 / 15.515438 = 0.404963  (rad)
```

This IS a hard, census-derived ceiling on frequency resolution, and it is
verified below to be the *ultimate* bound on how many ranks this method
could ever separate as `gamma` grows (spacing between adjacent zeros shrinks
roughly like `2*pi / log(gamma/(2*pi))` — the classical average-spacing law
— so eventually, at large enough `gamma`, that spacing drops below the
0.404963 floor and NO window of this length can resolve individual zeros
there, regardless of algorithm).

However, checking this ratio at the ranks actually in play shows the
Rayleigh floor is **NOT** what caused the stage-100 break at rank 23:

| gamma (approx, this rank's region) | avg. zero spacing (classical law) | spacing / Rayleigh-floor |
|---|---|---|
| ~14  (rank 1)  | 7.75 | 19.1x |
| ~30  (rank ~4) | 3.98 | 9.8x |
| ~93  (rank ~22, the break point) | 2.33 | 5.8x |
| ~241 (rank 100, the target)      | 1.72 | 4.3x |

Even at the rank-100 target the true zeros remain **4.3x** more separated
than the window's Rayleigh floor demands, and at the rank-23 break point
they are **5.8x** more separated. So the window-length ceiling, while real
and eventually binding for high enough rank, is not yet binding anywhere in
the first 100 zeros — it does not explain the observed failure at rank 23.

**The actual first limiting cause is a numerical/algorithmic one**: at
`sigma=0.004` the Gaussian damping `exp(-sigma^2*gamma^2/2)` is so weak that
several hundred zeros (not just the target 100) contribute non-negligibly to
`O(u)` (confirmed directly: an oracle fit using the first 100 well-separated
frequencies only reduces `O(u)`'s residual variance by about half — RMS
27.17 to 13.53 — meaning roughly as much unmodeled signal comes from zeros
beyond rank 100 as from ranks 1-100 combined). Separating ~54 genuine
frequencies out of that dense superposition requires an ESPRIT model order
large enough to span the full active bandwidth (empirically, order 700 only
recovered 51 genuine candidates with large gaps; order 1500 recovered 54,
still with gaps starting at rank 23); pushing the order further to close
those gaps scales at least like `O(order^2 * N)` for the Hankel-SVD step
(order 1500 already cost 149 s for the SVD/pencil step alone on this
31,031-sample grid) and was not reachable within the stage-100 compute cap.
This is a **resolution limit of the matrix-pencil/ESPRIT method under a
finite-order, finite-time budget when the true signal contains far more
active frequencies than the target rank count**, not a Fourier/Rayleigh
window-length limit and not a sign or normalization bug (both POLE/ARCH
algebra and the D(u) fast-vs-direct cross-check were independently verified
during the unit-check step to machine/near-machine precision, see
`PREREGISTRATION.md` section 4b and `prime_zero_recovery.py` self-tests).

## Negative controls (run on the stage-5 pipeline)

**Control A — 15 smallest primes (3, 5, 7, ..., 53) replaced by their own
square `p -> p**2`** (same list length; corrupts which integers get treated
as prime powers in the von Mangoldt sum):

| | clean | corrupted (Control A) |
|---|---|---|
| internal residual (RMS) | 3.1098 | **4.7543** |
| ranks recovered (of 5) | 5 | **0** |
| first unrecovered rank | none | **1** |
| max abs error | 0.002693 | **13.28** |

Clear, total degradation: the corruption injects a spurious low-frequency
candidate (near `gamma≈0.85`) that displaces every genuine rank by one
position under the by-rank matching rule, and the internal residual rises
53%.

**Control B — all prime powers `p^k, k>=2` dropped (primes-only von
Mangoldt sum)**:

| | clean | corrupted (Control B) |
|---|---|---|
| internal residual (RMS) | 3.1098 | **3.5969** |
| ranks recovered (of 5) | 5 | 5 |
| max abs error | 0.002693 | **0.013156** |
| median abs error | 0.001026 | **0.002184** |

Milder but still clear and measurable degradation: still 5/5 recovered
(the 664 dropped entries are a 0.066% perturbation of the 1,000,664-entry
von Mangoldt sum), but max error grows ~4.9x and median error ~2.1x, and
the internal residual rises 16%.

**These are controls, not proof.** They demonstrate the method is sensitive
to the correctness of the prime-power data as required, nothing more.

## Test suite

`tests/test_tour10t_prime_to_zero_recovery.py` — 9 tests, anti-leak
(forbidden literals, AST-level import/call checks for zeta-evaluating
routines, no manifest path references), independence-from-manifest
(imports and builds Lambda correctly with the manifest file provably
absent), and seal-hash integrity. **All 9 passed** (`pytest -q` exit 0,
see the transcript reported alongside this run).

## Summary of files

- `PREREGISTRATION.md` — written and finalized (including the boundary
  correction found by the mandatory unit-check) before any zero comparison.
- `prime_zero_recovery.py`, `run_recovery.py` — recovery pipeline, prime-only,
  fixed to never pad missing ranks with synthetic frequencies.
- `validate_recovery.py` — the only file that opens the manifest.
- `recovered_zeros_unvalidated.csv` / `recovery_seal.json` /
  `recovered_zeros.csv` — the stage-5 result (plain names).
- `recovered_zeros_unvalidated_stage5.csv` / `recovery_seal_stage5.json` /
  `recovered_zeros_stage5.csv` — identical stage-5 result, explicitly named.
- `recovered_zeros_unvalidated_stage100.csv` / `recovery_seal_stage100.json` /
  `recovered_zeros_stage100.csv` — the stage-100 result (54 genuine rows).
- `summary.json` — both stages plus both controls.
- `runtime.json` — wall time / peak RSS / CPU / worker count per stage.

---

## CORRECTIVE ROUND (2026-08-06, later same day)

### Diagnosis and fix

The original stage-100 run used `sigma=0.004`, chosen only from a
Nyquist/damping heuristic, not from a tail-energy budget. That left zeros
far beyond rank 100 carrying the majority of `O(u)`'s energy (verified
independently from the classical, unconditional Riemann-von Mangoldt
density alone, no manifest, no zero table — see `PREREGISTRATION.md`
section 11.3, which reproduces the coordinator's numbers to within
numerical-integration tolerance: `Gamma_100=236.853` vs `236.64`,
`tail/target=0.834` vs `0.826` at `sigma=0.004`). This was a **parameter**
problem, not a data limit.

Fix: preregistered (section 11.4, written and finalized BEFORE any
corrective-round validation) a ladder of `sigma` values chosen by the a
priori criterion `tail_mass(sigma)/target_mass(sigma) < 0.05` at each rung's
own classical `Gamma_R`, together with matching `du` (Nyquist/3), ESPRIT
`order` (scaled from the classical zero count up to the damping cutoff), and
`band`.

### Ladder results (preregistered sigma, validated by rank, no fabrication)

| R (target) | sigma | ESPRIT order | genuine candidates found | internal residual (RMS) | n_recovered / n_checked | first unrecovered rank | max abs error | median abs error | tol | wall time |
|---|---|---|---|---|---|---|---|---|---|---|
| 5   | 0.075 | 40  | 6   | 0.0616 | **5/5**     | none | 0.001153 | 0.000105 | 0.084877 | 1.01 s |
| 10  | 0.050 | 70  | 13  | 0.1107 | **10/10**   | none | 0.001521 | 0.000307 | 0.083467 | 1.03 s |
| 25  | 0.028 | 150 | 29  | 0.1844 | **25/25**   | none | 0.004433 | 0.000136 | 0.082265 | 2.05 s |
| 50  | 0.017 | 350 | 58  | 0.3214 | **50/50**   | none | 0.008844 | 0.000171 | 0.081677 | 10.69 s |
| 100 | 0.010 | 600 | 113 | 0.5588 | **100/100** | none | 0.002482 | 0.000104 | 0.081307 | 77.19 s |

Every rung recovered its full target in order, validated by rank against
the certified manifest, with no gap and no unrecovered rank. The internal
residual at R=100 fell from **19.86** (old `sigma=0.004` run) to **0.5588**
(new `sigma=0.010` run) — the dramatic drop predicted by the tail-budget
fix. No candidate frequency was ever synthesized, padded, evenly spaced, or
substituted from the manifest anywhere in this round; `run_recovery.py`
asserts `len(output_rows) <= n_genuine_esprit_candidates_found` at every
rung (see `run_ladder_rung` in `run_recovery.py`), and this assertion never
fired.

Banded deflation (step 3 of the corrective-round instructions) was **not
needed** — every rung closed cleanly on the first attempt with the
preregistered a priori sigma, so no rung reached the fallback branch.

### Verdict

**A. 100/100 recovered in order and validated**, at every ladder rung
(R = 5, 10, 25, 50, 100), all within the 900 s hard cap per rung (max
observed: 77.19 s at R=100), well inside the ~45 min corrective-round
compute budget.

### Test suite (rerun after the corrective round)

`tests/test_tour10t_prime_to_zero_recovery.py` — 9 tests. **All 9 passed.**
