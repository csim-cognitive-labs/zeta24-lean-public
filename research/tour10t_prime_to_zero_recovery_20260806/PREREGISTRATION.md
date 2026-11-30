# Tour 10T — Preregistration: recovering ζ zero ordinates from primes only

Date: 2026-08-06
Branch: assistant/global-prime-law-audit

## 1. Data source

Single permitted input file:
`/opt/NeuroSymbolicModel/validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json`

`json.load(...)["primes"]` = flat list of the first 1,000,000 primes, 2 .. 15485863 (verified: `len(primes) == 1000000`, `primes[0] == 2`, `primes[-1] == 15485863`).

`X_max = 15485863`.

## 2. Von Mangoldt construction

For every prime `p` in the census and every integer `k >= 1` with `n = p**k <= X_max`:
  `Lambda(n) = log(p)`.

For `k=1`: all 1,000,000 primes qualify (all `<= X_max` trivially).
For `k=2`: need `p <= sqrt(X_max) ≈ 3935.5` -> primes up to 3935.
For `k=3`: need `p <= X_max**(1/3) ≈ 249.0`.
For `k>=2` generally: need `p <= X_max**(1/k)`.
Expected extra entries beyond the ~1,000,000 primes: on the order of
`pi(sqrt(X_max)) + pi(X_max**(1/3)) + ... ≈ 550 + 54 + 17 + 7 + ... ≈ 630-700`
(much smaller than the "~3,400" figure sketched in the task prompt as a rough
order of magnitude; the exact count is reported at runtime and is not
pre-committed beyond "small compared to 1e6, positive, matches independent
brute-force count of prime powers <= X_max built from the SAME prime list").

## 3. Method — Weil explicit formula, Gaussian test function

As specified in the task. Even test function on the "s = 1/2 + ir" line:
  `G_sigma(x) = exp(-x^2/(2 sigma^2)) / (sigma sqrt(2 pi))`
  `g_u(t) = G_sigma(t-u) + G_sigma(t+u)`
  `h_u(r) = 2 cos(r u) exp(-sigma^2 r^2 / 2)`

Prime side (data-dependent):
  `D(u) = 2 * sum_{n=p^k<=X_max} Lambda(n) * n^{-1/2} * G_sigma(log n - u)`
(both lobes included for exactness, even though for u > 0, sigma small the
`t+u` lobe contribution at `log n` is negligible).

Analytic terms (zero-independent):
  `POLE(u) = h_u(i/2) + h_u(-i/2) = 2*[cos(i u/2) + cos(-i u/2)] * exp(-sigma^2 (i/2)^2/2)`
  Since `cos(i u/2) = cosh(u/2)` and `exp(-sigma^2 (i/2)^2 / 2) = exp(sigma^2/8)`:
  `POLE(u) = 4 * cosh(u/2) * exp(sigma^2/8)`  (algebra verified symbolically below in
  the library self-test).

  `ARCH(u) = -g_u(0) log(pi) + (1/(2 pi)) * int_{-inf}^{inf} h_u(r) * Re psi(1/4+ir/2) dr`
  Computed via one real-FFT-based cosine transform of
  `W(r) = Re psi(1/4 + i r/2) * exp(-sigma^2 r^2/2)` on a fixed fine r-grid,
  reused for every u on the u-grid (NOT quad-per-sample).

Zero-side oscillation:
  `O(u) = POLE(u) + ARCH(u) - D(u)`

## 4. Frequency extraction

Hankel-matrix / matrix-pencil (ESPRIT-style) harmonic retrieval on `O(u)`
sampled uniformly in `u`, using numpy SVD only (no new dependency). Refine
each candidate with `scipy.optimize.least_squares` fitting
  `4 * sum_k a_k cos(gamma_k u + phi_k) exp(-sigma^2 gamma_k^2/2)`
to `O(u)`, with `a_k, phi_k, gamma_k` free, initialized ONLY from ESPRIT
output. Keep only real, positive frequencies inside the searched band.
Sort ascending -> recovered gamma list.

## 4b. Preregistered correction found during the mandatory unit-check (step 2
of the execution order), BEFORE any zero comparison

The task's step 2 explicitly requires unit-checking `O(u)` for boundedness
before touching any zero data, and fixing sign/normalization errors by that
self-check alone. Doing so surfaced a genuine boundary-truncation effect (not
a sign error): at `u` within a few `sigma` of `u_hi = log(X_max)`, the
Gaussian lobe `G_sigma(log n - u)` needs prime-power mass on BOTH sides of
`n = e^u`, but the census only supplies `n <= X_max`, so `D(u)` loses close to
half its true value there and `O(u)` blows up like `POLE(u)` (confirmed both
in the fast histogram-convolution `D(u)` AND in a brute-force direct sum, so
it is a data-edge effect, not an implementation bug). Fix, fixed BEFORE any
zero comparison: trim the working window on the right by a safety margin of
`10*sigma`:
  `u_hi_eff = log(X_max) - 10*sigma`.
For STAGE 5 (`sigma=0.03`) this trims `0.3` off a `15.56`-long window
(worst case); for STAGE 100 (`sigma=0.004`) it trims `0.04`. Both are
negligible losses of usable window and the trimmed `O(u)` is confirmed
`O(1)`-bounded and oscillatory (see step 2 self-check log). This correction
is recorded here, in the preregistration, exactly as the task's execution
order requires, and applies to `u_hi` used in section 5 below (all grids use
`u_hi_eff` in place of the raw `log(X_max)`).

## 5. Parameters (fixed before running)

- `u_lo = 1.0`, `u_hi = log(15485863) = 16.55563...` (exact prime data covers
  the whole window with zero truncation error since `X_max = exp(u_hi)`).
- STAGE 5 (target `gamma <= ~35`): `sigma = 0.03`, grid step
  `du <= sigma/8 = 0.00375`.
- STAGE 100 (target `gamma <= ~240`): `sigma = 0.004`, grid step
  `du <= sigma/8 = 5e-4` (~31k samples over the window).
- ESPRIT model order: `2 * (#targeted frequencies) + margin`
  (stage 5: order ~16; stage 100: order ~240).
- Two working precisions for `D(u)`: float64 and mpmath `mp.dps=30`.
  Stability = max |gamma difference| between the two precision runs, per rank.

## 6. Ordering rule

Recovered gammas are reported strictly ascending by value (no external
labelling, no permutation against any external list).

## 7. Success / tolerance criterion (fixed BEFORE validation)

Rank `k` counts as RECOVERED iff
  `|gamma_recovered(k) - gamma_certified(k)| <= tol(k)`
with
  `tol(k) = max(5e-4, 10 * dU_res)`,
  `dU_res = (2*pi / (u_hi - u_lo)) / 50`.

`u_hi` here is `u_hi_eff` (section 4b) since that is the ACTUAL window used
for extraction. Numeric values (window = `u_hi_eff - u_lo`):
  STAGE 5:   window = 16.255438... - 1.0 = 15.255438...,
             `2*pi/window = 0.411875...`, `dU_res = 0.0082375...`,
             `tol = max(5e-4, 0.082375) = 0.082375` (rad).
  STAGE 100: window = 16.515438... - 1.0 = 15.515438...,
             `2*pi/window = 0.404932...`, `dU_res = 0.0080986...`,
             `tol = max(5e-4, 0.080986) = 0.080986` (rad).
`tol(k)` is rank-independent within a stage because the window length is
fixed for every rank in that stage. This is a CONSERVATIVE tolerance derived
purely from the Fourier resolution limit of a finite window of length
`u_hi_eff - u_lo` (classical Rayleigh-type criterion, 1/50 of the natural
resolution unit as a safety margin dividing further into a fine
sub-resolution), NOT from any observed recovery error. The exact per-stage
value is written verbatim into `summary.json`.

## 8. Time cap and workers

`WALL_CLOCK_LIMIT_SECONDS = 1200` per experiment run (per CLAUDE.md
discipline: 1800/1200 ceiling; here we use the 1200s hard stop given by the
task instructions). `MAX_WORKERS = 7` (task instruction cap; CLAUDE.md
allows up to 8 but the task explicitly caps at 7). Numeric libraries forced
mono-thread via `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
NUMEXPR_NUM_THREADS=1` before any heavy numerics.

## 9. Validations

- `PYTHONPATH=. venv/bin/python -m pytest tests/test_tour10t_prime_to_zero_recovery.py -q`
  must pass (anti-leak, seal-hash, and independence checks).
- Recovery scripts (`prime_zero_recovery.py`, `run_recovery.py`) must not
  import/call any zeta-evaluating routine, must not read the manifest or any
  file with a `gamma` column, and must not contain the forbidden height
  literals.
- The manifest is opened ONLY by `validate_recovery.py`, only AFTER the seal
  is written and hash-checked.

## 10. Negative controls (run after the main result, not before)

- **Control A**: corrupt the prime multiset by replacing a handful of primes
  with nearby composites of equal count (order-preserving positions are
  irrelevant since Lambda is built from the multiset, not position) — this
  changes which `n` get a nonzero `Lambda`. Report degradation of internal
  residual (least-squares fit residual) and loss of recovered ranks vs the
  main (uncorrupted) result. This is a CONTROL, not a proof.
- **Control B**: drop all prime powers with `k>=2` from the von Mangoldt sum
  (primes only, `k=1`). Report degradation the same way. This is a CONTROL,
  not a proof.

Both controls are expected, and required, to show clear degradation relative
to the main run; if they do not, that itself will be reported factually.

---

## 11. CORRECTIVE ROUND (2026-08-06, later same day) — sigma chosen by a priori tail-budget criterion, BEFORE any validation

### 11.1 Diagnosis carried over

The stage-100 run (section above) used `sigma=0.004` for a target of 100
zeros. That `sigma` was chosen only from the Nyquist/damping heuristic in
section 5, not from a tail-budget criterion, and left the Gaussian damping
`exp(-sigma^2*gamma^2/2)` so weak that zeros far beyond rank 100 still
contributed a large share of `O(u)`'s energy, forcing ESPRIT to separate a
much richer superposition than the target rank count. This is a PARAMETER
choice, not a limit of the prime data.

### 11.2 A priori sigma-selection criterion (fixed BEFORE any run in this
corrective round; uses ONLY the classical, unconditional Riemann-von
Mangoldt smooth counting-function asymptotic — no zero table, no manifest,
no primes)

Classical smooth counting function (standard, unconditional asymptotic):
```
N(T) = (T/2*pi) * log(T/(2*pi*e)) + 7/8
```
For a target rank `R`, solve `N(Gamma_R) = R` for `Gamma_R` (root-find).

Classical smooth zero density (its derivative), clipped to 0 below `2*pi`
where the asymptotic is not meaningful:
```
rho(T) = (1/2*pi) * log(T/(2*pi))   for T > 2*pi,   rho(T) = 0 otherwise
```
Damping at a given `sigma`: `damp(sigma,g) = exp(-sigma^2 * g^2 / 2)`.

Define, purely from this classical density (never from primes or zeros):
```
target_mass(sigma) = integral_{2*pi}^{Gamma_R} damp(sigma,g) * rho(g) dg
tail_mass(sigma)   = integral_{Gamma_R}^{inf}  damp(sigma,g) * rho(g) dg
```
**Criterion, fixed a priori**: choose the SMALLEST `sigma` on a continuous
search such that `tail_mass(sigma) / target_mass(sigma) < 0.05`, then round
UP slightly (never down) to a clean decimal for a safety margin. This
criterion is applied IDENTICALLY at every ladder rung; it was never adjusted
after seeing any recovery error.

### 11.3 Reproduction check against the values supplied by the coordinator

At `R=100`: my independent numerical integration gives `Gamma_100 = 236.853`
(coordinator: `236.64`, same asymptotic formula, negligible difference from
root-finder tolerance) and, at `sigma=0.004`: `damp=0.6384, target=82.88,
tail=69.14, ratio=0.834` (coordinator: `0.6389, 83.80, 69.21, 0.826`) —
matching within numerical-integration tolerance. This confirms the tail
budget diagnosis independently, from the classical density law alone.

### 11.4 Preregistered ladder parameters (chosen BEFORE running any recovery
in this corrective round; the exact `tail/target` ratio achieved at the
chosen `sigma` is reported alongside, always `< 0.05` by construction)

| target R | Gamma_R (classical, a priori) | sigma (chosen, a priori) | tail/target at chosen sigma | du (grid step) | window (u_hi_eff - u_lo) | n_samples | ESPRIT order | band (rad) |
|---|---|---|---|---|---|---|---|---|
| 5   | 35.468  | 0.075 | 0.030 | 0.0142 | 14.805 | 1043  | 40  | (0, 40)  |
| 10  | 51.734  | 0.050 | 0.029 | 0.0098 | 15.055 | 1536  | 70  | (0, 60)  |
| 25  | 90.753  | 0.028 | 0.025 | 0.0056 | 15.275 | 2728  | 150 | (0, 100) |
| 50  | 144.531 | 0.017 | 0.028 | 0.0029 | 15.385 | 5305  | 350 | (0, 160) |
| 100 | 236.853 | 0.010 | 0.032 | 0.0020 | 15.455 | 7728  | 600 | (0, 260) |

Derivation rules used for every rung (never tuned per-rung against errors):
- `du`: Nyquist requires `du < pi / g_cut` where `g_cut` is the gamma at
  which `damp(sigma,g) < 1e-6`; `du` is then set to `du_nyquist / 3`
  (3x oversampling margin, same factor the coordinator used for R=100),
  rounded to a clean decimal not exceeding the bound.
- `window = (log(X_max) - 10*sigma) - 1.0` (same boundary-truncation margin
  rule as section 4b, `X_max=15485863`).
- `n_samples = floor(window / du)`.
- ESPRIT order: `order_R = round(600 * N(g_cut_R) / N(g_cut_100))`, i.e.
  scaled from the coordinator's explicit `order=600` at R=100 by the ratio
  of classical zero counts up to each rung's damping cutoff `g_cut`
  (`N(g_cut_100) = 333.04`). This keeps the same "cover the whole active
  band" principle at every rung without hand-tuning per rung.
- `band`: `(0, ceil(Gamma_R * 1.1))`, i.e. only accept genuine ESPRIT
  candidates up to 10% above the target rank's classical `Gamma_R` (matches
  the coordinator's explicit `(0,260)` for R=100, since `236.853*1.1=260.5`).

### 11.5 Hard rules restated for this round

No candidate frequency is ever synthesized, padded, evenly spaced, or
substituted from the manifest. If ESPRIT + amplitude filtering finds fewer
genuine candidates than the target rank count at a rung, the sealed CSV for
that rung contains EXACTLY that many rows — no more. `run_recovery.py`
asserts `len(output_rows) <= n_genuine_esprit_candidates_found` and raises
if violated. Internal residual (manifest-free) may be used to confirm
convergence and to choose ESPRIT order; nothing else may enter the loop
before validation. Progressive ladder (R=5,10,25,50,100) run in this order;
if any rung still leaves a gap, banded deflation (fit + subtract the
low-band contribution with the rung's sigma, then re-extract a higher band
at a smaller sigma) is applied before declaring the rung's ceiling, per the
corrective-round instructions. Hard cap 900s wall clock per rung.
