# E-XXX-TimeFMPatternMatching — RHV6Fresh

## Purpose
Generate deterministic log-coordinate time series for prime grammar, integrated Chebyshev remainder, spectral zero contributions, and a synthetic OFF counterfactual. This is a **data experiment**, not a proof of RH and not a Lean build.

## Reproduce

```bash
python3 -m pip install numpy pandas
python3 generate.py --x-max 1000000 --du 0.001 --out output
# For larger K, supply a CSV with gamma and optional beta columns:
python3 generate.py --x-max 10000000 --du 0.001 --zeros-csv verified_zeros.csv --k 100000 --out output
```

The last command can require substantial computation. Supply certified ordinates and provenance separately. Embedded ordinates are illustrative, not certified.

## Data

- `timesfm_multichannel.csv`: uniformly sampled logarithmic grid and features.
- `timesfm_long.csv`: `series_id`, `time_step`, `u`, `value` for batched univariate models.
- `splits.json`: chronological 70/15/15 train/validation/test boundaries.
- `metadata.json`: input parameters, provenance, and methodological cautions.

**Prime grammar:** for primes >3, assign state +1 to residue 1 mod 6, −1 to residue 5 mod 6. The cumulative transition orientation `(state_last−state_first)/2` is bounded by 1; it does not imply mean zero. Initial primes 2 and 3 receive state 0.

**Abel/Mertens:** `W_abel_proxy` is explicitly a *proxy* using `R_n=log(p_n/p_0)`, **not** the project's canonical Mertens remainder. Replace the `R` definition with the exact Lean/experimental definition and preserve its provenance before claiming an Abel–Mertens mechanism. `Q_quad` is the declared positive sum over consecutive prime gaps.

**Integrated target:** `E(x)=sum_{n≤x}(x−n)Λ(n)−(x²−1)/2` is computed at real `x=exp(u)` by prime-power sieve and prefix sums. `E_norm_target=E(x)/x^(3/2)`. RH does not establish strict stationarity or a uniform bound on this normalization; it implies a logarithmic-factor upper bound via the classical explicit formula.

**Spectral:** `Psi_spectral_ON_real=−2 Re sum x^rho/rho`, including conjugate pairs. The integrated spectral contribution is the exact integral of each finite zero term from 1 to x; it is not the complete explicit formula. OFF replaces one conjugate pair by a synthetic pair at `β=0.5+delta`, same γ. A genuine OFF zero would require the full functional-equation symmetry quartet and changes to the other terms of the true explicit formula.

**Half-scale:** `delta_E_halfscale_diagnostic` implements the proposed expression verbatim but **is not a proved contraction identity**.

## Model evaluation protocol

A. **Forecast association:** train/evaluate target-only and target-plus-orientation predictors with identical chronological splits, context and horizon. Many TimesFM releases are primarily univariate: if covariates are unsupported, use a separate model or explicit adapter and label it accordingly. Include shuffled/shifted-orientation negative controls and report MAE, RMSE, per-window errors. No causal conclusion from cross-attention alone.

B. **OFF anomaly:** compare ON and synthetic OFF spectral series under matched normalization; measure anomaly scores by window, horizon, γ, and δ. Do not treat anomaly detection as exclusion of authentic OFF zeros.

C. **Half-scale:** evaluate the diagnostic residual across `u`, compare with exact identities obtained directly from prime-power sums, and test learned scale coefficients on held-out ranges. Do not assume a `3/8` contraction.

## Relation to the existing Lean program

Keep `horizontal_ledger_exceeds_grammar` and `mirror_occurrence_reading_contradicts_expected_deficit` as independent formal targets. Empirical features may suggest **candidate** inequalities for the residual/contact deficit, but any candidate must be proved over authentic zeros and the same anchor/event; no statistical result is substituted for the terminal proof.

## Publication

Proposed repository destination:
`formalization/RHV6Fresh/experiments/E-XXX-TimeFMPatternMatching/`.

This directory is packaged for publication. No GitHub commit or push is implied by local file generation.

## Large-scale 2M + 2M generation

Use `generate_large.py` instead of the earlier smoke-test generator. It exports
all requested authentic prime ranks, requires an externally supplied zero
catalogue with `gamma,beta` and documented provenance, and computes exact
arithmetical channels on a logarithmic grid. It does not fabricate 2 million
zeros, and does not assume `beta=1/2` when absent.

```bash
python generate_large.py \
  --prime-count 2000000 --zero-count 2000000 \
  --zeros-csv /path/to/verified_zeros.csv \
  --zero-provenance 'source, version and certification method' \
  --du 0.001 --spectral-zero-count 0 \
  --out output_2m
```

`--spectral-zero-count 0` means full zero catalogue is exported but the
quadratic-cost spectral grid is not falsely claimed computed. Set
`--spectral-zero-count N` with an appropriate work budget for a verified finite
sum, or use a validated fast nonuniform Fourier transform implementation for
large-scale spectral reconstruction. `W_abel` is intentionally withheld until
the project's precise Mertens remainder convention is provided; the earlier
`W_abel_proxy` is not the canonical arithmetic channel. The 3-zero
`test_zeros.csv` is exclusively a numerical smoke test, not certified input.