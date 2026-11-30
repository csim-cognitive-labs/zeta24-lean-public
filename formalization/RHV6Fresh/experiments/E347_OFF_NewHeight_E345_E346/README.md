# E347 — OFF at a new height: E345/E346 diagnostic extension

**Status:** synthetic numerical experiment; no authentic OFF zero, no RH proof.

This experiment keeps all certified ON zeros unchanged and introduces the hypothetical mirror pair
`rho = 0.3 + 35.5i`, `rho* = 0.7 + 35.5i`.
The height 35.5 lies strictly between the fifth and sixth certified heights, 32.9350615877 and 37.5861781588.
No ON zero is substituted or relocated.

## Mathematics
- Counting background: `F(x) = li(x) - log(2) + integral_x^infty dt/[t(t^2-1)log(t)]`.
- Pair counting contribution: `P(x) = -2 Re Ei(rho log x) - 2 Re Ei(rho* log x)`.
- Gap perturbation: `d_OFF(j) = P(p_(j+1)) - P(p_j)`.
- Measured residual after five ON zeros: `R5(j) = D(j) - sum_(i=1)^5 d_i(j)`.
- Required residual after synthetic OFF addition: `R_required(j) = R5(j) - d_OFF(j)`.
- Intrinsic normalized towers have modulus one and frequency T in u=log(x); this is distinct from the exact counting contribution.

## Results (128 prime gaps, p=2 to 727)
- RMS OFF pair gap contribution: 0.3105.
- Maximum absolute OFF pair gap contribution: 0.8632.
- RMS measured residual after five ON: 0.4457.
- RMS residual required after OFF: 0.5538.
- Mirror logarithmic contact displacement: approximately 0.0003173.

These values are diagnostics of an **artificial addition to a truncated reconstruction**, not a proof that a true OFF zero could be compensated. In particular, `R_required` is a subtraction identity, not an independent bound on the authentic spectral tail.

## Graph inventory (generated separately)
E345: (1) counting reconstruction, (2) individual OFF contributions, (3) stable normalized towers, (4) contacts, (5) 128 prime gaps and residual, (6) cumulative perturbation.
E346: (A) radial sensitivity, (B) bilateral spectral neighborhood, (C) contact margins, (D) measured residual, (E) numerical admissibility map, (F) OFF versus synthetic double-ON reference, (G) multi-gap windows.

## Publication status
The reproducible Python producer `reproduce.py` is published here. Run `python reproduce.py` (requires numpy, scipy and matplotlib) to generate 13 PNG figures, `ecarts_OFF_128.csv`, `contacts_OFF.csv` and `results_recomputed.json` in this folder. The already rendered binary PNG/CSV assets have not been committed; the local downloadable archive is separate. Recomputed output should be checked against `results.json` before interpreting results. No Lean build was run.

The original E345 and E346 experiments are preserved unchanged.
