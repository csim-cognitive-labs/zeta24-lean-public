# Tour 10I Corrected Critical Channel Audit

The Tour 10I-pre campaign used the raw residue mode

```text
phi_raw_rho(U) = -m exp(rho U)/(rho(rho+1))
```

as the active zero-side channel. The terminal Lean channel is instead

```text
zeroChannel U = exp(-U/2) * sum'_rho nontrivialZeroResidueTerm(exp U) rho
```

so each numerical mode must be

```text
psi_rho(U) = -m exp((rho - 1/2)U)/(rho(rho+1)).
```

`TOUR10I_PRE_RAW_MODE_NORMALIZATION_USED = true`

`TOUR10I_PRE_TERMINAL_NORMALIZATION_USED = false`

`TOUR10I_PRE_PRIME_SAME_OBSERVABLE_CLAIM = withdrawn`

`TOUR10I_PRE_ZERO_MARGIN_INCLUDED_DELTA_ZERO = true`

`D. POSITIVE_DEFECT_MATRIX_FAILS = SUPERSEDED_FOR_TERMINAL_CHANNEL_BY_CORRECTED_AUDIT`

`CORRECTED_CRITICAL_CHANNEL_AUDIT_COMPLETED = true`

`RIEMANN_HYPOTHESIS_PROVED = false`
