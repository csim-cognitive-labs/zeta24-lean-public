# Four-transition Dirichlet channels

## Exact definitions

For `σ=Re z>1`, define the four prime-edge series

```text
D_ab(z) = Σ_{n : s_n=a, s_{n+1}=b} log(p_n) p_n^(−z).
```

The partition of the prime indices gives

```text
Σ_{a,b} D_ab(z) = Σ_{p>3} log(p) p^(−z).
```

Absolute convergence follows from

```text
Σ_{p>3} |log(p) p^(−z)| ≤ Σ_{m≥2} log(m) m^(−σ) < ∞.
```

This is a valid analytic starting point, not a finite-window statement.

## What the grammar contributes

The state path gives exact source/target balance identities for finite partial
sums. With variable weights, summation by parts gives the G4 identity and the
`O(maximum weight)` oriented estimate for unimodal weights.

What it does not give is an identity of the form

```text
D_common(z) = analytic_function_known_to_continue_to_Re z>1/2.
```

The edge label of the next transition depends on the successor prime. The
series `D_ab` therefore retains successor information that is not represented
by the ordinary Euler product factor at `p_n` alone. The finite-state partition
does not, by itself, create a new Euler product or a cancellation of the common
channel.

## T1/T2 separation audit

The proposed oriented-channel argument is a mathematical route, not yet a
Lean theorem in this repository. Abel summation with the bounded prefix sums
of the orientation coefficients and `f_z(t)=log(t)t^(-z)` gives a candidate
normal-convergence proof for `D₁₅-D₅₁` on `Re z>0`. The missing formal pieces
are complex Abel summation and locally uniform variation bounds on compact
subsets. This concerns only the antisymmetric channel; it does not continue
the common sum or each sector separately.

The prime-power correction

```text
Q(z) = Σ_p Σ_{k≥2} log(p) p^(-kz)
```

is absolutely and normally convergent on `Re z>1/2`, by comparison with
`(1-2^(-σ))^(-1) Σ_{n≥2} log(n)n^(-2σ)`. The finite prime terms in the
prime-only sector are entire. The powers of 2 and 3 belong to `Q` and are not
entire, although they satisfy the same half-plane holomorphy. See
`GRAMMAR_ANALYTIC_SEPARATION_AUDIT_20261024.md` for the complete status.

T1/T2 sharpen the location of the remaining obstruction but do not provide
the missing common-channel estimate or an ON-conservation theorem.

## Required missing lemma

The next genuine target is a statement about the centered common sector after
the exact prime-power correction:

```text
common_prime_mass − explicit_main_term = controlled_signed_residual.
```

The residual must be bounded from divisibility and consecutivity, not defined
as the difference and renamed. Until such a bound is proved, analytic
continuation of the common channel past `Re z=1` is not available from the
grammar alone.

## Non-circularity rule

Any proposed continuation to `Re z>1/2` must be checked against the Mellin
identity for the full Mangoldt remainder. If its hypothesis is equivalent to a
critical remainder bound or to RH, it must be classified as `EQUIVALENT TO RH`,
not as a root cause.
