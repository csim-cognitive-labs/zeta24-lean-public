# Final checks — OFF insertion into von Mangoldt/Perron and zeta admissibility

Date: 2026-08-26

## Scope

This report preserves the preceding conclusion that the canonical prime grammar is immutable. It performs two final checks only:

1. inject a synthetic OFF point into the zero-side Perron/von-Mangoldt coupling and compare the numerical table without claiming that the point is a zeta zero;
2. audit whether any threshold/trivial-zero issue invalidates the E44 examples, and test the revised hypothesis that zerohood itself, `riemannZeta s = 0`, is the actual admissibility constraint.

No E38 result is used.

## Exact repository identities used

The genuine zero-side Perron term is

```text
T_rho(x) = -mult(rho) * x^rho / (rho (rho+1)).
```

The prime-side centered von-Mangoldt coefficient, when formally evaluated at `rho` on `p^m`, factors as

```text
Lambda(p^m) * (p^m)^(-rho)
  = log(p) * p^(-m/2) * q(p,rho)^m.
```

The centered zero row carries the reciprocal radial factor `q(p,rho)^(-m)`. Therefore the radial `q` factors cancel in the artificial pointwise product. The repository audit also proves that the actual explicit formula does NOT take this pointwise product: the genuine route is global Dirichlet/Mellin -> Perron -> contour residues.

Thus an OFF insertion never changes `Lambda(p^m)` or the prime grammar. It changes an individual zero residue term. Holding all other terms fixed breaks the exact explicit formula; changing the complete zero constellation can in principle compensate globally.

## Check 1 — OFF insertion at the fifteen E44 heights

For each of the first fifteen numerical nontrivial ordinates, use the corresponding prime only as a probe scale `x=p`, never as a pivot or zero-to-prime assignment. Compare beta `.6`, `.5`, `.4`.

`|T_beta|` denotes the modulus of the individual Perron zero residue term. The final column is a symmetry-complete multiplicity-mass-preserving CONTROL: OFF quartet `.4/.6` plus conjugates minus a central `.5` pair counted twice. It is not asserted to be the actual local zero multiplicity configuration.

| n | probe p | `|T_.6|/|T_.5|` | `|T_.4|/|T_.5|` | symmetric control delta |
|---:|---:|---:|---:|---:|
|1|2|1.070657841|0.9339134422|-4.038510074e-5|
|2|3|1.115595140|0.8963423110|-1.853090888e-5|
|3|5|1.174225845|0.8515978624|-1.695532295e-4|
|4|7|1.214539031|0.8233399307|-2.031542506e-4|
|5|11|1.270735999|0.7869310596|-3.011151954e-4|
|6|13|1.292200374|0.7738628629|-2.127135032e-4|
|7|17|1.327365367|0.7533630954|-3.874932647e-4|
|8|19|1.342229640|0.7450210735|-1.640893328e-4|
|9|23|1.368148504|0.7309084743|+4.032437918e-4|
|10|29|1.400241723|0.7141566507|-1.971356282e-4|
|11|31|1.409625303|0.7094033284|+4.571967269e-4|
|12|37|1.434800650|0.6969565633|-4.765203216e-4|
|13|41|1.449614435|0.6898346923|+4.373332526e-4|
|14|43|1.456539317|0.6865551718|-4.484836642e-4|
|15|47|1.469563252|0.6804710755|+4.037310537e-4|

The individual OFF row is genuinely deformed. It is not rejected by von Mangoldt. `Lambda` remains fixed. The synthetic symmetric control remains finite and has both signs across the table; no sign/positivity contradiction appears.

The exact radial factors show why prime-side contradiction attempts repeatedly wash out:

```text
beta=.6:  |q| = p^(-0.1), zero-row radial factor = p^(+0.1)
beta=.4:  |q| = p^(+0.1), zero-row radial factor = p^(-0.1)
```

Their product is exactly `1`. Only the canonical coefficient `-1/(rho(rho+1))` remains beta-sensitive in that artificial pointwise product, and its relative difference is already below about 0.11% at the first sampled ordinate and decreases with height.

Verdict:

```text
VON_MANGOLDT_LAMBDA_CHANGED_BY_SYNTHETIC_OFF = false
INDIVIDUAL_ZERO_RESIDUE_CHANGED = true
POINTWISE_RADIAL_Q_CANCELLATION = exact_algebraic_identity
ACTUAL_EXPLICIT_FORMULA_IS_POINTWISE_PRODUCT = false
VON_MANGOLDT_OFF_CONTRADICTION = false
```

## Check 2A — the threshold is not a trivial/nontrivial-zero threshold

The repository theorem `reflectedDifferenceEventuallyStrictOnPrimes_proved` has a threshold `N` in the PRIME INDEX. It says that for a genuine nontrivial OFF zero the reflected Perron-row difference is eventually strictly increasing along prime scales. It does not say that zeta changes type after a zero-height threshold.

Extending the exact closed form algebraically to the synthetic `.6/.4` pair and scanning the first 20,000 prime steps gives, for all fifteen E44 ordinates:

```text
last non-increasing prime step = none
strict increase starts at p=2
15/15 profiles strict from the first tested prime transition
```

Near height zero the same algebraic model can have a delayed onset:

| synthetic gamma | last failure prime | first prime after last failure |
|---:|---:|---:|
|0.01|11|13|
|0.10|11|13|
|0.20|5|7|
|0.50|none|2|

So a genuine eventuality threshold exists as an analytic phenomenon near small heights, but it is already absent long before gamma reaches the first E44 ordinate near `14.1347`. It cannot explain the failure of the fifteen examples to produce a contradiction.

## Check 2B — trivial zeros cannot contaminate finite E44 contacts

The project defines trivial zeros exactly as the negative even real numbers:

```text
-2, -4, -6, ...
```

Hence every trivial zero has

```text
Im rho = 0,
Re rho < 0.
```

The project separately proves that every `IsNontrivialZetaZero` lies in the open critical strip

```text
0 < Re rho < 1.
```

E44 itself gives, for finite positive contacts and positive integer stage `m`,

```text
gamma = m*pi / log(R/L).
```

Therefore a finite E44 pair with `R != L` cannot have `gamma=0`. A trivial zero would require the singular limit `log(R/L) -> infinity`; it is not one of the finite E44 objects used in the fifteen-row experiment.

Verdict:

```text
E44_SAMPLE_CAN_BE_TRIVIAL_ZERO = false
TRIVIAL_ZERO_AVOIDANCE_INCREMENT_REQUIRED = false
AU_EVENTUALITY_THRESHOLD_IS_ZERO_HEIGHT_THRESHOLD = false
```

There is also no chronological change in the definition of zeta where it first creates trivial zeros and then switches to `Re=1/2`. Trivial and nontrivial zeros are distinct loci of the same meromorphic function. Ordering them by imaginary height merely places every trivial zero at height zero; it does not create a mathematical phase transition of the function.

## Check 2C — zeta itself rejects the synthetic OFF coordinates

Now use E44 only as a coordinate decoder. At stage `m=1`, with `delta=log(R/L)`, define

```text
gamma_hat = pi/delta
beta_hat  = pi / (delta * tan(pi*log(L)/delta))
D1        = delta*tan(pi*log(L)/delta) - 2*pi.
```

Then evaluate `zeta(beta_hat + i gamma_hat)`.

The OFF contacts are generated only as counterfactual algebraic controls, so E44 correctly decodes `.4` and `.6`; the decisive test is zerohood afterward.

| n | `|zeta(.4+i gamma_n)|` | `|zeta(.5+i gamma_n)|` | `|zeta(.6+i gamma_n)|` |
|---:|---:|---:|---:|
|1|0.0826209343691|1.40e-69|0.0761882599151|
|2|0.120841119254|4.52e-69|0.107094994623|
|3|0.147100458289|6.39e-69|0.128121475672|
|4|0.141289050268|6.05e-69|0.120671715782|
|5|0.150368105851|2.26e-68|0.127411746737|
|6|0.212033104685|7.25e-69|0.177304628284|
|7|0.164005034448|5.26e-69|0.135982806847|
|8|0.202285675034|4.33e-69|0.166766228088|
|9|0.174026643840|3.86e-68|0.142005675342|
|10|0.157796458704|3.13e-68|0.128296802396|
|11|0.270408835948|4.45e-68|0.218492343956|
|12|0.264760041575|4.99e-68|0.212572688350|
|13|0.156286115735|1.89e-68|0.124852996050|
|14|0.185937504990|6.08e-68|0.148174136139|
|15|0.257802150505|1.43e-67|0.204050877126|

All fifteen `.4` and all fifteen `.6` controls are rejected by zeta at the true sampled ordinates. The `.5` points are numerical zeros to the working precision.

For these three radial controls, E44 gives exactly

```text
D1(.4) = +pi/2
D1(.5) = 0
D1(.6) = -pi/3.
```

So the clean contact-coordinate zerohood function is

```text
Z_m(L,R)
  = zeta(
      m*pi/(delta*tan(pi*log(L)/delta))
      + i*m*pi/delta
    ).
```

A genuine nontrivial E44-encoded zeta zero must satisfy `Z_m(L,R)=0`. The desired terminal statement is

```text
Z_m(L,R)=0  ->  D_m(L,R)=0.
```

Numerically this implication holds on the fifteen sampled ordinates and the two synthetic radial controls.

## Scientific conclusion

The revised semantic diagnosis is substantially cleaner:

```text
ARBITRARY_COMPLEX_OFF_POINT = algebraically possible
ARBITRARY_TOWER_OFF_CARRIER = algebraically possible
SYNTHETIC_OFF_POINT_IS_ZETA_ZERO = not established and false for the 30 controls tested here
PRIME_GRAMMAR_REJECTS_OFF = false
VON_MANGOLDT_REJECTS_OFF_MEMBERWISE = false
ZETA_ZEROHOOD_IS_THE_REQUIRED_ADMISSIBILITY_TEST = true
```

But the universal theorem

```text
zeta(s)=0 and s nontrivial -> Re(s)=1/2
```

is exactly the Riemann Hypothesis. E44 gives a new coordinate expression for this condition, but unless `Z_m(L,R)=0 -> D_m(L,R)=0` is derived from an additional algebraic property of the composed zeta/E44 formula, it is a reparameterization rather than a proof.

Therefore the previous synthetic-OFF contradiction program should not be presented as proving impossibility of an OFF zeta zero. It proved only that an OFF complex/tower carrier has measurable member-sensitive deformation and that the current prime-side projections do not forbid it.

Final status:

```text
PRIME_GRAMMAR_MUTATION_ROUTE = CLOSED_NEGATIVE
VON_MANGOLDT_MEMBERWISE_EXCLUSION_ROUTE = CLOSED_NEGATIVE
TRIVIAL_ZERO_CONTAMINATION_HYPOTHESIS = REFUTED
HIDDEN_TRIGGER_INCREMENT_FOR_15_E44_ROWS = REFUTED_NUMERICALLY
ZETA_ADMISSIBILITY_REJECTS_30_SYNTHETIC_OFF_CONTROLS = 30/30
E44_CONTACT_COORDINATE_REFORMULATION = RETAINED
UNIVERSAL_ZETA_IMPLIES_D_ZERO = OPEN / RH-STRENGTH UNTIL FURTHER FACTORIZATION
RIEMANN_HYPOTHESIS_PROVED = false
```
