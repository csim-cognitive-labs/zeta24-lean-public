# XI × E44 constraint round — report

Date : 2026-08-26

## 1. Exact reduction obtained

Let

```text
x = beta - 1/2
y = x^2
F(x,t) = xi(1/2 + x + i t).
```

Using the exact functional equation `xi(1-s)=xi(s)` and complex conjugation symmetry,

```text
F(-x,t)=conj(F(x,t)).
```

Therefore there exist real-analytic functions `A(y,t)` and `G(y,t)` with

```text
F(x,t)=A(y,t)+i*x*G(y,t).
```

A noncritical zero with `x != 0` must therefore satisfy the two real equations

```text
A(y,t)=0
G(y,t)=0.
```

Cauchy-Riemann gives exactly

```text
2 A_y = G_t
A_t = -(G + 2 y G_y).
```

At a common OFF zero (`A=G=0`, `y>0`) the Jacobian is

```text
J = A_y G_t - A_t G_y
  = 2 A_y^2 + 2 y G_y^2.
```

For a simple zero this also equals

```text
|xi'(1/2+x+i t)|^2/(2y) > 0.
```

For a multiple holomorphic zero the local topological degree remains its positive multiplicity.

This is the first exact route in the current program that turns OFF zerohood into a positive oriented common-zero problem rather than an external deformation observation.

## 2. Consequence for a possible proof

A sufficient proof scheme is now explicit:

```text
A. prove every OFF common zero contributes positive local degree;
B. prove the boundary degree of (A,G) is zero on an exhaustion of 0<y<1/4, t>0;
C. conclude that there are no OFF common zeros;
D. hence every nontrivial xi/zeta zero has x=0.
```

Step A is paper-proved by holomorphic orientation/multiplicity. Step B is the new real lock. It cannot be assumed because, if stated globally without an independent boundary derivation, it may simply encode RH again.

## 3. Numerical degree test

Fifteen OFF-centre rectangles spanning the first fifteen real zero-height cells were tested in

```text
y in [1e-5,.249].
```

Result:

```text
15/15 winding number = 0
```

Six global perturbations of the radial boundaries also gave numerical winding zero.

This supports H1 but does not prove the exhaustion theorem.

## 4. Interlacing experiment

On a grid

```text
x=.005..495
t=10..70
```

there are 17 detected `A=0` contour components and 16 detected `G=0` contour components.

Results:

```text
contour intersections = 0
30/30 radial sections show strict A/G zero alternation
```

The smallest detected vertical A/G separation is approximately

```text
0.561
```

and the separated families remain distinct up to `x=.495`.

This motivates the interlacing hypotheses H2/H6.

## 5. G sign at actual critical-zero ordinates

For the first thirty numerical nontrivial ordinates and

```text
x=.005..495 step .01
```

`G` has one nonzero sign on the whole tested radial section for every ordinate:

```text
+,-,+,-,...,+,-
```

for ranks 1 through 30.

Thus no same-height OFF zero appears in these thirty sections.

This is not sufficient by itself, because a hypothetical OFF zero need not share its height with a critical-line zero.

## 6. TDD experiment

The exact central-jet identity is

```text
G(y,t)=sum_{n>=0} (-1)^(n+1) h^(2n+1)(t) y^n/(2n+1)!
h(t)=xi(1/2+i t).
```

A truncated model was trained on zero ranks 1..15 and held out on ranks 16..30.

| N | train sign errors | holdout sign errors | holdout max relative error |
|---:|---:|---:|---:|
|0|0|0|0.126588|
|1|0|0|0.004646|
|2|0|0|3.37e-5|

The TDD hypothesis is therefore not merely curve fitting: the exact Taylor representation is known, and the empirical task is to discover a finite derivative inequality whose analytically bounded tail certifies the sign of `G`.

No such uniform tail theorem is proved yet.

## 7. E44 degree transport — exact algebra

For finite contacts

```text
Gamma=m*pi*q
B=m*pi*q/tan(pi*q*log L).
```

The coordinate Jacobian satisfies

```text
det d(B,Gamma)/d(L,q) = m * pi * dB/dL < 0
```

on every regular finite chart, because

```text
dB/dL = -m*pi^2*q^2 / (L*sin(pi*q*log L)^2) < 0.
```

At the compactified boundary `q=0`,

```text
B=m/log L,
dB/dL=-m/(L*log(L)^2)<0.
```

Thus E44 is orientation reversing but degree-preserving in absolute value on the regular chart. This moves H5 from a conjecture to `PAPER_PROVED_ALGEBRA`.

## 8. Free hypothesis killed: local degree switch at the ninth visible point

The eight displayed trivial zeros were tested in compactified contact coordinates. Each has local winding

```text
-1.
```

The first displayed nontrivial zero also has local winding

```text
-1.
```

Therefore the naive claim

```text
"the ninth visible point is detected by a change of local zero degree"
```

is refuted.

The real regime change remains:

```text
trivial: q=0, gamma=0, R=Infinity
first interior: q=4.4992227511..., gamma=14.134725..., finite L,R
```

but the local simple-zero index itself is not the distinguishing invariant.

## 9. Strongest surviving proof candidates

### Route 1 — Boundary degree

Prove the boundary winding of `(A,G)` is zero independently of zero locations. With positive local degree, this closes OFF zeros immediately.

### Route 2 — Preserved interlacing

Prove that the height zeros of `A(y,.)` and `G(y,.)` strictly interlace for every `0<=y<1/4`. Coincidence is then impossible.

### Route 3 — TDD-to-theorem central jet

Discover a finite derivative inequality for `h` on the central line, prove a uniform Taylor remainder bound, and deduce nonvanishing/sign control of `G` on the relevant `A=0` components.

### Route 4 — Curve anchoring

Prove every `A=0` component comes from the central boundary and that `G` cannot vanish along that component.

## 10. Current status

```text
E44_TRIVIAL_TO_INTERIOR_REGIME = QUANTIFIED
XI_PARITY_FACTOR = PAPER_PROVED
CR_PDE = PAPER_PROVED
OFF_COMMON_ZERO_POSITIVE_ORIENTATION = PAPER_PROVED
E44_CONTACT_DEGREE_TRANSPORT = PAPER_PROVED
15_BOX_NUMERIC_DEGREE = ZERO
30_SECTION_INTERLACING = OBSERVED
30_HEIGHT_G_SIGN = OBSERVED
TDD_CENTRAL_JET = TRAIN_AND_HOLDOUT_PASS
NAIVE_NINTH_LOCAL_DEGREE_SWITCH = REFUTED
GLOBAL_NO_OFF_COMMON_ZERO = OPEN
RIEMANN_HYPOTHESIS_PROVED = false
```
