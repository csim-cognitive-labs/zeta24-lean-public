# Zeta zero regimes x E44 — image-driven audit

Date: 2026-08-26

## 1. What the image shows correctly

The displayed window contains eight visible trivial zeta zeros on the negative real axis, then the first visible nontrivial zero in the upper half-plane. If those displayed points are read in that visual order, the first upper nontrivial point is therefore the ninth visible point.

That visible index is not intrinsic to zeta: extending the left edge of the plot by two units adds one more trivial zero and shifts the visible index by one. The experiment records this explicitly:

```text
x_min=-15 -> first upper nontrivial visible index 8
x_min=-17 -> 9
x_min=-19 -> 10
x_min=-21 -> 11
x_min=-25 -> 13
```

So `9` is a property of the plotted window, not a global zero number.

## 2. The qualitative break in the image is nevertheless real

There are two genuinely different zero regimes.

### Trivial family

```text
s=-2n, n>=1
beta=-2n
gamma=0
```

Every trivial zero has the same height `gamma=0`, but there are infinitely many distinct beta values. Therefore beta cannot be a single-valued function of height on the union of all zeta zeros.

### Nontrivial family

The nontrivial zeros lie in the open critical strip. The first positive ordinate is numerically

```text
gamma_1 = 14.13472514173469379045725198356247027078...
```

The count scan gives zero positive-ordinate nontrivial zeros through `T=14.1347`, and one by `T=14.14`.

Thus there is a real empty vertical interval between the real-axis trivial family and the first nontrivial ordinate. This is a zero-set geometry fact, not a finite-index transition after the eighth trivial zero.

## 3. Exact mechanism change from the functional equation

For the trivial family, the explicit sine-side factor in the zeta functional equation vanishes at the negative even integers. The reflected zeta factor is finite and nonzero there.

Inside the open critical strip, the elementary completed-zeta prefactors do not supply those negative-even sine zeros. Zerohood must therefore be carried by the zeta factor itself, with the functional equation transporting a zero to its reflected zero.

This is the genuine mechanism change suggested by the image:

```text
TRIVIAL_ZERO:
  explicit factor zero on real axis

NONTRIVIAL_ZERO:
  interior zeta zero in critical strip
```

The functional equation alone does not force the interior real coordinate to be one half; it only gives the reflection symmetry.

## 4. New E44 boundary interpretation of the trivial zeros

E44 can be compactified toward `gamma=0`.

For a trivial zero `beta=-2n`, use the branch `k=-1` and let `gamma -> 0+`. The forward contact formulas give

```text
L -> exp(-m/(2n))
R -> Infinity
```

For stage `m=1`, the first eight visible trivial zeros therefore have left-contact limits

```text
beta=-2   -> L=0.6065306597126334...
beta=-4   -> L=0.7788007830714049...
beta=-6   -> L=0.8464817248906141...
beta=-8   -> L=0.8824969025845954...
beta=-10  -> L=0.9048374180359596...
beta=-12  -> L=0.9200444146293232...
beta=-14  -> L=0.9310627797040228...
beta=-16  -> L=0.9394130628134758...
```

while the right contact diverges.

The numerical epsilon experiment confirms this limit. For example, for `beta=-2`:

```text
gamma=.1   -> L=0.6067830549..., log R=30.9163...
gamma=.01  -> L=0.6065331869..., log R=313.659...
gamma=.001 -> L=0.6065306850..., log R=3141.092...
```

This produces a sharp E44 distinction:

```text
TRIVIAL REGIME = singular boundary cell, gamma=0, R=Infinity
NONTRIVIAL REGIME = finite-width cell, gamma!=0
```

This is a genuine new way to place both zero families in one E44 contact space.

## 5. The exact beta-height-contact relation

Writing

```text
delta = log(R/L)
u = (log L / delta) mod 1
```

E44 reduces to

```text
gamma = m*pi/delta
beta  = gamma*cot(pi*u)
```

This identifies the actual missing variable in a beta-height search: height alone is insufficient. The contact phase `u`, or an equivalent branch/phase state, is necessary.

The search target should therefore not be

```text
beta = f(gamma)
```

on all zeta zeros. That is impossible already at `gamma=0`, where infinitely many trivial beta values coexist.

The proper target is a zerohood constraint of the form

```text
C_zeta(u, gamma, regime, ...)=0
```

which, after entering the nontrivial finite-contact regime, restricts the allowed E44 radial coordinate.

## 6. First nontrivial controls

For the first fifteen numerical nontrivial ordinates, the standard critical controls give finite E44 contacts and phase fractions

```text
u_1  = 0.4887448388857599...
u_2  = 0.4924305659961496...
...
u_15 = 0.4975557426418990...
```

The phase approaches one half from below as the height increases for these controls.

This observation is not independent evidence for RH because those contacts are generated from the critical-coordinate control. Its value is to define the coordinates in which the missing zeta constraint should be sought.

## 7. Radial scan around the first nontrivial ordinate

A beta-grid scan in the open strip shows no radial zero at generic heights below the first ordinate. Near `gamma=14`, the minimum of `|zeta|` moves near the center but remains nonzero. At

```text
gamma=14.13472514173469...
```

the minimum is at the central coordinate and reaches numerical zero.

At generic heights immediately above it, the beta minimizing `|zeta|` is no longer fixed at the center. Therefore there is no continuously defined `beta(gamma)` produced by minimization. Beta becomes a zero coordinate only when the two real zerohood equations are simultaneously satisfied.

## 8. Revised research target

The image should therefore be integrated as follows:

```text
REAL BREAK FOUND:
  negative-even real-axis factor zeros
  -> singular E44 boundary
  -> empty positive-height interval
  -> first interior nontrivial zero at gamma_1
  -> finite E44 contact regime
```

The active problem is now to identify the zeta-internal constraint that selects the admissible contact phase `u` in the finite regime.

The target is not a visible `9th-zero` rule and not a mutation of the prime grammar.

The strongest exact formulation now available is:

```text
beta = gamma*cot(pi*u)
```

plus the missing condition

```text
zeta(beta+i*gamma)=0
```

with trivial and nontrivial regimes kept separate.

Status:

```text
VISIBLE_9TH_POINT = TRUE_IN_THE_PROVIDED_VIEWPORT
GLOBAL_9TH_ZERO_TRANSITION = FALSE
REAL_ZERO_MECHANISM_REGIME_CHANGE = TRUE
TRIVIAL_E44_BOUNDARY_LIMIT = DERIVED_AND_NUMERICALLY_CHECKED
HEIGHT_ALONE_DETERMINES_BETA = FALSE
CONTACT_PHASE_IS_REQUIRED_STATE = TRUE
UNIVERSAL_NONTRIVIAL_BETA_HALF = NOT_PROVED
```
