# Preliminary analysis — million-floor tower consequences

Date: 2026-08-24

This note does not change the active strategy and does not claim a contradiction or RH.

## 1. Historical experiment actually tested only m=1..5

`research/tour10cx_prime_zero_tower_bridge_20260814/radial_compat_experiment.py` checks R3 with:

```python
for m in range(1, 6):
    lhs = tower_character(p, rho) ** m
    rhs = tower_character(p ** m, rho)
```

The later `MULTI_LEVEL_TOWER_AUDIT.md` correctly observed that `q(P,rho)^m=q(P^m,rho)` and the corresponding log modulus equations have rank one. That rank statement is correct but it does not study the large-m consequences of the raw ordered mirror branches.

## 2. Exact large-m law already proved later

Round26ED proves:

```text
| centeredTrueZeroRow rho 1 / centeredTrueZeroRow rho (p^m) |
  = p^(-m d)

d = Re(rho)-1/2
```

and packages at the same prime power:

```text
vonMangoldt(p^m) = log p
primePowerWeight(p^m) = 1/m
log(p^m) * primePowerWeight(p^m) = log p.
```

Thus for the ordered mirror pair the two branch moduli are exactly reciprocal:

```text
A_m = P^(-m d)
B_m = P^(+m d)
A_m * B_m = 1
B_m/A_m = P^(2 m d).
```

For `d>0`, `A_m -> 0` and `B_m -> infinity`; for `d<0` the ordered roles reverse. No finite `m` makes either nonzero branch equal zero.

## 3. Why the old R1-R6 test cannot expose this consequence

The tested upstream laws are algebraic identities/cocycle laws. Raising `m` cannot falsify a theorem that is exactly valid for every `m`; a million-floor replay of the same predicates would only reproduce `HOLDS`.

The new campaign must therefore record the raw ordered branch values before products, reciprocal pairing, matrix packaging, energy or other symmetric projections.

## 4. Cross-matrix power is a separate process and is a smoothing trap if used as branch iteration

Round27B proves for every block and every complex `rho`:

```text
BlockCrossOperator(B,rho)
  = [[0,R^-d],[R^d,0]]

(BlockCrossOperator(B,rho))^2 = I.
```

Therefore matrix powers are periodic:

```text
T^(2k)   = I
T^(2k+1) = T.
```

This does NOT reproduce same-member prime-power transport:

```text
D = diag(R^-d,R^d)
D^m = diag(R^(-m d),R^(m d)).
```

The cross matrix swaps the branch after every multiplication and multiplies reciprocal radial factors on the second step. It is a static reflected cross packaging, not automatically a valid dynamical iterate of a fixed member.

This distinction must be audited explicitly before any "nothing happens after repeated turns" conclusion.

## 5. Magnitude checkpoints, P=5

Use log-space:

```text
log10 |direct|   = -m d log10 5
log10 |mirror|   = +m d log10 5
log10 ratio      = 2 m d log10 5.
```

At `m=1,000,000`:

```text
d=1e-6  : |direct|=5^-1=0.2, |mirror|=5, ratio=25
d=1e-4  : log10 |mirror| ~= 69.897,  log10 ratio ~= 139.794
d=1e-3  : log10 |mirror| ~= 698.970, log10 ratio ~= 1397.940
d=1e-2  : log10 |mirror| ~= 6989.700
d=1e-1  : log10 |mirror| ~= 69897.000
d=0.25  : log10 |mirror| ~= 174742.501
d=0.49  : log10 |mirror| ~= 342495.302
```

The smallest `m` for branch ratio `>=10^100` at `P=5` is approximately:

```text
d=1e-6 : 71,533,828
d=1e-4 :    715,339
d=1e-3 :     71,534
d=1e-2 :      7,154
d=1e-1 :        716
d=0.25 :        287
d=0.49 :        146
```

Therefore one million floors is decisive for moderate/small defects down to roughly `1e-4`, but not for arbitrarily tiny `d`. This is expected and must not be confused with proof.

## 6. Exact first-return consequence

For a first return with distinct endpoint edge ratios `r_s != r_l`, the already identified oriented-coboundary break becomes under same-branch prime-power iteration:

```text
Omega_direct(m,d)    = +/- (r_s^(-m d) - r_l^(-m d))
Omega_reflected(m,d) = +/- (r_s^(+m d) - r_l^(+m d)).
```

For the canonical `5 -> 7 -> 11` return:

```text
r_s=7/5
r_l=11/7.
```

At `d=1e-3, m=1e6` the rough log10 magnitudes are:

```text
log10 |Omega_direct|    ~= -146.13
log10 |Omega_reflected| ~= +196.29.
```

So the same ordered mirror pair develops an extreme endpoint-orientation asymmetry that disappears under reciprocal products but not in the raw ordered pair.

## 7. What does and does not follow

Already follows:

```text
OFF => arbitrarily large ordered branch condition number as m grows
OFF => one raw branch grows and its mirror contracts
OFF => repeated first-return oriented coboundary becomes one-sided at large m
cross-matrix powers can completely hide branchwise growth because T^2=I
```

Does NOT yet follow:

```text
contradiction
uniform boundedness of the raw branch
memberwise equality with von Mangoldt weight
memberwise equality with primePowerWeight
finite-state factorisation of the raw action
```

The most interesting new exclusion target is therefore not "amplification exists" but:

> Is there an independently proved prime-side/local partnership law that constrains the SAME ordered memberwise prime-power incidence while the arithmetic atom remains `log p` / `1/m`?

If such a law bounds or returns the raw memberwise action with a common calibration, the exponential reciprocal separation may become incompatible with it. If no such law exists, the exact missing semantic type must be reported rather than replaced by a target-strength boundedness premise.
