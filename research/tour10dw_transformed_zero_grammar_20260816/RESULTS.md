# Tour 10DW — transformed zero grammar controls

`PROOF_PREMISE = false` for every numerical result below.

These experiments are only used to select and falsify Lean targets.

## Configuration

- primes generated locally by a deterministic sieve up to 200000
- 17984 primes
- representative height `gamma = 14.134725`
- beta controls: 0.3, 0.5, 0.7
- no web input

## X1 — signed orientation versus squared cross

First rows from prime index n>=2:

```text
(p,q)    signed orientation    square
(5,7)          -1                1
(7,11)         +1                1
(11,13)        -1                1
(13,17)        +1                1
(17,19)        -1                1
(19,23)        +1                1
(23,29)         0                0
(29,31)        -1                1
(31,37)         0                0
(37,41)        +1                1
```

Verdict: confirmed. Squaring destroys exactly the tau15/tau51 orientation sign.

## X2 — transformed cocycle composition

Tested on several prime triples and beta in {0.3,0.5,0.7}:

```text
MAX_COCYCLE_COMPOSITION_ERROR = 9.071e-15
```

Numerical confirmation of the exact target

`K(P,R) = K(P,Q) * K(Q,R)`.

## X3 — functional reflection

Across beta in {0.3,0.5,0.7} and consecutive prime edges:

```text
MAX_REFLECTION_ERROR = 4.965e-16
```

for

`kappa_reflect = 1 / conj(kappa)`.

## X4 — beta and gamma remain simultaneously visible

For scales P=5, Q=11:

```text
beta=0.3 |K|=0.854113259115  |K*|=1.170804912965
         phase(K)=phase(K*)=-1.421742651384
         distance=0.316691653850

beta=0.5 |K|=1.000000000000  |K*|=1.000000000000
         phase(K)=phase(K*)=-1.421742651384
         distance=0

beta=0.7 |K|=1.170804912965  |K*|=0.854113259115
         phase(K)=phase(K*)=-1.421742651384
         distance=0.316691653850
```

Interpretation: reflection keeps the phase associated with the common height and inverts the radial defect. Equality of the reflected cross-scale signatures occurs in this control exactly at beta=1/2.

This is a detector/reducer, not a source of the equality.

## X5 — signed coboundary channel partial sums

Absolute values of finite partial sums of

`sum eps_n * log(p_n) * p_n^(-rho)`:

```text
beta=0.3:
N=100    1.9679403132
N=500    2.2494264238
N=2000   2.6975776830
N=10000  2.3783101646
N=17000  2.3885272864

beta=0.5:
N=100    1.2792022720
N=500    1.3705710524
N=2000   1.4480453121
N=10000  1.4070928237
N=17000  1.4105346313

beta=0.7:
N=100    0.7695573315
N=500    0.7993383704
N=2000   0.8128186496
N=10000  0.8074019087
N=17000  0.8080303043
```

Consistent with the already compiled pointwise Cauchy result on `Re s > 0`.

## X6 — compact-grid tail control

On rectangular grids beta0 +/- 0.05 and gamma +/- 0.2, maximum finite-tail differences:

```text
center beta=0.3:
500 -> 2000       0.730511704644
2000 -> 10000     0.624311232809
10000 -> 17000    0.379426665053

center beta=0.5:
500 -> 2000       0.125472296614
2000 -> 10000     0.075501874792
10000 -> 17000    0.036298388518

center beta=0.7:
500 -> 2000       0.022158539643
2000 -> 10000     0.009464335378
10000 -> 17000    0.003497171915
```

This is NOT a proof of local uniform convergence. It supports the exact next Lean target: uniformize the Round26DE tail majorant on a compact K contained in `{s | 0 < Re s}` by replacing the pointwise parameters with

- `sigma0 = inf_{s in K} Re s > 0`,
- `M = sup_{s in K} ||s|| < infinity`.

The existing Abel/tail argument is already structurally compatible with this replacement.

## X7 — old scalar energy versus Hermitian correlation

Two sector pairs:

```text
v1=(1,1)
v2=(1,i)
```

have

```text
scalar energy(v1)=2
scalar energy(v2)=2
```

but

```text
v15 * conj(v51):
v1 -> 1
v2 -> -i
```

Verdict: scalar energy is provably the wrong information class for orientation/phase. Hermitian polarization is a valid auxiliary diagnostic.

## X8 — generic off-line control

For beta=0.7, gamma=14.134725, the generic transformed cocycle identities still hold:

```text
OFFLINE_GENERIC_MAX_IDENTITY_ERROR = 1.361e-14
```

Verdict: confirmed. The transformed grammar itself is the correct CARRIER but is not by itself the true-zero constraint. A terminal proof must contain a true-zero / meromorphic realization step.

# Experimental conclusion

The experiments select the following order:

1. **LOCAL-UNIFORM COBoundary continuation** on `Re s > 0`.
2. **Canonical oriented-sector continuation** whose difference is that holomorphic coboundary channel.
3. **Residue equality tau15=tau51** via existing `sector_tau15_eq_tau51_of_coboundary_zero`.
4. **Weld the equal oriented residues to the two entries of `TrueZeroReflectedCrossOperator`**.
5. If that weld compiles, discharge `orientedFidelitySurface` and instantiate the 10DU TDD object.

Secondary independent controls:

- two-prime cross-scale signature;
- Hermitian polarization;
- CELL/windowedPairing as arithmetic anchoring.

`RH_FOUND = false` at this stage.
