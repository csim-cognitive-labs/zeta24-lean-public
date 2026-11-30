# RH — CONTRAT DE PREUVE CAUSALE / RECHERCHE DE RUPTURE

Date : 2026-08-24
Base scientifique : `main` >= `216acd93e4f2449c6686fd003959ae07441d9295`

## 0. Objectif unique

Le programme ne cherche plus à accumuler des discriminants OFF. Une piste n'est promue que si elle identifie :

```text
RAW OBJECT X
OFF -> CONSEQUENCE A(X)
INDEPENDENT PRIME/ANALYTIC LAW -> B(X)
A(X) and B(X) incompatible
```

Le mot `CONTRADICTION` est interdit si la deuxième flèche n'est pas déjà prouvée indépendamment ou dérivée sans hypothèse de force RH.

## 1. Informations à conserver

Avant toute rupture, conserver simultanément :

```text
rho
rho* = 1-conj(rho)
proof/provenance that rho is a true nontrivial zero
proof/provenance for rho* when used
multiplicity
exact common height gamma
signed d = Re(rho)-1/2
ordered branch identity direct/reflected
source coefficient C_rho and C_rho* before quotient
prime p / prime index n
prime-power level m
towerCharacter / q^m branchwise
Lambda(p^m)=log p
1/m when Pi-weight is used
full Von-Mangoldt atom log(p)*p^(-m/2)*q^m
analytic domain of every function
orientation tau15/tau51 when used
normalization / gauge provenance
```

No sum, average, norm, determinant, spectrum, multiplicity collapse, branch quotient or gauge is allowed to replace the raw data unless the active discriminant is proved reconstructible afterwards.

## 2. Questions déjà fermées — ne pas rouvrir

```text
- q^m / million-floor amplification alone is not an exclusion.
- BlockCrossOperator^m is not same-member iteration; T^2=I is a smoothing trap.
- full atom amplitudes do not explode for 0<Re(rho)<1.
- branch summation loses member identity and signed d.
- primitive grammar return does not imply enriched return.
- same Transform6 / same PatternShape does not imply same carrier action.
- zeroGap=primeGap is forbidden.
- tau15=tau51, T01=T10, two-base equality, unitarity/normality are terminal sockets.
- raw sector tsum in the critical strip is not a certified continuation.
- zeta23 rank/trace/Frobenius/positive-index compression is too coarse in the tight OFF-vs-double-ON regime.
- finite Laurent data at a supplied true zero is localization conditioned by zerohood, not prime-side recovery of zerohood.
- the existing right-half prime channel does not give a certified two-member extraction of both rho and rho*.
- old isolated-zero growth -> total-mode route is blocked by infinite compensation; the required non-cancellation bound was already identified as RH-strength.
- unweighted PrimeChannelEnergyBounded is detector-equivalent unless an independent prime-side producer is found.
```

## 3. New causal reduction: high tower levels vs singular level

The prime-channel split already proves

```text
psi Mellin = theta Mellin + primePowerCorrectionMellin
```

and `primePowerCorrectionMellin` is analytic for `Re(s)>1/2`.

Therefore the campaign must test and, if supported by exact existing definitions, certify the following interpretation:

```text
HIGH_TOWER_LEVELS m>=2
  -> belong to the prime-power correction / analytically regular part at a right-half zero
  -> cannot create or cancel the simple pole there.

SINGULAR PRIME LEVEL m=1
  -> is the only prime channel component capable of carrying the zero pole after the analytic correction is removed.
```

This is not yet promoted as a theorem until the exact coefficient-level identification is audited. If true, repeated million-floor amplification is causally irrelevant to the pole except through a finite functional that couples the analytic correction back to the singular level.

## 4. Primary causal route CR-1 — oriented singular residue vs reflected member

Existing exact facts:

```text
- primeGrammarChannelContinuation has residue -multiplicity at a right-half true zero.
- crossChannelContinuation has half the residue if Corr is analytic there.
- coboundaryChannelLimit has zero residue.
- orientedTau15Cont and orientedTau51Cont therefore have equal nonzero residues (-m/4) at the SAME right-half zero.
- carrierBaseLaurentDatum realizes those residues after carrier base accumulation.
- ratios across bases recover carrier holonomy.
- reflection changes carrier holonomy by reciprocal conjugation and leaves the common singular multiplicity datum unchanged.
```

Critical warning:

```text
tau15/tau51 at rho are NOT automatically the two mirror members rho/rho*.
```

The missing causal bridge is an independently justified incidence/routing map connecting:

```text
actual oriented prime sector
<-> ordered mirror member branch
```

without assuming oriented fidelity.

### CR-1 success condition

A valid contradiction would have the shape:

```text
same finite oriented singular object X
analytic/prime derivation : residue15(X)=residue51(X)
mirror-member carrier derivation under OFF : residue15(X)/residue51(X)=R^(-2d) != 1
```

Only if BOTH equalities refer to the same certified sector/member object.

If the incidence map is equivalent to `d=0`, CR-1 is rejected as target-strength.

## 5. Primary causal route CR-2 — positive radial excess vs independent prime budget

For the full Von-Mangoldt atoms define conceptually, before any Lean addition:

```text
A_rho(p,m)  = log(p) * p^(-m/2) * q(p,rho)^m
A_star(p,m) = log(p) * p^(-m/2) * q(p,rho*)^m
B_ON(p,m)   = 2*log(p)*p^(-m/2)*exp(-i*m*gamma*log p)
```

The phase-free symmetric radial excess is

```text
E_VM(p,m,rho)
  = |A_rho| + |A_star| - 2*log(p)*p^(-m/2)
  = 2*log(p)*p^(-m/2)*(cosh(m*d*log p)-1)
  >= 0,
```

with equality iff `d=0` for fixed `p,m>0`.

This is a discriminant, not a contradiction.

The only admissible producer is an independently derived PRIME-SIDE POSITIVE/CAPACITY law on the SAME finite functional, such that:

```text
- OFF contributes strictly positive cost;
- every other term has nonnegative cost or a proved bounded negative capacity;
- compensation by an arbitrary REST is impossible;
- the prime-side budget is proved without assuming RH or a bound equivalent to d=0.
```

Search existing candidates before inventing anything:

```text
Round26DR reflectedPairEnergy
smoothed explicit formula / Perron kernels
Chebyshev theta/psi Mellin split
zeta23 Az / zero pair hyperbolic block / pair ceiling
finite PSD / positive-index / rank constraints
Poisson/Parseval/Plancherel-like identities already in repo
```

A proposed bound chosen exactly so `E_VM=0` is target-strength and must be rejected.

## 6. Secondary route CR-3 — exact coupling q^{-m} vs q^{m}

Existing exact shapes:

```text
zero-side centered row at p^m  ~ C_rho * q(p,rho)^(-m)
full Von-Mangoldt atom         ~ log(p)*p^(-m/2)*q(p,rho)^(m)
```

Their formal product would cancel the entire radial/phase transport, but that product is NOT automatically a theorem of the explicit formula.

Task: identify the ACTUAL operation coupling these quantities in the real explicit formula (Mellin pairing, residue, convolution, transform, kernel evaluation, etc.).

Success requires an exact existing or newly derived identity from repository definitions. An invented pointwise product is forbidden.

The experiment must report exactly which of `{C_rho,d,gamma,branch,p,m}` survives the genuine coupling.

## 7. Causal gate G20

Every candidate contradiction must provide:

```text
OBJECT_X
OFF_CAUSE
OFF_CONSEQUENCE_A
INDEPENDENT_LAW_B
PROOF_SOURCE_A
PROOF_SOURCE_B
SAME_OBJECT_PROOF
DOMAIN_MATCH
ZEROHOOD_PROVENANCE_MATCH
BRANCH_IDENTITY_MATCH
NO_SMOOTHING_CERTIFICATE
NO_TARGET_STRENGTH_CERTIFICATE
LOGICAL_INCOMPATIBILITY_STEP
```

If any field is absent, status is `DETECTOR_OR_OPEN`, never `CONTRADICTION`.

## 8. Priority order

```text
P1 audit high-level analytic regularity m>=2 vs singular m=1
P2 CR-1 oriented singular/member incidence
P3 CR-2 positive finite budget / no-compensation
P4 CR-3 genuine explicit-formula coupling
P5 only then search new objects
```

The grammar/pivot remains provenance/context where relevant, but no new experiment is allowed to merely re-check unchanged labels or pivots.

## 9. Terminal status

```text
CONTRADICTION_FOUND=false
RH_PROVED=false
```
