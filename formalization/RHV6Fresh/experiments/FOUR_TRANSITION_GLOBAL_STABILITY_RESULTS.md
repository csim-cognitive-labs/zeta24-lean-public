# Four-transition global stability — results on `main`

Date: 2026-10-24. Base: `33bc716d`.

This report records only deductions checked from the current repository and
universal symbolic arguments. It does not turn the historical finite-window
experiments into proofs and it does not claim RH.

## 1. Exact grammar and the real state space

For primes greater than 3, the state is the residue `1` or `5` modulo 6. The
four edge types are `1→1`, `1→5`, `5→1`, and `5→5`, but edges are ordered: the
target of one edge is the source of the next. Thus the edge alphabet is not a
free four-letter shift.

For a word of `L` edges there are `2^(L+1)` anchored state paths, whereas
there would be `4^L` free edge words. After projecting to gap classes modulo 6,
the two all-zero state lifts are identified. This explains the historical
seven observed length-two classes; it is not a missing eighth transition.

The nonzero gap classes alternate `2,4,2,4,...`, with zero classes allowed
between them. The state anchor, holding times, actual gaps, positions, and
weights must be retained; the projected gap word alone is insufficient.

## 2. New Lean result: G4

`experiments/TDD_GrammarWeightedG4.lean` proves, for every finite two-state
path and arbitrary real weights, the exact identity

```text
Σ ((sᵢ − sᵢ₊₁)/2) wᵢ
 = (s₀w₀ − sₙwₙ₋₁
    + Σ_{1≤i≤n−1} sᵢ(wᵢ − wᵢ₋₁))/2.
```

The same file proves the following consequence. If the total variation of the
weights satisfies

```text
Σ |wᵢ − wᵢ₋₁| ≤ 2M − |w₀| − |wₙ₋₁|,
```

then the oriented weighted channel is bounded by `M`. The Lean theorem does
not infer this variation inequality from unimodality. For a nonnegative
unimodal sequence with maximum `M`, the exact discrete identity is

```text
Σ |wᵢ₊₁ − wᵢ| = 2M − w₀ − wₙ₋₁.
```

The endpoint cases are included: if the sequence is wholly increasing or
wholly decreasing, the maximum is an endpoint and the same formula reduces to
the ordinary telescoping variation. Thus the paper-level application must
first prove unimodality and then separately instantiate this identity; it must
not replace `M` by the terminal value in the general Lean hypothesis.

For `w_X(t)=log(t)(X−t)` on `3<t≤X`,

```text
w'_X(t)  = X/t − 1 − log t,
w''_X(t) = −X/t² − 1/t < 0.
```

Therefore the sampled weights are unimodal. Combined with the exact variation
identity above, the paper-level instantiation gives

```text
|M₁₅(X) − M₅₁(X)| ≤ max_{p≤X} log(p)(X−p) ≤ X log X.
```

This is a uniform-in-the-number-of-transitions improvement over the earlier
constant-factor variation bounds. It is still order `X log X`; it does not
bound the common channel or the centered remainder.

The Lean theorem has no RH premise and uses only `propext`, `Classical.choice`
and `Quot.sound` through Mathlib.

## 3. Consecutivity route

For consecutive primes `p<q`, every integer strictly between them is
composite. Equivalently, every such integer has a prime divisor `d` with
`d²≤m`. Selecting the least prime divisor gives disjoint classes of
certificates, but the certificate identity is a covering statement, not yet a
signed cancellation estimate for the weighted prime mass.

The exact gap decompositions must keep two quotients distinct:

```text
g = 6 k_cell − 2a = 6 k_rem + 3a² + a,
k_cell = k_rem + 1_{a=1}.
```

This route identifies the missing arithmetic input: a bound on the weighted
effect of the covered composite candidates. No such bound was proved here.

## 4. Four mass coordinates

For sector masses `M_ab`, use

```text
C = Σ M_ab,  S = Σ a M_ab,  T = Σ b M_ab,  P = Σ ab M_ab,
M_ab = (C+aS+bT+abP)/4.
```

G4 controls one oriented combination (`S−T`). The exact positivity and the
four-sector decomposition do not control `C` or `P`. The common-shift
countermodel in `TDD_GrammarChannelObstructions.lean` remains valid, so no
global remainder bound follows from G4 alone.

## 5. Status of the infinite analytic route

The natural Dirichlet sectors are

```text
D_ab(z) = Σ_{s_n=a, s_{n+1}=b} log(p_n) / p_n^z.
```

For `Re z>1`, each is absolutely convergent by comparison with
`Σ_{n≥2} log(n)/n^σ`; their sum is the prime-only logarithmic derivative with
the finite exclusions at 2 and 3. The von Mangoldt series additionally
contains all prime powers.

The current grammar supplies a finite-state partition and the G4 weighted
identity, but no nontrivial analytic continuation of the common sector into
`Re z>1/2`. Producing that continuation would already be a critical RH-strength
statement and cannot be used as an assumption. The unresolved object is the
centered common channel after prime powers, small-prime terms, and the pole
term are restored.

## 6. Radial route and terminal status

The exact normalized mode relation is

```text
e^(−iTh) f_{β,T}(u+h) = e^((β−1/2)h) f_{β,T}(u).
```

It characterizes radial neutrality, but it does not derive neutrality from the
prime grammar. Existing rigidity theorems show that a genuine OFF member
cannot be erased by merely changing spectral representation and that OFF forces
`remainderExponent > 1/2`. They do not supply the opposite bound.

Consequently the terminal implication remains open:

```text
prime grammar and exact divisibility constraints
  → common centered remainder bound at the critical exponent
  → ON conservation / RH.
```

The historical terminal goal `authentic_engaged_cascade_forbids_insertion`
must remain visible and is not discharged by this report.

## 7. Net scientific gain

The project now has a formally checked one-maximum bound for the oriented
weighted channel, a corrected distinction between projected gap classes and
state paths, and an exact identification of the missing quantity: a signed
common-channel estimate using the least-factor coverage of composite
intermediate integers. No spectral degree of freedom in `β` has yet been
eliminated by that estimate.

## 8. Additive causal dossier, 24 October 2026

Read `GRAMMAR_STABILITY_ADVANCED_CAUSAL_AUDIT_20261024.md` and the six mathematical reports it accompanies. T1 is proved on paper by an explicit locally uniform tail estimate; T2 by normal convergence. The distinction between paper proofs and existing Lean results is preserved. The common channel has a meromorphic continuation through the zeta identity; its centered holomorphy in the critical half-plane remains unproved.

The new least-factor formula expresses the common prime channel as all coprime candidates minus uniquely attributed composites. A tested absolute-tail bound converges only for Re z>1. The missing progress is signed cancellation before absolute values, including the excursion moments and the prime-power corrections. No power-exponent improvement or ON-conservation claim is added.
