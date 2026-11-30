# OFF orientation collapse inside the intrinsic zero grammar G^Z

Date: 2026-08-24

## Finding

The historical intrinsic zero grammar uses a binary member state that distinguishes

```text
critical-line member
vs
off-critical member.
```

It does **not** retain the sign of `Re rho - 1/2`.

For a hypothetical OFF mirror pair

```text
rho  = 1/2 - |d| + i gamma
rho* = 1/2 + |d| + i gamma,
```

both members are off the line, hence both receive the same `zeroMemberState = 5`.

Therefore the intrinsic pair transition is a `5 -> 5` maintain transition even though:

```text
rho != rho*
Re rho < Re rho*
Im rho = Im rho*
radial orientation is nonzero and signed
exact height separation is 0.
```

## Formal repository evidence

`Round26ANGrammarRigidityRestoration` proves:

1. `zeroMemberTransition_height_blind`: intrinsic zero transition depends only on the critical/off status of the two members and is blind to height;
2. `GZ_transition_does_not_determine_internal_gap`;
3. `GZ_internal_gap_does_not_determine_transition`.

Thus the prime bidirectional projection law between transition and gap has already been formally refuted on this intrinsic zero grammar in both directions.

## Anti-smoothing interpretation

The map

```text
rho -> zeroMemberState rho
```

is non-injective on the active OFF trouble signature. In particular it identifies the two mirror sides:

```text
sign(d) = -1  -> 5
sign(d) = +1  -> 5.
```

It therefore destroys:

- left/right mirror orientation;
- sign of the radial defect;
- the fact that reflection swaps the two radial sides;
- any possibility of reading the mirror pair itself as an oriented `tau15/tau51` passage.

This object may remain useful descriptively, but it is **SMOOTHING / NON-LOAD-BEARING** for any terminal route whose consequence needs orientation.

## Relation to the reconstructed grammar M^Z

This does not contradict the certified equality between reconstructed grammar and prime grammar.

`Round26AN` already distinguishes the two objects:

```text
intrinsic zero grammar G^Z
vs
complete grammar reconstructed through zerosPrimePosition/zerosPrimeGap.
```

The reconstructed object becomes rigid because the reconstructed position/gap triplet has already been identified with the prime triplet. That equality occurs after member identity has been erased.

Therefore:

```text
G^Z intrinsic: keeps members but amputates metric/orientation rigidity
M^Z reconstructed: recovers prime rigidity but is member-blind/offline-blind
```

This is a central architecture split.

## Consequence for current research

A terminal contradiction cannot pass exclusively through either side:

- `G^Z` alone loses the prime rigidity needed for exclusion;
- reconstructed `M^Z` alone loses the member orientation/gap-zero trouble needed for discrimination.

The missing bridge must keep both at once:

```text
exact ordered member pair
+ signed radial side/orientation
+ exact zero gap
+ complete prime block provenance
+ prime rigidity
```

without first applying either of the two lossy projections above.

## Candidate orientation contradiction exposed, not proved

On a genuine first return, the same fixed ordered mirror pair is defective at endpoint columns with opposite prime orientations `tau15/tau51`.

If a lossless zero-prime partnership carried a **single canonical cross-layer orientation map**, the fixed pair orientation could not simultaneously be identified with two opposite prime orientations without an explicit reversal action.

Current crosswalk does not impose such a map: prime labels are row-blind and identical on the two rows. Hence no contradiction follows yet.

This is the exact place where a new independent orientation-naturality law would have to live.

## Status

```text
INTRINSIC_GZ_PRESERVES_SIGNED_OFF_ORIENTATION = false
INTRINSIC_GZ_TRANSITION_HEIGHT_SENSITIVE = false
INTRINSIC_GZ_GAP_TRANSITION_BIDIRECTIONALITY = formally_refuted
RECONSTRUCTED_MZ_PRESERVES_MEMBER_ORIENTATION = false
CURRENT_LOSSLESS_OBJECT = ordered pair + raw carrier + real prime block, kept in parallel
NEW_CONTRADICTION = false
NEW_ARCHITECTURAL_ABSORPTION_POINT = true
```
