# Integration instructions — current VPS HEAD + transformed-zero-grammar work

The GitHub connector used for this work initially saw remote `main` at `84f2ce1b`, while the VPS report supplied by the user had local `HEAD_FINAL = be8b8f15` after Tour 10DV.

Therefore the commits of this work intentionally add NEW files only and must be merged into the VPS HEAD before the master files are edited.

## Commits created

- `307fd95e4db475f5f2122b73407fb4d942b9ca03` — normative transformed-zero-grammar reorientation document
- `d433f829910c18893b72ccfff5de5c3fc453f995` — `Round26EPTransformedZeroGrammar.lean`
- `3f3041a5c0211c672e791f3565ae55bd8ef1a7ef` — numerical control script
- `7b3ef1115d128a7a621a460ed37e963c13a4fd46` — numerical results

## Safe integration on the VPS

From the local `main` containing Tour 10DV:

```bash
git status --short
git fetch origin
git merge --no-ff origin/main
```

Because the transformed-grammar commits add unique paths only, this merge should not overwrite the 10DV files. Resolve nothing by deleting 10DV work.

Then update the current root import graph on the merged HEAD:

```lean
import RhGapCriterion.Round26EPTransformedZeroGrammar
```

Do not use the stale remote root file as the replacement body; append the import to the current merged root.

## Master documents to modify on the merged HEAD

Update all current master documents that exist on the VPS, at minimum:

- `CLAUDE.md`
- `docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md`
- `docs/RH_STRATEGIE_SEMANTIQUE.md`
- `docs/RH_STRATEGIE_MATHEMATIQUE.md`

If the current HEAD still treats any of the following as masters, update them consistently rather than leaving contradictory instructions:

- `docs/Strategie_Fondatrice_Recherche_RH.md`
- `docs/RH_TERMINAL_CLOSURE_GRAPH.md`
- `docs/RH_MASTER_SOLUTION.md`

## Normative semantic replacement

Replace every statement that treats the zero-side grammar as only the old reconstructed `M^Z = M` with the two-level statement:

```text
DISCRETE SKELETON:
  forget(Mtilde^Z_rho) = M

INDIVIDUAL ZERO GRAMMAR:
  Mtilde^Z_rho = M semidirect-product kappa_rho
```

where

```text
kappa_rho(n)
 = exp(-(rho-1/2)*(log p(n+1)-log p(n)))
 = towerCharacter(p(n+1),rho) / towerCharacter(p(n),rho).
```

The old `M^Z=M` theorem remains valid and must NOT be deleted. Reclassify it as the projection forgetting the complex individual-member fibre.

## Normative orientation replacement

Record as canonical:

```text
I15 - I51 = signed coboundary
I15 + I51 = cross
```

and after tower lift:

```text
E15_rho - E51_rho = signedCoboundary * kappa_rho
E15_rho + E51_rho = cross * kappa_rho.
```

Energy/norm/square objects are AUXILIARY ONLY. The orientation-bearing object is pre-square.

## New primary closure graph

```text
canonical prime grammar M
-> signed tau15/tau51
-> transformed zero grammar Mtilde^Z_rho
-> true-zero arithmetic / meromorphic realization
-> locally uniform + holomorphic signed coboundary channel on Re s>0
-> zero coboundary residue
-> sector_tau15_eq_tau51_of_coboundary_zero
-> equal actual oriented sector residues
-> weld residues to TrueZeroReflectedCrossOperator off-diagonal entries
-> orientedFidelitySurface
-> GrammarTowerZeroFidelityObject
-> RiemannHypothesis
```

## Highest-priority Lean theorem sequence

1. `coboundaryChannel_uniformCauchyOn_compact_re_gt_zero`
2. `coboundaryChannel_holomorphicOn_re_gt_zero`
3. exact agreement with `grammarSectorPrimeDirichlet tau15 - grammarSectorPrimeDirichlet tau51` on `Re s > 1`, including the finite initial correction
4. `actual_oriented_sector_coboundary_residue_zero`
5. apply existing `sector_tau15_eq_tau51_of_coboundary_zero`
6. weld actual sector residues to the 10DS/10DV true-zero cross operator entries
7. derive `orientedFidelitySurface`
8. instantiate the 10DU TDD object and close RH only if all previous steps are unconditional

## Compact-uniform proof strategy

Round26DE already proves pointwise Cauchy convergence using a majorant parameterized by `sigma = Re s > 0` and a factor `||s||`.

For a compact `K` contained in `{s | 0 < Re s}` define / obtain:

```text
sigma0 = min_{s in K} Re s > 0
M      = max_{s in K} ||s|| < infinity.
```

Uniformize every DE estimate by:

```text
p^(-Re s) <= p^(-sigma0)
p^(-Re s - 1) <= p^(-sigma0 - 1)
||s|| <= M.
```

Use the existing summable real majorant with `sigma0`. Boundary terms and the majorant tail then tend to zero independently of `s in K`. This should yield uniform Cauchy convergence on `K`.

Each finite partial sum is entire in `s`; apply the locally uniform limit theorem to obtain holomorphy.

Do not claim this until Lean compiles it.

## Experiments

Keep all experiment outputs `PROOF_PREMISE=false`.

The committed controls already show:

- cocycle composition error <= `9.071e-15`;
- reflection error <= `4.965e-16`;
- tau15/tau51 sign is destroyed by squaring;
- reflected cross-scale signatures are equal in the beta=1/2 control and radially distinct for beta=0.3/0.7;
- finite compact-grid coboundary tails decrease across the tested truncations;
- scalar energy cannot distinguish phase configurations that Hermitian cross correlation distinguishes;
- an arbitrary off-line complex point satisfies the transformed-grammar algebraic identities, so a true-zero meromorphic weld remains mandatory.

## Required final validation

After integration:

```bash
lake env lean RhGapCriterion/Round26EPTransformedZeroGrammar.lean
lake build RhGapCriterion
```

Require:

```text
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS = [propext, Classical.choice, Quot.sound]
```

Do not set `RH_FOUND=true` unless `orientedFidelitySurface` is derived unconditionally and the 10DU object is actually instantiated.
