# Audit CR-1 — résidu orienté et incidence miroir

## Même résidu réellement prouvé

Pour un même zéro droit fourni `rho`, une même fonction `Corr` analytique en `rho` et les deux
secteurs construits à partir du même cross/cobord :

```text
residue(orientedTau15Cont Corr, rho) = -mult(rho)/4
residue(orientedTau51Cont Corr, rho) = -mult(rho)/4.
```

Après accumulation, tau15 et tau51 utilisent encore le même `rho`, la même base `M` et la
même `accumulationConstant M`; leurs résidus au point translaté `1/2` sont tous deux
`carrierBaseLaurentDatum rho M`.

## Pourquoi ce n'est pas CR-1

Le rapport miroir est d'un autre type :

```text
carrierBaseLaurentDatum (reflectConjZero rho) M /
carrierBaseLaurentDatum rho M
```

et contient explicitement un rapport de sources et le facteur radial
`q_M(rho)*conj(q_M(rho))`. Il ne compare pas `tau15(rho)` à `tau51(rho*)`. Aucun théorème
d'incidence ne fait cette substitution.

La plus petite carte manquante est donc une route analytique indépendante qui prouve que les
deux secteurs orientés sont exactement les deux incidences ordonnées de `rho/rho*` sur un même
objet fini. La cohérence orientée directe déjà formulable est équivalente à la criticité et est
rejetée comme `TARGET_STRENGTH`.

## Commutateur de réflexion

Le cobord est holomorphe sur `Re(s)>0` et apporte un résidu nul localement. Cela ne suffit pas
pour donner un résidu nul au commutateur :

- `s -> 1-conj(s)` est antiholomorphe, donc le commutateur n'est pas une fonction méromorphe
  complexe ordinaire de `s`;
- au reflet gauche, la continuation du cross n'est pas certifiée par ET;
- la partie `Corr(reflect(s))-conj(Corr(s))` reste libre;
- la covariance fonctionnelle de `xi` contrôle un logarithmic derivative totalisé, pas la
  partie finie/résiduelle orientée de `Corr`.

Le facteur radial réfléchi n'est pas paradoxal : dans les Laurent data carrier il est absorbé
par l'accumulation/source réfléchie, tandis que le résidu singulier nu `-mult/4` reste commun.
Ce mécanisme explique pourquoi « même multiplicité » et « holonomies réciproques » coexistent.

```text
TAU_ORIENTATION_EQUALS_MIRROR_BRANCH_STATUS=NOT_FOUND
REFLECTION_COMMUTATOR_RESIDUE_STATUS=NOT_WELL_TYPED_AS_COMPLEX_RESIDUE_AND_CORR_LEFT_ROUTE_UNCONTROLLED
CANONICAL_CORR_STATUS=NOT_FOUND_TRIVIAL_EXPONENT_ONE_ONLY
CR1_CONTRADICTION=false
```
