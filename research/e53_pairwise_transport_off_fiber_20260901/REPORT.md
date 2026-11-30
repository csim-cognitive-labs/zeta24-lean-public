# E53 — EXPÉRIENCE PAIRWISE : ÉCART ZÉRO, TRANSPORT DES DEUX EXTRÉMITÉS ET FIBRE OFF

Date : 2026-09-01

Base : `bdcfc6707b366623c7bfff157d6db08cb9ac8f8f`

```text
EXPERIMENT_EXECUTED = true
PAIR_OBJECT_USED = true
TOWER_MEMBERWISE_ONLY = true
RAW_ZERO_GAP = DeltaT_between_two_ordered_members
OFF_RADIAL_INFORMATION_RETAINED = true
RH_CLAIM = false
```

## 1. Question testée

La question n'est plus « que devient un zéro isolé dans la Tour ? ».

Le passage primaire est :

```text
rho_i   = beta_i   + i T_i
rho_i+1 = beta_i+1 + i T_i+1
DeltaT_i = T_i+1 - T_i
```

La Tour transporte ensuite `rho_i` et `rho_i+1` séparément.

Pour un contrôle OFF à hauteur fixée :

```text
rho  = beta     + iT
rho* = 1-beta   + iT
DeltaT = 0
DeltaBeta = 1-2 beta != 0.
```

Le contrôle conserve donc la composante radiale que l'ancienne injection E50 avait perdue.

## 2. Sources

- `research/e45_corrected_tower_three_prime_gap_audit_20260901/RESULTS.json`
- `research/e50_preoff_zero_gap_grammar_rigidity_20260901/RESULTS.json`
- `research/e48_off_mirror_tower_sliver_visibility_20260901/RESULTS.json`
- `research/tour10bj_signal_density_lifted_rigidity_20260812/REPORT.md`
- `research/tour10bk_stripped_height_fiber_rank_20260812/RESULTS_SUMMARY.json`
- `research/ordered_height_fiber_prefix_boundary_20260820/H10_TYPE_AUDIT.md`
- `research/ordered_height_fiber_prefix_boundary_20260820/h11_curl_falsification_probe_output.json`
- `formalization/rh_gap_criterion/RhGapCriterion/Round26B4OrderedConstellationView.lean`
- `formalization/rh_gap_criterion/RhGapCriterion/Round26B4ConstellationGapPattern.lean`
- `formalization/rh_gap_criterion/RhGapCriterion/ScientificRebuild20260829/PreOffTransformedZeroGap.lean`
- `formalization/rh_gap_criterion/RhGapCriterion/ScientificRebuild20260829/PreOffTowerPrimeGapCoupling.lean`

## 3. Vrais passages Z_i -> Z_(i+1), coeur E41/E45

Les 15 membres E41 donnent 14 passages réels.

| Passage | DeltaT | centres E41 | gap entre centres | différence de span Tour sur cette arête |
|---|---:|---:|---:|---:|
| Z1→Z2 | 6.887314497037 | 3→5 | 2 | 1.119883164993 |
| Z2→Z3 | 3.988817941374 | 5→7 | 2 | 0.427212131616 |
| Z3→Z4 | 5.414018545714 | 7→11 | 4 | 0.778922066658 |
| Z4→Z5 | 2.510185461880 | 11→13 | 2 | 0.133479028285 |
| Z5→Z6 | 4.651116571086 | 13→17 | 4 | 0.397163862747 |
| Z6→Z7 | 3.332540853322 | 17→19 | 2 | 0.117986007039 |
| Z7→Z8 | 2.408354268768 | 19→23 | 4 | 0.146463512544 |
| Z8→Z9 | 4.678077600252 | 23→29 | 6 | 0.345170764639 |
| Z9→Z10 | 1.768681596505 | 29→31 | 2 | 0.037546499412 |
| Z10→Z11 | 3.196489000042 | 31→37 | 6 | 0.180022404163 |
| Z11→Z12 | 3.475926219349 | 37→41 | 4 | 0.113578781519 |
| Z12→Z13 | 2.900796305539 | 41→43 | 2 | 0.043977461047 |
| Z13→Z14 | 1.484734522007 | 43→47 | 4 | 0.042037086821 |
| Z14→Z15 | 4.280765523472 | 47→53 | 6 | 0.163709839144 |

Résultat :

```text
REAL_ADJACENT_PAIR_COUNT = 14
DeltaT > 0 = 14/14
E41 centers are consecutive primes = 14/14
same-edge Tower span difference > 0 = 14/14
full two-prime passage signature nonidentity = 14/14
min DeltaT = 1.484734522007457
min Tower span difference = 0.037546499412217
```

La positivité de `DeltaT` est ici un contrôle fini. Pour deux membres DISTINCTS déjà supposés centraux, la positivité locale se déduit en outre de l'ordre `(T,beta)` : même `T` et même `beta=1/2` signifieraient le même complexe.

## 4. 75 fibres OFF conditionnelles, avec DeltaBeta conservé

Grille :

```text
15 hauteurs réelles
x beta in {.10,.25,.40,.45,.49}
x miroir 1-beta
= 75 fibres OFF conditionnelles.
```

Pour chaque cas :

1. `DeltaT = 0` exactement par construction du miroir fonctionnel ;
2. `DeltaBeta != 0` ;
3. les contacts directs et miroir sont calculés séparément ;
4. on cherche séparément le premier étage contenant au moins trois premiers ;
5. on mesure aussi le rang radial à deux échelles premières canoniques autour du pivot.

Résultats globaux :

```text
OFF_CASES = 75
DeltaT = 0 = 75/75
DeltaBeta != 0 = 75/75
left contacts distinct = 75/75
right contacts distinct at first >=3-prime stage = 75/75
radial rank = 2 = 75/75
same first >=3 prime set direct/mirror = 75/75
same two first prime gaps direct/mirror = 75/75
```

Détail du témoin de rang :

| beta / miroir | cas | min |det| | max |det| | même premier triplet |
|---|---:|---:|---:|---:|
| 0.10/0.90 | 15 | 0.10931478335 | 0.749555062752 | 15/15 |
| 0.25/0.75 | 15 | 0.0683010366441 | 0.462162700916 | 15/15 |
| 0.40/0.60 | 15 | 0.0273159561846 | 0.18351468983 | 15/15 |
| 0.45/0.55 | 15 | 0.0136576596478 | 0.0916611310245 | 15/15 |
| 0.49/0.51 | 15 | 0.00273151154929 | 0.0183260710743 | 15/15 |

Le déterminant utilisé est celui de la fibre réfléchie sur deux échelles premières distinctes. Sa magnitude est

```text
|(p/q)^delta - (q/p)^delta|,
delta = beta - 1/2.
```

Il vaut `0` pour `beta=1/2` et est strictement positif pour `beta!=1/2`.

## 5. Finding principal : les DEUX GAPS PREMIERS LOCAUX ne suffisent pas

C'est le résultat le plus important de cette expérience.

Dans les 75 cas OFF :

```text
rho != rho*
DeltaT = 0
contacts(rho) != contacts(rho*)
radial rank = 2
```

mais néanmoins :

```text
first-three-prime readout(rho)
=
first-three-prime readout(rho*)
```

dans `75/75` cas, donc les deux gaps lus à ce niveau sont eux aussi identiques dans `75/75`.

Ainsi la propriété

```text
les deux gaps premiers sont strictement positifs
```

ne peut PAS, à elle seule, exclure

```text
DeltaT = 0
```

du côté des zéros.

Ce n'est pas parce que le zéro gap est faux ; c'est parce que le triplet premier local est encore aveugle à la dispersion radiale de la fibre.

## 6. La différence OFF existe bien : trois contrôles indépendants

### 6.1 Rang radial

E53 :

```text
critical fiber beta=.5 -> determinant = 0 -> rank 1
OFF reflected fiber    -> determinant != 0 -> rank 2
75/75 OFF cases rank 2
```

### 6.2 Tour multistage E48

E48 a déjà montré sur la même grille 15x5 :

```text
eventual prime-content divergence = 75/75.
```

Donc l'égalité du triplet local n'est PAS une égalité de toute la trajectoire Tour.

Les deux cellules peuvent lire le même axe et le même environnement local pendant plusieurs étages, puis leur séparation radiale persistante devient arithmétiquement visible.

### 6.3 Rectangle/curl H11

Le contrôle historique H11 a testé :

```text
62,400 blocs
6 beta
40 hauteurs
2 classes de blocs par beta.
```

À `beta=.5` :

```text
curl = 0 sur 10,400/10,400 blocs.
```

Pour les cinq valeurs OFF `.49,.4,.25,.6,.75` :

```text
curl non nul sur 52,000/52,000 blocs.
```

Le rectangle row-sensitive distingue donc extrêmement nettement la fibre centrale de la fibre radiale OFF.

## 7. Ce que l'expérience réfute

Les routes suivantes sont rejetées comme suffisantes :

```text
prime gap > 0 -> DeltaT > 0                         FALSE as a direct implication
same local prime triplet -> same zero member        FALSE
same two local prime gaps -> same zero member       FALSE
DeltaT=0 -> full transformed zero passage = 0       FALSE
first 3-prime readout alone excludes OFF            FALSE
```

Pour un miroir OFF fidèle :

```text
DeltaT = 0
mais
DeltaBeta != 0
donc
full transformed passage != 0.
```

## 8. Ce que l'expérience confirme

```text
NON-OFF distinct pair:
  if both beta=1/2, same height is impossible.

OFF:
  same-height distinct mirror is compulsory.

Therefore:
  a zero gap DeltaT=0 is not an identity of members;
  it is evidence of a multi-row height fiber / radial dispersion.
```

L'objet correct n'est donc pas seulement le scalar `DeltaT`, ni seulement les deux gaps premiers, mais :

```text
HEIGHT FIBER
+ ordered zero gap
+ complete member identity
+ memberwise contacts
+ memberwise Tower
+ row-sensitive two-prime / Perron / curl observable
+ canonical prime grammar.
```

## 9. Contrôle de la preuve existante

Le réaudit H10 du dépôt avait déjà recherché la loi exactement nécessaire.

Il conclut qu'aucun théorème actuel ne transforme une condition purement première/grammaticale (`p`, `gnat`, transitions, patterns, familles, assembly) en une contrainte de VALEUR sur les lignes complexes `zeroPrimeStepContribution rho ...`.

Le niveau `CompleteGrammarBlock`/`EncZ=M` est row-blind : il transporte positions, gaps, transitions et patterns, mais ne contraint pas à lui seul la valeur analytique individuelle en `rho`.

Le type manquant identifié par H10 est de la forme :

```text
prime-only / grammar condition on the same real assembly block
->
row-sensitive complex value constraint
```

sur `zeroPrimeStepContribution`, `sourceRowDifference` ou `mixedRowColumnCurl`.

Ce résultat d'audit est cohérent avec E53 :

- le triplet et les deux gaps locaux restent identiques sous OFF ;
- le rang/curl row-sensitive voit immédiatement OFF ;
- E48 voit OFF plus tard dans le contenu premier multistage.

## 10. Nouvelle réduction du verrou

Le problème est maintenant réduit à ceci :

```text
A. OFF -> same-height fiber with >=2 radial rows             COMPILED / exact
B. central distinct pair -> DeltaT>0                         local derivation
C. OFF radial rank >=2                                      exact detector
D. OFF row-sensitive curl !=0                                52,000/52,000 finite control
E. OFF multistage prime-content divergence                   75/75 finite control
F. local prime gaps remain positive and can stay identical   75/75
G. independent prime/grammar law forbidding radial rank>1
   or forcing the relevant row-sensitive boundary value      NOT PROVED
```

Le verrou n'est donc plus « trouver une différence OFF ». Elle est trouvée de plusieurs façons.

Le verrou est :

```text
PROUVER qu'un vrai passage/fibre zéro,
parce qu'il est rattaché au même système premier canonique rigide,
doit satisfaire une loi row-sensitive qui interdit la fibre de rang >=2.
```

Cette loi ne peut pas être seulement une propriété de positivité de `gnat`.

## 11. Statut scientifique

```text
PAIRWISE_ZERO_OBJECT_CORRECTED = true
REAL_15_PAIR_CONTROL = 14/14 positive DeltaT
REAL_100_PAIR_CONTROL_FROM_E50 = 99/99 positive DeltaT
OFF_FIBER_TESTS = 75
OFF_RAW_ZERO_GAP = 75/75 zero
OFF_RADIAL_RANK = 75/75 rank2
OFF_LOCAL_TWO_PRIME_GAPS_DIFFER = 0/75
OFF_EVENTUAL_MULTISTAGE_CONTENT_DIFFER = 75/75
H11_OFF_CURL_NONZERO = 52000/52000
PRIME_ONLY_ROW_SENSITIVE_BOUNDARY_LAW = NOT_PROVED
RH_PROVED_BY_E53 = false
```

## 12. Conclusion

L'expérience confirme la correction de logique : la comparaison terminale doit commencer par **deux zéros / une fibre de hauteur**, pas par un zéro isolé.

Un passage NON-OFF possède nécessairement un gap de hauteur positif entre deux membres distincts centraux.

Un OFF crée au contraire une fibre multi-lignes de même hauteur et donc un gap de hauteur nul quelque part dans la fibre ordonnée.

Mais cette fibre OFF peut conserver exactement le même premier triplet et les mêmes deux gaps premiers localement. La contradiction ne peut donc pas être « zéro gap nul contre prime gap positif » prise isolément.

La contradiction, si elle existe dans les objets déjà construits, doit être :

```text
zero gap nul
+ fibre radiale de rang >=2
+ identité complète des membres conservée
+ même système premier canonique
+ loi row-sensitive première/grammaticale
->
impossibilité de la fibre OFF.
```

E53 localise donc le verrou avec davantage de précision que E50-E52 : **la pièce manquante est la loi de bord row-sensitive prime/grammaire, pas un nouveau détecteur OFF**.
