# Correction du harnais 10AU — diagnostic du verdict `IMPLEMENTATION_INVALID` (2026-08-10, tour 10AV)

## Ce qui a été observé

Le premier passage `--prime-count 20000 --dps 80` (conservé intégralement dans
`rung_20000_harness_v1/`) a rendu :

```text
final_verdict            = IMPLEMENTATION_INVALID
invalid_case_count       = 1
challenged_case_count    = 0
supported_case_count     = 126
max_formula_relative_error  = 4.68814534375e-75
max_symmetry_relative_error = 3.86900351268e-75
```

Les contrôles d'algèbre **C1** et **C2** passent très largement (`< 1e-60`). Le seul cas
invalide est un contrôle de ligne critique :

```text
beta=0.5, gamma=1000 : last_nonincrease_index = 19997, attendu 19998
```

## Diagnostic

Ce n'est pas un fait mathématique, c'est un défaut du harnais.

Sur la ligne critique `rho = sigma`, donc `D(x) = 0` identiquement. Mais le scan décidait
`q0 < q1` à partir de la **forme fermée**, où pour `beta = 1/2` les deux exposants valent
exactement `1` :

```text
Q(x) = A*x + B*x + 2*C*x   avec   A = B  et  C = -A.
```

Les coefficients sont calculés séparément, donc `A + C` ne vaut pas exactement `0` mais
`-1.9176e-93`. Il y a annulation catastrophique de deux termes de taille `~2e-7` : à `dps=80`,
la résolution absolue sur cette magnitude est `~2e-87`, et le résidu observé (`±1e-87`) est
exactement du bruit de quantification. Vérification directe :

```text
i=19998 : q0 = -1.0054e-87 , q1 = -5.0269e-88   -> q0 < q1 est VRAI (par bruit)
```

Le signe de chaque pas est donc un tirage au sort. 8 des 9 contrôles de ligne critique sont
passés par chance, le neuvième non.

## Correction appliquée

Dans `scan_case`, la revérification haute précision porte désormais sur l'**objet direct**
`|D(x)|^2` (`direct_norm_sq`) au lieu de la forme fermée.

C'est strictement plus fidèle à l'objet préenregistré : sur la ligne critique `rho` et `sigma`
sont le même `mpc`, la soustraction est exactement nulle, et il n'y a plus d'annulation dans le
chemin de décision. Le contrôle **C2** certifie par ailleurs que les deux écritures coïncident
partout où il n'y a pas d'annulation.

Cette correction :

- ne modifie **aucune grille** (`BETAS`, `GAMMAS`, échelles premières inchangées) ;
- ne modifie **aucune tolérance** (`1e-60`, `1e-12`, `dps` inchangés) ;
- ne comporte **aucun cas particulier** pour `beta = 1/2` — la revérification directe
  s'applique uniformément à tous les cas ;
- ne supprime aucun cas négatif ; le passage v1 est conservé tel quel.

Elle ne relâche donc pas un critère après lecture des résultats : elle retire une annulation
numérique du chemin de décision.

## Portée

Cette expérience reste un contrôle de falsification et n'est **jamais** une preuve. La
propriété testée, `ReflectedDifferenceEventuallyStrictOnPrimes`, est de toute façon **démontrée
formellement** au tour 10AV dans
`RhGapCriterion/Round26AVReflectedDifferenceClosedForm.lean`, indépendamment de tout résultat
numérique. La preuve Lean ne dépend d'aucun fichier de ce dossier.
