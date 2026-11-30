# E44 — replay quartet OFF complet sur les quinze hauteurs numériques

## Statut scientifique

`COUNTERFACTUAL_OFFLINE_QUARTET_INTERVENTION`.

Les points OFF ne sont pas présentés comme des zéros effectivement observés. Les quinze valeurs de `|gamma|` sont exactement celles du tableau E44 autonome sur les quinze premiers zéros numériques cross-checkés. L'intervention remplace uniquement la position radiale par le quartet complet :

```text
rho               = 3/5 + i gamma
1-conj(rho)        = 2/5 + i gamma
conj(rho)          = 3/5 - i gamma
1-rho              = 2/5 - i gamma
```

Les quatre membres sont conservés séparément.

## Audit des expériences quartet antérieures

Avant ce replay, le dépôt contenait déjà trois campagnes réellement quartet-aware :

- E27 `full_offline_vm_quartet_20260824` : quatre branches séparées, 100 premiers, étages 1/2/4/8, 1600 lignes ;
- E29 `quartet_zerohood_consumption_20260824` : quatre porteurs séparés, 100 premiers, étages 1/2/4/8, 1600 landings ;
- E30 `off_on_vm_tower_comparison_20260824` : quartet OFF complet comparé aux contrôles ON, 100 premiers, étages 1/2/4/8.

Mais ces campagnes utilisent essentiellement le même quartet symbolique `3/5,2/5` avec une hauteur symbolique non nulle. Elles ne constituent donc pas quinze essais à quinze hauteurs numériques distinctes.

Verdict d'audit avant cette expérience :

```text
FULL_QUARTET_CAMPAIGNS_ALREADY_EXECUTED = 3
DISTINCT_NUMERICAL_TRUE_HEIGHTS_TESTED_AS_FULL_OFF_QUARTETS = 0
SYMBOLIC_OFF_RADIAL_CONFIGURATION = beta 3/5 versus 2/5
```

Ce replay ajoute pour la première fois quinze quartets OFF complets portant les quinze hauteurs numériques de la table E44.

## Convention de branche pour les deux hauteurs

À hauteur positive, branche `k=0`.

Sous conjugaison, `gamma -> -gamma`. Pour conserver exactement la même cellule géométrique, l'indice de branche devient `-k-1`, donc ici `k=-1`. Les deux contacts sont alors les mêmes mais dans l'ordre inverse.

Ce choix est testé numériquement pour chacun des quinze quartets.

## Résultats globaux

```text
quartet_count = 15
off_member_inversions = 60
all_four_members_retained = true
branch_summation_used = false
load_bearing_aggregation_used = false
max_beta_roundtrip_error = 4.70182028268081e-78
max_gamma_roundtrip_error = 1.28193126989683e-78
max_conjugate_contact_reversal_error = 0.0
```

Les quinze cellules critiques sont strictement situées, bord par bord, entre les deux cellules OFF de hauteur positive :

```text
cell(beta=3/5) < cell(beta=1/2) < cell(beta=2/5)
```

pour le bord gauche comme pour le bord droit, 15/15.

## Readout E44

Pour chaque hauteur :

```text
critical member beta=1/2 : D = 0
OFF direct beta=3/5      : D = -pi/3
OFF reflected beta=2/5   : D = +pi/2
```

La conjugaison conserve le même readout radial : les deux membres de hauteur négative portent respectivement les mêmes défauts `-pi/3` et `+pi/2`.

Le bookkeeping symétrique donne donc :

```text
same-height mirror D sum = pi/6
full quartet D sum       = pi/3
```

Ces sommes sont seulement des diagnostics de contrôle ; aucune conclusion terminale n'utilise leur agrégation.

## Tableau ON versus OFF quartet

La colonne `p_n` est uniquement le premier canonique de même rang fourni par la reconstruction première ; il n'est pas utilisé pour produire les contacts de ce tableau.

| n | |gamma| | p_n | E44 ON beta=1/2 | OFF upper beta=3/5 | OFF upper beta=2/5 |
|---:|---:|---:|---|---|---|
| 1 | 14.134725141735 | 2 | 1.1147483973–1.3922057199 | 1.1141914235–1.3915101171 | 1.1153059282–1.3929020185 |
| 2 | 21.022039638772 | 3 | 1.0763656280–1.2498618384 | 1.0761222603–1.2495792430 | 1.0766091059–1.2501445618 |
| 3 | 25.010857580146 | 5 | 1.0639680664–1.2063684086 | 1.0637980753–1.2061756661 | 1.0641381119–1.2065612127 |
| 4 | 30.424876125860 | 7 | 1.0524161180–1.1668945091 | 1.0523024694–1.1667684982 | 1.0525297911–1.1670205472 |
| 5 | 32.935061587739 | 11 | 1.0483660698–1.1532918274 | 1.0482694526–1.1531855402 | 1.0484627048–1.1533981341 |
| 6 | 37.586178158826 | 13 | 1.0423084895–1.1331730159 | 1.0422347278–1.1330928239 | 1.0423822617–1.1332532193 |
| 7 | 40.918719012147 | 17 | 1.0388243061–1.1217231348 | 1.0387622754–1.1216561541 | 1.0388863441–1.1217901236 |
| 8 | 43.327073280915 | 19 | 1.0366434545–1.1146013562 | 1.0365882431–1.1145419928 | 1.0366986718–1.1146607260 |
| 9 | 48.005150881167 | 23 | 1.0330384929–1.1029046351 | 1.0329936727–1.1028567836 | 1.0330833170–1.1029524907 |
| 10 | 49.773832477672 | 29 | 1.0318536682–1.0990808258 | 1.0318120240–1.0990364685 | 1.0318953157–1.0991251867 |
| 11 | 52.970321477714 | 31 | 1.0299147982–1.0928452570 | 1.0298780969–1.0928063132 | 1.0299515021–1.0928842037 |
| 12 | 56.446247697063 | 37 | 1.0280576611–1.0868978349 | 1.0280253986–1.0868637257 | 1.0280899257–1.0869319461 |
| 13 | 59.347044002602 | 41 | 1.0266756114–1.0824878741 | 1.0266464645–1.0824571428 | 1.0267047599–1.0825186072 |
| 14 | 60.831778524610 | 43 | 1.0260196061–1.0803994077 | 1.0259918823–1.0803702145 | 1.0260473314–1.0804286025 |
| 15 | 65.112544048082 | 47 | 1.0242968685–1.0749294698 | 1.0242727105–1.0749041176 | 1.0243210276–1.0749548231 |

Pour chaque ligne du tableau, le demi-quartet inférieur est conservé explicitement dans `RESULTS.json` et satisfait exactement :

```text
conj(rho) cell = reverse-oriented rho cell
(1-rho) cell   = reverse-oriented (1-conj(rho)) cell
```

## Comparaison structurelle ON / OFF

ON : à chaque hauteur signée, les deux membres réfléchis ont la même position radiale et la même cellule E44. Le quartet structurel se réduit donc à deux supports conjugués, chacun portant le collapse de la paire réfléchie.

OFF : à chaque hauteur signée, deux supports radialement distincts restent présents. Les deux hauteurs sont liées par conjugaison, pas supprimées. Le quartet contient donc quatre membres distincts et deux cellules géométriques distinctes par valeur absolue de la hauteur.

Le rapport multiplicatif `B/A` est identique pour `beta=2/5`, `1/2` et `3/5` à hauteur fixée. La séparation radiale se manifeste par la translation multiplicative de toute la cellule, pas par sa largeur logarithmique.

## Verdict

```text
E44_FULL_OFF_QUARTET_15_HEIGHTS = EXECUTED
NUMERICAL_QUARTETS = 15
OFF_MEMBER_ROUNDTRIPS = 60_OF_60
FULL_QUARTET_IDENTITY_RETAINED = true
TWO_HEIGHTS_RETAINED = true
CONJUGATION_CONTACT_REVERSAL = EXACT_NUMERICALLY
ON_CELL_BETWEEN_OFF_MIRROR_CELLS = 15_OF_15
OFF_DIRECT_D = -pi/3
OFF_REFLECTED_D = pi/2
OFF_FULL_QUARTET_DIAGNOSTIC_D_SUM = pi/3
CONTRADICTION_FOUND = false
RH_PROVED = false
```
