# Rapport — route unique par monotonie radiale de |xi|^2

Date : 2026-08-27

## 1. Audit du retour Codex `a4fb81b...`

Le module `XiAGTerminalClosureEquivalences.lean` est accepté comme **classification formelle** :

- `AllConcreteRightHalfCountsZero <-> RH` ;
- `EventuallyConcreteRightHalfCountSubunit <-> RH` ;
- `StrictRightDecayCertificate <-> RH` ;
- `RawRightHalfContourDecayCertificate <-> StrictRightDecayCertificate` ;
- `RawRightHalfContourDecayCertificate <-> RH`.

La direction RH -> certificat décroissant utilise le reste identiquement nul. Ainsi, l'existence abstraite d'un reste décroissant n'est pas un mécanisme plus faible : elle est une reformulation terminale.

Le commit de réparation ne modifie qu'un `exact` en `simpa` et ajoute l'import racine. Aucun statement ni aucune définition n'est modifié.

## 2. Abandon de la recherche dispersée

Ce round ne crée pas une nouvelle matrice de dizaines d'hypothèses.

Les routes interlacement, phase-speed et pente radiale sont fusionnées dans un seul objet :

```text
M(y,t)=|xi(1/2+sqrt(y)+it)|^2.
```

Les PDE A/G donnent exactement

```text
M_y = A*G_t - G*A_t.
```

Donc la quantité de phase testée dans la campagne unifiée est la dérivée radiale de `M`.

## 3. Pourquoi cette cible est directement liée à un OFF

Un zéro OFF droit `1/2+a+i*gamma`, de multiplicité arbitraire `m>=1`, donne localement

```text
xi(1/2+x+i*gamma)=(x-a)^m g(x),  g(a)!=0.
```

Par dérivation de son module carré, pour `x<a` suffisamment proche de `a` :

```text
M_x<0
M_y<0.
```

Donc un OFF ne fait pas seulement « peut-être casser l'interlacement » : il impose obligatoirement une zone de décroissance radiale juste avant le zéro.

Ceci traite les multiplicités sans hypothèse de simplicité.

## 4. Expérience indépendante exécutée

Deux grilles ont été évaluées avec `mpmath`, puis six points ont été recalculés via la formule utilisant les dérivées complexes de xi.

### Grille A

```text
x = 0,.001,.005,.01,.025,.05,.1,.2,.3,.4,.475,.49,.499
t = 10..250, pas 2
points = 1573
M_y < 0 observé = 0
```

### Grille B

```text
même grille x
t = 10..1000, pas 5
points = 2587
M_y < 0 observé = 0
```

### Cross-check analytique

Six points, jusqu'à `t=1000`, ont été recalculés avec

```text
M_y = Re(conj(xi(s))*xi'(s))/x
```

pour `x>0`, et avec la limite centrale utilisant `xi'` et `xi''` à `x=0`.

La différence relative avec la différence finie est comprise entre environ `3.6e-12` et `4.2e-10` sur ces contrôles.

## 5. Statut scientifique

```text
OFF -> local M_y<0                 = PAPER_PROVED
M_y = A*G_t-G*A_t                 = PAPER_PROVED_ALGEBRA
NUMERIC M_y>=0 jusqu'à t=1000     = INDEPENDENT_EXPERIMENT
INTERVAL_CERTIFICATION            = false
GLOBAL M_y>=0                     = OPEN / TARGET
RIEMANN_HYPOTHESIS_PROVED         = false
```

L'expérience n'est pas une preuve de positivité universelle.

## 6. Pourquoi cette route est préférable aux précédentes

Elle ne demande plus séparément :

- suivre toutes les branches A/G ;
- prouver une foliation globale ;
- contrôler chaque tangence ;
- supposer les zéros simples ;
- construire un reste de contour arbitraire ;
- trouver une nouvelle grammaire.

Un seul énoncé analytique doit être attaqué :

```text
M_y(y,t) >= 0 pour tout 0<=y<1/4 et t>0.
```

S'il est prouvé indépendamment depuis une représentation spécifique de xi, la fermeture est immédiate par la signature locale obligatoire d'un OFF.

## 7. Audit des refutations de la campagne unifiée

Voir `REFUTATION_AUDIT.md`.

Les fermetures H27 et les versions larges H31/H32/H34 ne doivent pas être considérées comme universellement réfutées. Plusieurs verdicts du round unifié n'étaient que des échecs de candidats particuliers ou des contre-évidences numériques.

## 8. Prochaine action unique

Ne pas lancer une nouvelle campagne de 30 hypothèses.

La seule action mathématique suivante est :

> dériver `M_y` depuis une représentation indépendante de xi (Hadamard sans supposer la position des zéros, ou noyau intégral) et chercher une preuve de son signe.

Si cette dérivation ne donne pas de signe, la route est classée explicitement comme équivalente/target-strength et on ne multiplie pas les variantes syntaxiques.
