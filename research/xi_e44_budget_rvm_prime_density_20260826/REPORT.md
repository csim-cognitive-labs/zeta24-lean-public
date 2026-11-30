# Xi × E44 — budget Anthropic, Riemann–von Mangoldt et densité première

Date : 2026-08-26

## Verdict court

Les trois apports sont compatibles avec le verrou actuel `A=G=0`, mais ils n'ont pas la même force.

1. **Budget Anthropic : utile quantitativement, insuffisant terminalement.**
   Les théorèmes A/D de `anthropics/zeta-23-lean` donnent une proportion asymptotiquement majoritaire de zéros déjà sur la ligne critique. Un point commun OFF de notre système `(A,G)` à hauteur positive représente une paire réfléchie de zéros et consomme donc deux unités du comptage multiplicité-compatible. Le budget OFF est donc au plus environ `N/6` sous le seul `2/3`, ou `0.16375 N` avec la constante Montgomery–Taylor affichée `0.67250`.

2. **Tightness Anthropic : no-go important.**
   Leur `lemmaR_tight` montre que les agrégats trace / norme de Frobenius / multiplicité / indice positif ne peuvent pas distinguer un zéro double sur la ligne d'une paire OFF serrée. Nous ne devons donc pas espérer transformer ce budget agrégé en `OFF=0` sans ajouter une information de type topologique, interlacement ou contact E44.

3. **Riemann–von Mangoldt : transforme la fraction en budget absolu, mais le budget croît.**
   `N(T,2T)` est de taille `T log T`. Une fraction OFF positive, même petite, donne donc encore un nombre potentiel de points OFF de taille `T log T`. RvM ne fait pas tendre ce budget vers zéro.

4. **Densité des premiers : utile seulement si elle contrôle un reste normalisé.**
   La densité asymptotique moyenne des premiers est d'échelle `1/log x`, qui décroît. Mais multiplier naïvement cette décroissance par le budget RvM ne ferme rien : le produit de notre modèle de budget Montgomery–Taylor par `1/log T` croît sur toute la table testée. Il manque un vrai theorem qui borne un **degré entier de bord** par un reste prime-side qui tend lui-même vers zéro.

## Pont exact vers notre degré A/G

Dans le demi-domaine `x>0,t>0`, un zéro OFF de zêta possède son réfléchi à `-x` et correspond à un seul point `(y=x^2,t)` du système

```text
A(y,t)=0
G(y,t)=0.
```

Ainsi, dans un comptage multiplicité-compatible :

```text
2 * AG_common_zero_pair_mass <= off_line_zeta_mass.
```

Si une proportion `c` des zéros est déjà sur la ligne :

```text
off_line_mass <= (1-c) * total_mass
```

et donc :

```text
2 * AG_degree_mass <= (1-c) * total_mass.
```

Pour `c = 2/3 - epsilon` :

```text
6 * AG_degree_mass <= (1 + 3 epsilon) * total_mass.
```

Cette conséquence est maintenant formalisée dans

```text
RhGapCriterion/XiAGBudgetAndDensityBridge.lean
```

sans importer le dépôt Anthropic ni son toolchain.

## Riemann–von Mangoldt déjà présent dans notre dépôt

Le projet contient déjà la couche de comptage `KadiriZeroCounting.lean`. Elle utilise une borne Riemann–von Mangoldt explicite dans sa route quantitative et possède aussi une majoration grossière inconditionnelle utilisée pour les sommabilités. Cette couche suffit pour fournir une majoration du nombre total de zéros ; elle ne contient pas une information de position radiale supplémentaire.

Le bon usage est donc :

```text
Anthropic on-line proportion
+ RvM total count
-> absolute OFF-degree budget.
```

Pas :

```text
RvM -> OFF impossible.
```

## Test d'échelle : le budget ne décroît pas

Le tableau numérique utilise uniquement le terme principal RvM pour visualiser les échelles. Il ne constitue pas une application certifiée des théorèmes Anthropic aux petites hauteurs, leurs énoncés étant asymptotiques avec un seuil `T0`.

| T | RvM main dyadique | budget paire 2/3 | budget paire MT | 1/log T | budget MT × 1/log T |
|---:|---:|---:|---:|---:|---:|
|20|4.915|0.819|0.805|0.3338|0.269|
|40|14.243|2.374|2.332|0.2711|0.632|
|80|37.312|6.219|6.110|0.2282|1.394|
|160|92.274|15.379|15.110|0.1970|2.977|
|320|219.850|36.642|36.000|0.1734|6.241|
|640|510.303|85.050|83.562|0.1548|12.932|
|1280|1161.812|193.635|190.247|0.1398|26.591|
|2560|2606.038|434.340|426.739|0.1274|54.377|

Donc :

```text
PRIME_DENSITY_PROXY_DECREASES = true
OFF_ABSOLUTE_BUDGET_DECREASES = false
NAIVE_PRODUCT_DECREASES = false
```

La simple raréfaction moyenne des premiers ne transforme pas le budget OFF en zéro.

## Expérience RvM × interlacement

Pour trois sections radiales indépendantes `x=.05,.25,.45`, on a recomputé les zéros de `A` et `G` entre `t=10` et `120`, puis normalisé leur séparation verticale par l'espacement moyen local suggéré par Riemann–von Mangoldt

```text
2*pi / log(t/(2*pi)).
```

Résultats :

| x | zéros A | zéros G | interlacement | gap min | min gap / spacing RvM | max ratio |
|---:|---:|---:|---|---:|---:|---:|
|.05|38|38|strict|0.3470|0.1587|0.5006|
|.25|38|38|strict|0.4342|0.1985|0.5026|
|.45|38|38|strict|0.6061|0.2084|0.5062|

Le gap ne s'effondre donc pas par rapport à l'échelle moyenne des zéros sur ce domaine testé. Ceci renforce H2/H6 (interlacement) mais reste numérique.

## Le nouveau rôle du prime-side

Le dépôt possède déjà un résultat horizontal sur `logDeriv xi` : pour chaque grande hauteur `H`, il existe un niveau `T` dans `(H,H+1)` évitant les zéros et contrôlant uniformément le logarithmic derivative sur un segment horizontal. Cette infrastructure provient du Hadamard / comptage de zéros et de la formule explicite. Elle donne des **hauteurs de bord admissibles** pour une future preuve par degré.

Mais la borne actuelle croît comme une puissance positive de `H`; elle ne donne pas un reste `o(1)`. Elle ne permet donc pas encore l'argument entier :

```text
|degree| < 1 -> degree = 0.
```

## Nouvelle hypothèse TDD ciblée

### H10 — Quantized boundary decay

Chercher dans la formule de bord E44/xi une normalisation `R(T)` telle que :

```text
boundaryDegree(T) : Nat
(boundaryDegree(T) : Real) <= C * R(T)
R(T) -> 0.
```

Alors le theorem Lean maintenant écrit donne automatiquement :

```text
boundaryDegree(T)=0
```

pour toute hauteur assez grande.

Il resterait seulement une région finie basse, certifiable par calcul/Lean.

Cette hypothèse est volontairement laissée comme **dernière flèche** à reverse-engineerer par TDD. La décroissance `1/log x` des premiers est un candidat de composante de `R(T)`, mais aucun lien suffisant n'est actuellement démontré.

## Conclusion scientifique

```text
ANTHROPIC_BUDGET = USEFUL_UPPER_BOUND
ANTHROPIC_TIGHTNESS = STRONG_NO_GO_FOR_AGGREGATE_ONLY_CLOSURE
RVM = USEFUL_TOTAL_SCALE
PRIME_DENSITY_DECAY = POSSIBLE_INPUT_TO_A_NORMALIZED_BOUNDARY_REMAINDER
NAIVE_COMBINATION = REFUTED
A_G_INTERLACING_ROUTE = STRENGTHENED
QUANTIZED_BOUNDARY_TDD_ROUTE = NEW_AND_PRECISE
RIEMANN_HYPOTHESIS_PROVED = false
```

---

## Exécution Codex du prompt versionné

### Audit externe exact

Le dépôt nommé a été audité au commit
`cec57f919ccf34e5fa5372b4ba332f7c848bbb6e`, avec le toolchain publié
`leanprover/lean4:v4.33.0-rc2`.

- `Zeta23.two_thirds_on_critical_line` porte exactement sur les fenêtres `(T,2T]` et conclut
  `(2/3-epsilon) * Ncount <= N0star` pour tout grand `T`.
- `Zeta23.ThmD.thmD₀` conclut `(HD 1-epsilon) * Ncount <= N0star`, avec la constante
  Montgomery–Taylor écrite `3/2-cot(1/sqrt(2))/sqrt(2)` et affichée environ `0.67250`.
- `Zeta23.ZeroSide.TightMult.lemmaR_tight` est une égalité exacte de saturation du certificat
  rang/trace/Frobenius pour les blocs qu'il définit ; aucun pont définitionnel vers nos points
  communs A/G n'est affirmé.

Aucun port minimal n'a été effectué : la différence de toolchain et le graphe de dépendances du
théorème externe dépassent une adaptation locale étroite. Les énoncés restent
`EXTERNAL_LEAN_CERTIFIED_INPUT`; seules leurs conséquences algébriques abstraites compilent ici.

### Résultats Lean locaux

```text
XiAGBudgetAndDensityBridge.lean       = NARROW PASS
XiAGAggregateBudgetNoGo.lean         = NARROW PASS
XiAGRiemannVonMangoldtBudget.lean     = NARROW PASS
XiAGPrimeDensityDecay.lean            = NARROW PASS
lake build RhGapCriterion             = PASS (9008 jobs)
ANTHROPIC_MINIMAL_PORT                = no
RVM_ADAPTER                           = compiled
PRIME_DENSITY_DECAY                   = compiled
SORRY_COUNT                           = 0
ADMIT_COUNT                           = 0
NEW_AXIOMS                            = 0
ALLOWED_AXIOMS                        = propext, Classical.choice, Quot.sound
```

La densité concrète compilée est

```text
primeDensity(x) = Nat.primeCounting(floor(x)) / x.
```

Sa décroissance utilise `Chebyshev.eventually_primeCounting_le`. Elle n'instancie pas le pont vers
le degré de bord.

### TDD A–F

Le replay numérique original est PASS. Les ablations complètes sont persistées dans
`TDD_ABLATIONS.json`. Les termes A et E croissent ; B et D décroissent ; C n'est pas stable sur les
trois splits ; les termes F décroissent après annulation du terme principal RvM. Le candidat F
n'est pas retenu, faute de ratio degré/reste indépendamment testable et de théorème reliant ce reste
au bord XI/E44.

### Socket final exact

```text
TDD_LAST_SOCKET =
  hbound : forall T : Real,
    (boundaryDegree T : Real) <= C * remainder T
```

avec `boundaryDegree : Real -> Nat`, `0<C` et `DecaysToZeroAtInfinity remainder`. La quantification
entière et l'assemblage préfixe+queue compilent ; `hbound` n'est ni supposé globalement ni prouvé.

```text
HEAD_INITIAL = 4c74b0725aa4fe70b344f0b022239e7f39f7def7
HEAD_FINAL = recorded after direct push in the mission handoff
RIEMANN_HYPOTHESIS_PROVED = false
```
