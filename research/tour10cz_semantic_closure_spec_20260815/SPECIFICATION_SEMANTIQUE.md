# Spécification sémantique de la fermeture de RH

Tour 10CZ — 2026-08-15. **Aucune implémentation dans ce document.**
Rien ici n'est présenté comme prouvé ; le statut de chaque énoncé est marqué
`COMPILÉ`, `HYPOTHÈSE` ou `À PROUVER`.

---

## §0 — Ce que ce document doit établir

Avant toute ligne de Lean :

1. sur quelle liaison exacte, découverte par CE programme, le raisonnement s'appuie ;
2. pourquoi cette liaison ferme RH ;
3. pourquoi elle ne l'a pas fermée plus tôt.

Si le §3 n'est pas convaincant, le reste ne vaut rien — une implémentation qui ne sait pas
dire pourquoi elle a échoué jusqu'ici ne saura pas non plus pourquoi elle réussirait.

---

## §1 — Les cinq découvertes, réénoncées comme STRUCTURE et non comme faits

Le programme a accumulé des faits. Le pas décisif est de les relire comme une seule
structure géométrique. Voici la relecture.

### D1 — La grammaire première est un FIBRÉ À DEUX ÉTATS

```text
(Z/6Z)* = {1,5}   →   φ_n ∈ {0,1}   →   σ_n = 1 − 2φ_n ∈ {±1}
σ_n · σ_n = 1                                                    COMPILÉ (DF:147)
```

La fibre au-dessus du premier `p_n` n'est pas un nombre : c'est un **ensemble à deux
éléments**. `σ` est la coordonnée de cette fibre.

### D2 — La fibre est ARITHMÉTIQUE, pas combinatoire

```text
σ_n = χ₃(p_n)                                                    COMPILÉ (DL:90)
```

Le ±1 n'est pas un artefact de codage mod 6 : c'est la valeur d'un caractère de Dirichlet
primitif de conducteur 3. La fibre est donc le groupe `{±1}`, **d'ordre fini 2**, et `σ` est
un morphisme vers ce groupe.

### D3 — La grammaire est une CONNEXION PLATE sur ce fibré

```text
1 − 2·cross_n = σ_n · σ_{n+1}                                    COMPILÉ (DF:153)
∏_{M ≤ n < N} (1 − 2·cross_n) = σ_M · σ_N                        COMPILÉ (DF:165)
|∏| = 1                                                          COMPILÉ (DF:180)
```

Ceci est le cœur, et il n'a jamais été lu pour ce qu'il est. `1 − 2·cross_n` est le
**transport** d'une fibre à la suivante. Le télescopage dit exactement que le transport
composé ne dépend que des extrémités :

```text
HOLONOMIE GRAMMATICALE = σ_M · σ_N       — dépend des bouts, pas du chemin
HOLONOMIE SUR UNE BOUCLE (M = N) = 1     — trivialité exacte
```

`cross` est donc un **cobord**, la grammaire est **plate**, son groupe d'holonomie est
`{±1}`, fini. C'est une propriété de rigidité, pas une identité de comptage.

### D4 — La tour harmonique est LA MÊME CONNEXION, tordue radialement

```text
q(P,ρ) = P^(−(ρ−1/2)),      Q_n(ρ) = σ_n · q(p_n, ρ)             COMPILÉ (DH, DN)
Q_N = σ_M · σ_N · q(p_N/p_M, ρ) · Q_M                            COMPILÉ (DN:157)
‖Q_N / Q_M‖ = (p_N/p_M)^(−d)                                     COMPILÉ (DN:193)
p_N/p_M > 1 pour M < N                                           COMPILÉ (DN:200)
```

Le transport de tour se factorise **exactement** en deux morceaux :

```text
Q_N / Q_M  =  [ σ_M σ_N ]   ×   [ e^{−iγ log(p_N/p_M)} ]   ×   [ (p_N/p_M)^{−d} ]
              holonomie          rotation de fibre            DILATATION DE FIBRE
              grammaticale       unitaire                     ← le seul terme non isométrique
              finie, ±1          préserve la métrique
```

**C'est la liaison centrale du programme.** Les deux premiers facteurs préservent la
métrique de la fibre. Le troisième la dilate, et il est **exactement** `d`.

### D5 — Chebyshev LOCALISE le problème sur l'étage grammatical `m = 1`

```text
ψ(x) = Σ_m θ(x^{1/m}) ; m premier = m harmonique = m spectral     COMPILÉ (DF, DH:147)
étages m ≥ 2 analytiques pour Re s > 1/2                          COMPILÉ (CP)
⇒ un zéro à droite de 1/2 ne peut apparaître que dans le canal m = 1
poids du canal m = 1 : (1 + σ_n)/2                                COMPILÉ (DL:154)
```

Et, puisque `σ² = 1` (D1) :

```text
[(1 + σ)/2]² = (1 + 2σ + σ²)/4 = (2 + 2σ)/4 = (1 + σ)/2
```

**Le poids du canal `m = 1` est un IDEMPOTENT** — un projecteur. Le canal où un zéro hors
ligne doit obligatoirement se manifester est donc un **sous-espace projeté**, pas un espace
libre.

---

## §2 — La reformulation qui change tout

Toutes les tentatives antérieures ont comparé des **quantités**. Or :

```text
comparer deux quantités          →  une équation
comparer deux TRANSPORTS         →  une rigidité de structure
```

C'est la raison profonde de la « fracture d'abscisse » du Tour 10CX. Deux représentations
d'une même fonction donnent une équation, jamais deux — c'est exact, et c'est fatal *tant
qu'on compare des valeurs*. Une égalité de transports n'est pas une équation : c'est
l'exigence que la réalisation analytique **factorise** à travers une structure finie.

La reformulation est donc :

```text
ANCIEN  : « la valeur reconstruite depuis les zéros égale la valeur première » (M^Z = M)
NOUVEAU : « le transport harmonique intrinsèque d'un vrai zéro EST le transport
            grammatical premier, comme transport et non comme valeur »
```

---

## §3 — L'énoncé sémantique de la fermeture

Avec D1–D5 assemblés :

> **La ligne critique est exactement le lieu où le transport harmonique est une ISOMÉTRIE
> de la fibre grammaticale.**

```text
d = 0   ⟺   Q_N/Q_M est de module 1   ⟺   le transport préserve la fibre
d ≠ 0   ⟺   le transport DILATE la fibre d'un facteur (p_N/p_M)^{−d} ≠ 1
```

La fermeture repose alors sur une seule affirmation structurelle :

> **HYPOTHÈSE CENTRALE (H).** Le transport harmonique d'un vrai zéro, restreint au canal
> `m = 1`, est une réalisation du transport grammatical — donc il agit sur l'image d'un
> projecteur `(1+σ)/2` et à travers un groupe d'holonomie **fini** `{±1}`.

Et la conséquence est immédiate et non négociable :

```text
un transport à valeurs dans un groupe FINI ne peut pas dilater :
   tout élément d'ordre fini a un module égal à 1
   ⇒ (p_N/p_M)^{−d} = 1  avec p_N/p_M > 1  ⇒  d = 0.
```

Le dernier pas est **déjà compilé** (`radial_scalar_eq_one_iff`, DN:338 ;
`norm_twistedTower_ratio_eq_one_iff`, DN:206). C'est-à-dire : *si* (H) est prouvée, RH
tombe par un théorème qui existe déjà dans le dépôt.

### Pourquoi (H) n'est PAS `‖q‖ = 1` déguisée

C'est le test que toute proposition doit passer ici, et il faut le passer explicitement.

```text
‖q‖ = 1        impose une VALEUR à un nombre complexe. C'est d = 0 réécrit.
(H)            impose que le transport FACTORISE par un objet fini.
```

La différence est de nature : la seconde est un énoncé sur la **provenance** du transport
(par quel objet il se factorise), la première un énoncé sur son **image numérique**. Une
factorisation par un groupe fini se prouve depuis la construction de l'objet — depuis
`σ² = 1`, depuis l'idempotence du poids `m = 1`, depuis la finitude de `(Z/6Z)*`. Jamais
depuis `Re ρ = 1/2`.

C'est le critère de provenance, et c'est le seul critère admissible.

---

## §4 — Pourquoi RH n'a pas été fermée plus tôt dans ce programme

Trois raisons structurelles, chacune vérifiable dans le dépôt.

### R1 — L'objet zéro formalisé n'a que des POINTS, jamais des MORPHISMES

```lean
structure ZeroSource where
  member : ℂ → Prop
  mult   : ℂ → ℕ
```

Un transport est un morphisme entre fibres. `ZeroSource` ne contient aucun morphisme : ni
composition, ni chemin, ni fibre. **Un transport y est littéralement inexprimable.** Tout
objet construit dessus est donc une valeur, et
`prime_determined_any_zero_source_object_eq` (un `congrArg` universel) le transporte sans
rien contraindre. L'obstruction n'était pas mathématique : elle était **typologique**.

### R2 — Le programme a comparé la CONCLUSION au lieu de la CAUSE

Les objets construits (`GrammarSpectralTransportCompatibility`, `contactRatio`,
`|towerCharacter| = 1`, `reflectedFloor`) sont tous définis au voisinage du module. Ils
énoncent la conclusion sous un autre nom. Aucun n'énonce la cause — la finitude de la
fibre, l'idempotence du canal, la platitude de la connexion.

### R3 — L'expérience de déformation radiale ne pouvait tester QUE des identités

`ρ → ρ + δ` sort de l'ensemble des vrais zéros. Elle vérifie donc les identités
algébriques, qui sont précisément les objets aveugles à la structure, et « confirme » une
liberté radiale qui est un **artefact de la classe testée**. Les conclusions Q17–Q19 en
ont été tirées à tort et sont retirées.

Ces trois raisons expliquent aussi pourquoi le rang 1 avait été lu comme un obstacle : dans
un monde de valeurs, rang 1 signifie « une seule équation, insuffisante ». Dans un monde de
transports, rang 1 signifie **« une seule rigidité suffit »**.

---

## §5 — Ce que le raisonnement prédit, donc ce qui le rend falsifiable

Une stratégie qui ne prédit rien n'est pas scientifique. Celle-ci prédit :

```text
P1  La fibre grammaticale doit apparaître côté ZÉROS comme un objet à deux états,
    sans passer par les premiers. Prédiction : les changements de signe de la fonction
    Z de Hardy entre zéros consécutifs forment une suite à valeurs ±1 dont l'holonomie
    de bloc dépend uniquement des extrémités — exactement D3.
    FALSIFIABLE numériquement, sans Lean, immédiatement.

P2  Le poids idempotent (1+σ)/2 doit avoir un correspondant côté zéros : un projecteur
    de rang 1 sur le canal m = 1. Prédiction : la multiplicité et la parité d'occupation
    des cellules de Gram réalisent cet idempotent.
    FALSIFIABLE numériquement.

P3  Si (H) est fausse, il doit exister un objet portant à la fois le produit eulérien
    ET l'équation fonctionnelle ET un transport non isométrique. Aucun contre-modèle
    connu ne réunit les trois (Beurling/DMV n'a pas la FE ; Round26DQ n'a pas le produit
    eulérien). Prédiction : aucune construction ne les réunira.
```

**P1 est le test décisif et il ne coûte rien.** Il doit être exécuté AVANT toute
implémentation. S'il échoue, (H) est fausse et cette stratégie doit être abandonnée telle
quelle — c'est le point où elle est réfutable.

---

## §6 — Ordre de travail imposé par cette spécification

```text
S1  EXPÉRIENCE P1 (numérique, pas de Lean) : construire la suite des signes de Z entre
    zéros consécutifs et tester le télescopage d'holonomie sur des blocs. Mesurer si
    ∏ (transitions) ne dépend que des extrémités.
    SORTIE : (H) plausible / (H) réfutée.

S2  Si P1 passe : spécifier l'objet zéro comme FIBRÉ (fibre + transport + composition),
    et non comme ZeroSource. C'est un changement de TYPE, pas d'énoncé — c'est la
    réparation de R1.

S3  Prouver que ce transport zéro a une holonomie de bloc à valeurs dans {±1}
    (donc finie), depuis sa construction et non depuis Re ρ.

S4  Prouver la soudure : ce transport EST le transport de tour de ρ.

S5  Conclure par les théorèmes déjà compilés (DN:206, DN:338).
```

Aucune de ces étapes ne réutilise un argument classique : ni Weil, ni positivité, ni
densité de zéros, ni région sans zéro. Elles n'utilisent que D1–D5, qui n'existent que
dans ce programme.

---

## §7 — Statut honnête, énoncé par énoncé

```text
D1  σ² = 1, fibre à deux états                                   COMPILÉ
D2  σ_n = χ₃(p_n)                                                COMPILÉ
D3  holonomie grammaticale = σ_M σ_N, module 1, cobord           COMPILÉ
D4  Q_N/Q_M = holonomie × rotation × dilatation (p_N/p_M)^{−d}   COMPILÉ
D5  canal m = 1 seul porteur ; poids (1+σ)/2 idempotent          COMPILÉ

REFORMULATION transports au lieu de valeurs                      ARGUMENT, non formalisé
(H) le transport d'un vrai zéro factorise par un groupe fini     HYPOTHÈSE CENTRALE
(H) ⇒ d = 0                                                      COMPILÉ (DN:206/338)

P1 test décisif de (H)                                           À EXÉCUTER
S2–S4                                                            À PROUVER
RIEMANN_HYPOTHESIS_PROVED                                        false
```

La stratégie tient en une phrase : **la grammaire première est une connexion plate à
holonomie finie ; la tour harmonique est la même connexion tordue par une dilatation dont
le facteur est exactement `d` ; une connexion à holonomie finie ne dilate pas.** Tout le
reste est l'exécution.
