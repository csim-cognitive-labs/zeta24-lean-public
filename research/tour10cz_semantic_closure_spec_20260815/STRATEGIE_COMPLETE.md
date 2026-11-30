# STRATÉGIE COMPLÈTE DE FERMETURE DE RH

Tour 10CZ — 2026-08-15. **Aucune implémentation.**
Vocabulaire : exclusivement celui de `docs/RH_STRATEGIE_SEMANTIQUE.md`.
Contenu : exclusivement les découvertes de ce programme. Aucun argument classique.

---

## §0 — Forme de la démarche

La démarche est une seule chaîne, de la source arithmétique jusqu'à `d = 0`. Elle a deux
branches qui partent de la même source et se rejoignent sur un seul objet.

```text
                       SOURCE ARITHMÉTIQUE
                        2 états 1/5 mod 6
                               |
                    §4  GRAMMAIRE PREMIÈRE FORTE
                    4 transitions · 3 familles 0/2/4
                    projection famille↔transition
                    alternance 2/4 · loi de bord
                               |
                §5  CHANGEMENT DE BASE SPECTRAL EXACT
                               |
            ┌──────────────────┴──────────────────┐
            |                                     |
     CANAL COMMUN                          CANAL DIFFÉRENTIEL
     densité totale = ζ                    état χ₃ = L(s,χ₃)
     ✗ AVEUGLE aux 4 labels                ✓ porte les 4 labels
       (no-go §5 : composante                 et leur loi de composition
        commun→commun = 1/2 pour
        les quatre matrices)
                                                 |
                                    §5  Möbius `m s` : γ → γ/m
                                                 |
                                        TOUR HARMONIQUE
                                                 |
                                    HOLONOMIE DE BLOC, MODULE EXACTEMENT 1


                          ZÉROS (vrais passages, axe vertical γ)
                                                 |
                       §6  CELLULES DE GRAM : c_n zéros par cellule
                                                 |
                §6/§8  GRAMMAIRE VERTICALE = RELÈVEMENT ENTIER
                       S_n = N(g_n) − n − 1 ,  S_{n+1} − S_n = c_n − 1
                                                 |
                       §8 E067 : S EST le lift d'argument (résidu 0 / 2000 cellules)
                                                 |
                       §7  paire réfléchie hors ligne : c → c + 2
                           parité INCHANGÉE, lift entier DÉCALÉ de +2, définitivement
                                                 |
                       §9 E068 : A_m = 2 Σ_{n≤m} W_n , AUCUNE cancellation,
                           croissance au moins linéaire dès le premier W ≥ 1
```

**La fermeture est la jonction des deux flèches finales, sur le même intervalle, dans le
canal différentiel.** Tout le reste de ce document explique pourquoi cette jonction ferme,
et pourquoi elle n'a pas été faite plus tôt.

---

## §1 — Branche première : de la source à une holonomie de module exactement 1

### 1.1 La source et la grammaire forte (§4)

L'état `1/5 mod 6` donne deux états, quatre transitions, trois familles `0/2/4`, la
projection famille ↔ transition, l'alternance `2/4` et la loi de bord. C'est la grammaire
première forte du document maître. Elle n'est pas une description : elle est **close pour
la composition**, ce qui est la propriété dont tout dépend ensuite.

### 1.2 Le changement de base spectral exact et son no-go (§5)

Pour `p > 3`, l'état est exactement `χ₃(p)`. Le changement de base sépare exactement :

```text
COMMUN       = densité totale      = ζ
DIFFÉRENTIEL = état χ₃             = L(s, χ₃)
```

Et le document maître énonce, comme découverte, le no-go qui gouverne toute la suite :

> **Les quatre matrices ont toutes la même composante `commun→commun = 1/2`. Le canal ζ
> seul est donc aveugle aux quatre labels.**

C'est la première raison, et la plus profonde, de tous les échecs antérieurs : **toute
stratégie qui vit dans le canal commun est structurellement incapable de distinguer les
transitions.** Elle ne peut donc pas contraindre quoi que ce soit de grammatical.

Conséquence directive : **la comparaison finale doit se faire dans le canal différentiel
`χ₃`, jamais dans le canal commun.**

### 1.3 La tour harmonique (§5)

L'inversion de Möbius vers les seuls premiers utilise `m s`, donc verticalement
`γ → γ/m`. La grammaire n'est pas copiée sur les hauteurs : elle est **transformée** en
système à deux canaux plus tour harmonique. Le même entier `m` est l'étage premier,
harmonique et spectral.

### 1.4 L'holonomie de bloc — l'aboutissement de la branche première

Sur un intervalle `[M, N)` de la grammaire :

```text
1 − 2·cross_n = σ_n σ_{n+1}                                   σ_n = χ₃(p_n)
∏_{M ≤ n < N} (1 − 2·cross_n) = σ_M σ_N
| ∏ | = 1                                                     exactement, pas une majoration
```

Traduction dans le vocabulaire du maître : `cross` est le **cobord** de la loi de bord ; le
produit des transitions sur un bloc ne dépend que des extrémités ; sur une boucle il vaut
`1`.

**Résultat de la branche première :** le canal différentiel fournit, sur tout intervalle
`[M, N)`, une quantité de **module exactement 1, sans croissance, close pour la
composition**.

---

## §2 — Branche zéro : de la hauteur au lift entier non local

### 2.1 L'axe correct (§2)

L'axe vertical est `γ = Im ρ`. `β` n'est pas l'axe à grammaticaliser : il intervient
**seulement comme défaut secondaire hors ligne**. C'est exactement pourquoi `d` ne doit
jamais être attaqué frontalement : il n'est pas une coordonnée grammaticale, il est une
**conséquence** de la structure verticale.

### 2.2 La grammaire verticale est un relèvement ENTIER (§6)

Dans une cellule de Gram : `c_n` zéros, `d_n = c_n − 1`, `D_{n+1} = D_n + d_n`.

Et la découverte capitale du maître :

> **Le petit automate binaire est seulement le quotient modulo 2 de `D`. L'ancien alphabet
> `{0,1,2}` n'est pas universel ; le mot entier `c − 1` reste le bon porteur.**

### 2.3 Pourquoi le lift entier est le SEUL porteur sensible au défaut (§6, §7)

Une paire réfléchie hors ligne, **à même hauteur** :

```text
c_n → c_n + 2
```

```text
parité      : INCHANGÉE   → l'automate binaire ne la voit pas
lift entier : DÉCALÉ de +2 → le mot entier la voit
```

C'est la deuxième raison des échecs antérieurs : **tout objet à valeurs dans un alphabet
fini modulo 2 est aveugle à la paire réfléchie.** Les tours qui ont construit des tables de
signes, des motifs, des fenêtres ou des familles vivaient tous dans ce quotient.

Localement `c_total = c_line + 2·o`, et globalement `W = (N − N0)/2` avec `W ∈ ℕ`,
`W ≥ 0`, **monotone**, **sans cancellation**.

### 2.4 E067 — le lift entier est analytique, pas combinatoire (§8)

Au point de Gram, `θ(g_n)/π = n`, et avec `S_n = N(g_n) − n − 1` :

```text
S_{n+1} − S_n = c_n − 1                       exactement
```

Donc `D` est, à constante près, le **lift discret de la fonction d'argument** aux points de
Gram. Contrôle sur 2000 cellules : résidu `0`.

C'est ce qui donne à la branche zéro sa légitimité analytique : le porteur n'est pas un
codage inventé, c'est l'argument de ζ. Et c'est aussi la troisième raison des échecs :

> **`LOCK-H` est un problème de lift d'argument NON LOCAL. Continuer à inventer des tables
> locales de signes est une fausse direction.**

### 2.5 E068 — l'amplification non locale, sans cancellation (§9)

```text
S_total − S_line = 2W
A_m = Σ_{n ≤ m} (S_total − S_line) = 2 Σ_{n ≤ m} W_n
```

`W` entier, non négatif, monotone ⇒ **une première paire hors ligne crée un décalage `+2`
permanent**, et `A_m` **ne peut avoir aucune cancellation** : après le premier `W ≥ 1`, elle
croît au moins linéairement.

**Résultat de la branche zéro :** hors ligne, `A_m` est une quantité entière, non
compensable, à **croissance au moins linéaire** en `m`.

---

## §3 — La fermeture

### 3.1 L'énoncé

Les deux branches produisent, sur le même axe d'indices et à partir de la même source :

```text
BRANCHE PREMIÈRE (canal différentiel χ₃) :  holonomie de bloc, MODULE EXACTEMENT 1,
                                            sans croissance, close pour la composition

BRANCHE ZÉRO (lift d'argument)           :  A_m, entière, SANS CANCELLATION,
                                            croissance ≥ linéaire dès que d ≠ 0
```

> **SOUDURE TERMINALE (T).** Le lift d'argument des vrais zéros, lu dans le canal
> différentiel `χ₃`, réalise l'holonomie de la grammaire première sur le même intervalle.

### 3.2 Pourquoi (T) ferme, immédiatement

```text
(T) ⇒ A_m est contrainte par une quantité de module exactement 1 sur tout intervalle
    ⇒ A_m est bornée
E068 ⇒ si W ≥ 1 quelque part, A_m croît au moins linéairement, sans cancellation possible
    ⇒ contradiction
    ⇒ W = 0 partout
§7  ⇒ N = N0
    ⇒ tout zéro est sur la ligne  ⇒  d = 0.
```

Et la Gate anti-circularité est respectée dans le bon sens : `W = 0`, `N = N0`,
« `A_m` borné » sont ici des **conclusions dérivées**, jamais des prémisses. C'est
exactement ce que §9 exige :

> « `A_m est uniformément borné` … n'est admissible que comme **conclusion** d'une identité
> prime/zêta indépendante. La piste est donc : **dériver**, pas supposer. »

### 3.3 Ce qui rend la dérivation possible aujourd'hui et pas avant

Deux moitiés du travail dur sont **déjà faites**, et c'est ce qui distingue cette stratégie
des précédentes :

```text
la moitié ZÉRO   : la NON-CANCELLATION est déjà acquise (E068, W entier monotone).
                   C'est habituellement le point difficile de tout argument de ce type,
                   et il est réglé par la monotonie de W, pas par une estimation.

la moitié PREMIÈRE : la BORNITUDE est déjà acquise, et sous sa forme la plus forte —
                   un MODULE EXACTEMENT ÉGAL À 1, pas une majoration asymptotique.
```

Il ne reste donc à établir ni la non-cancellation, ni la bornitude : uniquement leur
**mise en face**, sur le même intervalle, dans le canal différentiel.

---

## §4 — Pourquoi RH n'a pas été fermée plus tôt : cinq cécités, toutes documentées

Chacune explique une famille entière de tours échoués, et chacune est écrite dans nos
propres documents.

```text
C1  CÉCITÉ DE CANAL (§5)
    Le canal commun ζ a la même composante commun→commun = 1/2 pour les quatre
    transitions : il est aveugle aux quatre labels.
    Tours perdus : toutes les routes énergie, Mellin, B4, PSD, positivité, |q|,
    plancher réfléchi. Elles vivaient toutes dans le canal commun.

C2  CÉCITÉ DE PARITÉ (§6)
    La paire réfléchie hors ligne change c de +2 : la parité ne bouge pas.
    Tours perdus : tous les alphabets {0,1,2}, automates binaires, tables de signes,
    motifs, fenêtres, familles.

C3  CÉCITÉ DE LOCALITÉ (§8)
    LOCK-H est un problème de lift d'argument NON LOCAL.
    Tours perdus : toutes les recherches de détecteur local, d'intrus, de collision
    de hauteur isolée.

C4  CÉCITÉ DE PROVENANCE (§9)
    « A_m borné » et « S_total = S_line cofinal » sont TARGET-STRENGTH s'ils sont
    supposés. Les tours qui les ont posés comme prémisse ont produit des équivalences,
    jamais des preuves.

C5  CÉCITÉ DE TYPE (constat du dépôt Lean)
    L'objet zéro formalisé est `ZeroSource { member, mult }` : des POINTS, aucun
    morphisme. Or `S_{n+1} − S_n = c_n − 1` est un TRANSPORT, il se compose.
    Un transport y est littéralement inexprimable, donc tout objet construit dessus
    est transporté par `congrArg` sans rien contraindre.
```

Les cinq se résument en une phrase : **le programme a comparé des valeurs dans le canal
aveugle, avec des porteurs quotientés, sur des fenêtres locales, en supposant ce qu'il
devait dériver, dans un type qui ne peut pas exprimer un transport.**

La stratégie présente inverse les cinq simultanément : canal différentiel, porteur entier
non quotienté, énoncé non local, bornitude dérivée et non supposée, objet de type transport.

---

## §5 — Ce qui reste à faire, exactement

Une seule flèche, décomposée en trois travaux dont aucun n'invente d'objet neuf.

```text
T1  Écrire le lift d'argument S_n comme TRANSPORT (fibre + composition), et non comme
    fonction d'une ZeroSource. Réparation de C5. Changement de TYPE, pas d'énoncé.
    Matériau : §6, §8, S_{n+1} − S_n = c_n − 1.

T2  Projeter ce transport sur le canal DIFFÉRENTIEL χ₃, jamais sur le canal commun.
    Réparation de C1. Matériau : §5, changement de base exact, les quatre matrices et
    leur loi de composition.

T3  Prouver (T) : sur un même intervalle, le transport projeté réalise l'holonomie de
    bloc de la grammaire première. Réparation de C3 et C4 : l'énoncé est non local et
    la bornitude en est une conséquence, pas une hypothèse.
```

Puis la conclusion est mécanique : (T) + E068 ⇒ `W = 0` ⇒ `N = N0` ⇒ `d = 0`.

---

## §6 — Ce que cette stratégie prédit, donc où elle est réfutable

```text
P1  Le lift entier S_n doit se composer exactement, et son holonomie de bloc doit ne
    dépendre que des extrémités — comme ∏(1 − 2·cross_n). Si l'holonomie de S dépend
    du chemin, (T) est fausse et la stratégie tombe.
    TEST NUMÉRIQUE, sans Lean, sur les cellules de Gram déjà utilisées par E067.

P2  Projeté sur le canal commun, le transport doit être AVEUGLE (composante 1/2
    identique). Projeté sur le canal différentiel, il doit séparer les quatre labels.
    Si le différentiel est aveugle lui aussi, C1 est plus large que prévu et il n'y a
    plus de canal disponible.
    TEST NUMÉRIQUE.

P3  Une paire hors ligne insérée artificiellement doit décaler A_m de manière permanente
    et non compensée. C'est E068 ; le test est une revérification de contrôle.
```

`P1` est le test décisif et il est peu coûteux : E067 a déjà les 2000 cellules.

---

## §7 — Statut, énoncé par énoncé

```text
§4  grammaire première forte, close pour la composition          ACQUIS (doc maître)
§5  changement de base exact ζ / L(s,χ₃)                         ACQUIS
§5  no-go : canal commun aveugle aux 4 labels                    ACQUIS  ← gouverne tout
§5  tour harmonique par Möbius, γ → γ/m                          ACQUIS
    holonomie de bloc, module exactement 1                        COMPILÉ
§2  axe vertical = γ ; β = défaut secondaire                     ACQUIS
§6  grammaire verticale = relèvement entier, c − 1 porteur       ACQUIS
§6  paire réfléchie : +2 sur c, parité inchangée                 ACQUIS
§7  W entier, ≥ 0, monotone, sans cancellation                   ACQUIS
§8  E067 : S = lift d'argument, résidu 0 sur 2000 cellules       ACQUIS
§9  E068 : A_m sans cancellation, croissance ≥ linéaire          ACQUIS

(T) SOUDURE TERMINALE                                            À PROUVER  ← unique
T1  lift d'argument comme transport                              À FAIRE (type)
T2  projection sur le canal différentiel                         À FAIRE
T3  réalisation de l'holonomie sur le même intervalle            À PROUVER

(T) ⇒ W = 0 ⇒ N = N0 ⇒ d = 0                                    MÉCANIQUE
RIEMANN_HYPOTHESIS_PROVED                                        false
```

**Résumé de la démarche complète.** La source arithmétique produit une grammaire close pour
la composition ; le changement de base exact la sépare en un canal commun aveugle et un
canal différentiel `χ₃` qui porte les quatre labels ; Möbius transforme ce canal en tour
harmonique dont l'holonomie de bloc a un module exactement égal à `1`. Du côté des zéros,
le porteur correct n'est pas l'automate binaire mais le relèvement entier, qui est le lift
d'argument aux points de Gram ; une paire réfléchie hors ligne y crée un décalage `+2`
permanent que la parité ne voit pas, et dont la somme non locale croît linéairement sans
cancellation possible. Fermer RH, c'est établir que ce lift d'argument, lu dans le canal
différentiel, réalise l'holonomie de la grammaire première sur le même intervalle : une
quantité de module `1` ne peut pas porter une croissance linéaire sans cancellation, donc
`W = 0`, donc `N = N0`, donc `d = 0`.
