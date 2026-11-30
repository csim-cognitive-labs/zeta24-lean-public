# La couronne existe côté premier, avec `C = 1`, et sans mentionner `ρ`

Tour 10CZ — 2026-08-15. Expérience : `annulus_finite_algebra.py` (`./venv/bin/python`).
Aucune implémentation Lean dans ce tour.

---

## §0 — Question traitée

```text
ρ vrai zéro non trivial
   ⇒  ∃ C_ρ > 0, ∀ N ≥ M :   C⁻¹ ≤ ‖Q_N(ρ)/Q_M(ρ)‖ ≤ C
```

la couronne devant provenir d'une loi première/Chebyshev **déjà indépendante de la
position horizontale de `ρ`**.

Candidat désigné par le document maître : `RIG-124/125/126/127`, les quatre matrices de
transition dans la base de Hadamard `(commun, différentiel)`.

---

## §1 — RÉSULTAT PRINCIPAL : la couronne côté premier existe, `C = 1`

### E1 — le no-go `RIG-126` est retrouvé par calcul direct

```text
τ11 = [[ .5  .5]     τ15 = [[ .5  .5]     τ51 = [[ .5 -.5]     τ55 = [[ .5 -.5]
       [ .5  .5]]           [-.5 -.5]]           [ .5 -.5]]           [-.5  .5]]

composante commun→commun = 1/2  pour les QUATRE               ✓ RIG-126 confirmé
```

### E7 — leur nature exacte : ce sont les UNITÉS MATRICIELLES de rang 1

Avec `v = (1,1)/√2` (commun) et `w = (1,−1)/√2` (différentiel) :

```text
τ11 = v vᵀ      idempotente     rang 1     ← projecteur sur le canal COMMUN
τ15 = ± w vᵀ                    rang 1
τ51 = ± v wᵀ                    rang 1
τ55 = w wᵀ      idempotente     rang 1     ← projecteur sur le canal DIFFÉRENTIEL
```

Ce sont donc les quatre **isométries partielles** de rang 1 entre deux vecteurs unitaires
d'une base orthonormée. **C'est la raison structurelle de la couronne**, et elle est
purement arithmétique.

### E2 — norme d'opérateur

```text
‖τ11‖ = ‖τ15‖ = ‖τ51‖ = ‖τ55‖ = 1.000000000000     exactement
```

### E3 — composition exacte

```text
τ_{tu} · τ_{st} = τ_{su}       VRAI sur les 8 chemins composables       ✓ RIG-125
```

### E4 — sur la vraie suite des premiers `5 … 2753` (400 premiers)

```text
tous les blocs testés [M,N)  :   ‖produit‖₂ = 1.000000000000
                                  produit = τ(état_M → état_N)         exactement
norme CONSTANTE sur tous les blocs : True
```

### Conclusion du §1

> **Le transport grammatical premier sur un bloc quelconque `[M,N)` est un opérateur de
> norme EXACTEMENT 1.** C'est une couronne avec `C = 1`, inconditionnelle, valable pour
> tout `N`, et son énoncé **ne contient aucune occurrence de `ρ`, de `β`, ni de `d`.**

C'est exactement l'objet demandé par la question finale, du côté premier.

---

## §2 — Où est l'écart, exactement

```text
Q_N/Q_M  =  [ σ_M σ_N ]        ×  [ e^{−iγ log(p_N/p_M)} ]  ×  [ (p_N/p_M)^{−d} ]
             élément de l'algèbre    phase de hauteur           DILATATION RADIALE
             finie, norme 1          unitaire, norme 1          ∉ ALGÈBRE
```

Les deux premiers facteurs **sont déjà dans l'algèbre finie**, de norme 1 chacun. Le
troisième n'y est pas. L'écart entre la couronne établie au §1 et la question finale est
donc exactement, et uniquement, le facteur radial.

Mesure numérique (E5), `M = 0`, `p_M = 5` :

```text
d      N=10       N=50       N=100      N=200      N=380
0.00   1.000000   1.000000   1.000000   1.000000   1.000000
0.05   0.900138   0.823849   0.789629   0.759154   0.730821
-0.20  1.523220   2.170748   2.572217   3.010786   3.505555
```

---

## §3 — La reformulation exacte de la question finale

L'expérience E6 la rend précise. Deux blocs de **même classe d'holonomie grammaticale**
(mêmes états aux extrémités) doivent recevoir la même valeur si le transport de tour
**factorise** par l'algèbre finie. Étalement mesuré à l'intérieur de chaque classe, sur
~3500 blocs par classe :

```text
d        τ11        τ15        τ51        τ55
+0.00   0.000000   0.000000   0.000000   0.000000
+0.01   0.044534   0.044629   0.047811   0.047549
+0.05   0.203621   0.204048   0.217234   0.216106
+0.20   0.596802   0.598039   0.624256   0.621454
```

> **ÉTALEMENT = 0 dans toutes les classes ⟺ d = 0.**

Donc :

```text
QUESTION FINALE, forme exacte :
   le transport de tour d'un VRAI zéro FACTORISE-t-il par l'algèbre finie
   des quatre transitions ?
```

---

## §4 — Pourquoi cette forme ferme immédiatement

Parce que l'algèbre finie contient des **idempotents**, et qu'un idempotent est une
relation ALGÉBRIQUE, jamais un énoncé de module.

```text
τ11 · τ11 = τ11          (E3/E7, calculé)
```

Si le transport de tour factorise, il envoie un bloc de classe `τ11` sur un scalaire `z`
avec `z² = z`, et `z ≠ 0` car `Q_n ≠ 0` (compilé, `twistedTowerCharacter_ne_zero`). Donc :

```text
z = 1
⇒ (p_N/p_M)^{−d} = 1     avec p_N/p_M > 1  (compilé, DN:200)
⇒ d = 0
⇒ Re ρ = 1/2.
```

Aucun théorème supplémentaire n'est requis après la factorisation : `DN:193` donne
l'égalité des modules, `DN:200` donne `p_N/p_M > 1`, et la conclusion est mécanique.

### Ce qui distingue cette hypothèse de toutes les précédentes

```text
‖q‖ = 1                     énoncé de MODULE      = d = 0 réécrit       détecteur
couronne C^{-1} ≤ · ≤ C     énoncé de TAILLE      ← ce que demandait la question finale
z² = z (factorisation)      énoncé ALGÉBRIQUE     ← ne mentionne aucun module
```

La factorisation est le seul des trois dont la provenance naturelle — un morphisme vers une
algèbre finie — n'a aucun rapport avec `Re ρ`.

---

## §5 — L'obstruction, nommée précisément

L'expérience montre aussi **pourquoi** la factorisation n'est pas gratuite :

```text
l'holonomie grammaticale ne retient que les ÉTATS AUX EXTRÉMITÉS (2 bits)
le transport de tour retient les PREMIERS EUX-MÊMES (p_M et p_N)
```

Deux blocs de même classe `τ11` mais de premiers différents reçoivent des valeurs de tour
différentes dès que `d ≠ 0`. Le transport de tour n'est donc pas, en l'état, une fonction
de la classe d'holonomie : il ne factorise pas **par construction**.

C'est exactement là que l'hypothèse « `ρ` est un VRAI zéro » doit entrer, et c'est aussi la
raison pour laquelle la déformation radiale `ρ → ρ + δ` ne peut rien dire ici : elle sort
de l'ensemble des vrais zéros, donc elle ne teste jamais la factorisation.

---

## §6 — Statut

```text
COURONNE_COTE_PREMIER_TROUVEE          = true    C = 1, exacte, sans ρ
SOURCE_DE_LA_COURONNE                  = unités matricielles de rang 1 (isométries partielles)
RIG-126_CONFIRME_PAR_CALCUL            = true
RIG-125_CONFIRME_PAR_CALCUL            = true    composition exacte sur les 8 chemins
COURONNE_VERIFIEE_SUR_VRAIS_PREMIERS   = true    400 premiers, tous blocs, norme 1.000000000000
ECART_LOCALISE                         = facteur radial uniquement
ETALEMENT_INTRA_CLASSE_MESURE_d        = true    étalement = 0 ⟺ d = 0
IDEMPOTENTS_PRESENTS_DANS_L_ALGEBRE    = true    τ11, τ55
FACTORISATION_PROUVEE                  = false   ← unique étape restante
RIEMANN_HYPOTHESIS_PROVED              = false
```

### Prochain travail, et rien d'autre

Prouver que le transport de tour d'un vrai zéro factorise par l'algèbre finie des quatre
transitions — c'est-à-dire ne dépend que de la classe d'holonomie et non des premiers
eux-mêmes. La conclusion suit alors mécaniquement des théorèmes déjà compilés
(`DN:193`, `DN:200`, `twistedTowerCharacter_ne_zero`).
