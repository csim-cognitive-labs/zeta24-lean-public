# Tour 10DA-R — Correctif : ce qui était prouvé, ce qui était seulement inféré

Module : `RhGapCriterion/Round26DUConditionalClosureArchitecture.lean`
13 théorèmes, 0 sorry, 0 admit, aucun axiome nouveau, `FULL_BUILD` exit 0.
Section normative : `docs/RH_Hypotheses.md` §17.

Aucun énoncé du Tour 10DA n'est effacé. Ce document sépare, par preuve, les théorèmes des
inférences.

---

## 1. L'erreur centrale, et sa réfutation compilée

### Ce qui était prouvé

```lean
towerRadialObservable_eq_at_re : F ρ ↔ F ↑(ρ.re)
```

Vrai, et conservé.

### Ce qui était inféré, sans preuve

> « aucune preuve consommant `ζ(ρ)=0` ne peut établir `F` »

Énoncé méta-mathématique de non-dérivabilité. Il n'apparaît dans aucun théorème Lean. Il
est **FAUX**, et voici le contre-modèle compilé :

```lean
radialObservable_re_lt_one : TowerRadialObservable (fun ρ => ρ.re < 1)
zetaZero_re_lt_one         : riemannZeta ρ = 0 → ρ.re < 1
towerRadial_does_not_block_zeta_provenance :
    ∃ F, TowerRadialObservable F ∧ (∀ ρ, riemannZeta ρ = 0 → F ρ)
```

`ρ.re < 1` ne dépend que de `Re ρ` — c'est donc une observable radiale de tour, au sens
exact de la définition du Tour 10DA. Et c'est simultanément un théorème sur les vrais
zéros : Hadamard–de la Vallée Poussin, dont la preuve consomme le produit eulérien.

**Une conclusion ne dépendant que de `Re ρ` peut parfaitement être obtenue par un théorème
dont l'hypothèse est `ζ(ρ)=0`.** La catégorie `TARGET_STRENGTH_BY_TYPE` est retirée comme
critère de rejet.

### Le grep, à sa portée exacte

```text
PROUVÉ    : le pont towerCharacter ↔ riemannZeta n'est pas actuellement implémenté
NON PROUVÉ: le pont est impossible
```

C'est un audit de l'état du code, pas un théorème d'impossibilité.

---

## 2. H13-LOOP réouverte — et c'est une clôture conditionnelle réelle

`nilpotent_offDiagonal_transition` porte sur la flèche `1 → 5`. **Ce n'est pas un chemin
fermé.** Elle réfute la variante « rayon spectral d'une transition élémentaire », et rien
de plus. Sur une boucle, la réalisation amplifie :

```lean
loop_iterate_smul : (z • loopProjector) ^ n = z ^ n • loopProjector
loopHolonomy_bounded_forces_critical :
    (∀ n, ‖z‖^n ≤ C) → (∀ n, ‖z‖⁻¹^n ≤ C') → ρ.re = 1/2
```

L'itération d'une boucle conserve exactement `z^n`. Une condition de compacité sur
l'holonomie de boucle ferme. `H13_LOOP = OPEN`.

---

## 3. C1 retiré de la file Lean

Le candidat C1 appariait `a_MN` (bloc premier/tour) et `b_MN` (lift sur `[g_M, g_N]`).
C'est l'appariement par rang que le corpus interdit :

```text
RIG-131  appariement direct p_k ↔ γ_k par rang            = REFUTED
RIG-139  rang ↔ rang = interface de test, pas partenariat canonique
```

Prérequis avant toute formalisation : un théorème de synchronisation d'intervalles **non
fondé sur le rang**. La spécialisation Lean de `S_n = N(g_n) − n − 1` aux vrais objets
Gram/ζ/θ reste par ailleurs ouverte.

---

## 4. E6–E8 : portée exacte

Les nombres sont exacts et reproductibles. Mais les 300 zéros viennent de `mp.zetazero` :
leur partie réelle vaut `1/2` **par construction**. L'expérience ne contient aucune
information sur un éventuel zéro hors ligne, et ne peut donc pas établir que le lift est le
« seul objet ζ-porteur ». E8 est un contrôle de sanité.

Seul contenu promu des Tours 10DA / 10DA-R : le Lean de DT et DU.

---

## 5. Ce qui survit du Tour 10DA

```text
scalar_partialIsometry_iff        NO-GO DE CLASSE, réel et utile :
                                  si la réalisation reste z·τ, la partial-isometry
                                  ne donne rien de plus que ‖z‖ = 1.
                                  Ne dit RIEN des réalisations non scalaires.
singleBlock_bound_is_vacuous      une borne libre sur un bloc isolé est vide
nilpotent_offDiagonal_transition  le rayon spectral d'une FLÈCHE est aveugle au scalaire
towerRadialObservable_eq_at_re    vrai — mais sans conséquence d'impossibilité
```

---

## 6. Les six amplifications — « si nous avions ceci, alors d = 0 / W = 0 »

Chacune est un théorème compilé qui **réduit** ce qu'il faut prouver.

| | hypothèse suffisante | conclusion | ce que cela économise |
|---|---|---|---|
| **A1** | `Re ρ ≤ 1/2` pour tous les zéros | `Re ρ = 1/2` | **la moitié du travail** : jamais l'égalité, la FE fournit l'autre côté |
| **A2** | `W` entier, majoré par un réel `f < 1` | `W = 0` | **jamais l'annulation exacte** : une majoration numérique strictement < 1 suffit |
| **A3** | `W` monotone, borné < 1 à des hauteurs **cofinales** | `W ≡ 0` partout | **jamais toutes les hauteurs** : une suite `T_k → ∞` suffit |
| **A4** | `|d| ≤ ε` pour tout `ε > 0` | `d = 0` | **aucun terme terminal** : une suite de régions sans zéro se resserrant suffit |
| **A5** | holonomie de boucle à itérés bornés des deux côtés | `d = 0` | H13-LOOP ; interdit la dilatation cumulative sans fixer aucune valeur |
| **A6** | exposant de Chebyshev **supérieur** `θ` | `|d| ≤ θ − 1/2`, et `θ = 1/2` ferme | **une majoration, d'un seul côté** ; route **graduelle**, pas tout-ou-rien |

### Les combinaisons les plus économiques

```text
A6 + A1   il suffit de MAJORER l'exposant d'erreur de Chebyshev par 1/2.
          Pas d'identité, pas de minoration, un seul côté.
          Tout θ < 1 déjà obtenu donne DÉJÀ |d| ≤ θ − 1/2 : progrès mesurable.

A2 + A3   il suffit d'une majoration analytique de W dont la valeur numérique tombe
          sous 1, et seulement à des hauteurs arbitrairement grandes.
          L'intégralité et la monotonie font le reste.

A5 + A1   il suffit d'interdire la dilatation cumulative le long d'une boucle
          grammaticale — sans jamais imposer ‖z‖ = 1.
```

**C'est la cible la plus faible actuellement identifiée** : une majoration unilatérale,
numérique, asymptotique. Aucune de ces trois formes ne demande une identité exacte.

---

## 7. État corrigé

```text
H0        = REFUTED_AS_TERMINAL_TARGET
H1        = OPEN / provenance ouverte
H2        = TARGET-STRENGTH démontré dans la classe SCALAIRE ; OPEN hors de cette classe
H3        = OPEN — provenance ouverte (A1 la réduit)
H4 naïve  = REFUTED (vide en rang 1)
H4 restr. = OPEN, pas réfutée
H5        = OPEN, pas prouvée équivalente à H4
H6        = clôture aval démontrée, provenance OUVERTE — programme énergie RÉTABLI
H7        = OPEN, exige d'abord un raccord non-rang entre intervalles
H13-loop  = OPEN
H13-arrow = REFUTED (scope exact)

CATEGORIE_TARGET_STRENGTH_BY_TYPE = RETIRÉE (réfutée par contre-modèle compilé)
INDEPENDENT_D_CONSTRAINT_FOUND    = false
RIEMANN_HYPOTHESIS_PROVED         = false
```
