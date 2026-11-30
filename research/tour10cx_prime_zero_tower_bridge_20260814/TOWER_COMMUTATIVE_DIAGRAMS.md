# Tour 10CX — Diagrammes commutatifs premiers ↔ tour ↔ zéros

## D1 — Le carré EXACT et COMPILÉ (formule explicite)

```text
             Λ(n), n < x                         multiset {ρ} avec multiplicités
                  |                                        |
                  | somme finie                            | ∑' -m_ρ · x^ρ/(ρ(ρ+1))
                  v                                        v
        smoothedVonMangoldtSum x  ===============  x/2 + c₀ + c₁x⁻¹ + T_triv + T_ρ
                                  smoothed_riemann_explicit_formula
                                  ZetaSmoothedExplicitFormulaP4_6.lean:217
                                  hypothèse UNIQUE : 1 < x
```

`EXACT_COMMUTATIVE_DIAGRAM_FOUND = true`. C'est le diagramme le plus fort du corpus :
inconditionnel, bilatéral, sans transport `M^Z`.

**Ce qu'il donne** : d entre dans le membre de droite uniquement par `|x^ρ| = x^(1/2+d)`.
Donc `d` est exactement **l'exposant de croissance de l'erreur première**.

**Ce qu'il ne donne pas** : une seconde équation. Les deux membres sont deux
représentations de la même fonction, reliées par Perron + résidus. Une identité entre deux
représentations d'un seul objet est une équation, pas deux.

## D2 — Le carré du canal premier (domaines disjoints)

```text
   quatre secteurs grammaticaux ------> ∑_τ grammarSectorPrimeDirichlet τ s
              |                                        ||
              | Re s > 1 seulement                     ||  primeGrammarChannelContinuation_
              |                                        ||  eq_fourGrammarSectors  (1 < s.re)
              v                                        vv
        (aucun zéro ici)                     -ζ'/ζ(s) - s·correction(s)
                                                       |
                                                       | prolongement analytique
                                                       v
                                        pôle d'ordre -1 en chaque zéro ρ
                                        meromorphicOrderAt_..._zero  (1/2 < ρ.re)
```

Le carré commute, mais **les deux entrées ne se rencontrent jamais au même point de ℂ** :
la grammaire vit sur `Re s > 1`, les zéros sur `0 < Re s < 1`. La seule flèche qui traverse
est le prolongement analytique, c'est-à-dire un fait d'**unicité**, non une contrainte.

C'est la **FRACTURE D'ABSCISSE**, et c'est le résultat structurel central de ce tour.

## D3 — Le carré de la tour à plusieurs étages

```text
        q(p,ρ)  --( · )^m -->  q(p,ρ)^m  =  q(p^m, ρ)          towerCharacter_pow_base
           |                        |
           | grammaire fixe f       | idealNorm
           v                        v
        q(N(p),ρ) --( · )^k --> q(N(p),ρ)^k                    surviving_floor_eq_tower_over_idealNorm
```

Commute exactement (Round26DO/DP). Mais toute la colonne verticale est un **changement de
base** `P -> P^f` : en coordonnée `N(p)` les deux grilles coïncident, et la déformation
radiale agit par un scalaire réel > 0 (`towerCharacter_idealNorm_radialDeform`).

## D4 — Le carré manquant

Le carré qu'il FAUDRAIT et qui n'existe pas :

```text
   grammaire (secteurs)  ---------->  X          sur 0 < Re s < 1
            |                         ^
            | ?                       | analytique indépendante
            v                         |
   ??? -------------------------> structure zéro
```

Aucune flèche compilée ne place un objet **grammatical** à l'intérieur de la bande
critique. L'unique candidat est X8 de la matrice : le vecteur des résidus sectoriels
(`sector_residue_pinned` / `_one_parameter` / `_cross_eq_two_mul_free`, Round26DI),
et il est conditionné à la régularité de `cobord` et de `χ₃` en ρ — deux flèches non
compilées.

## Bilan des diagrammes

```text
EXACT_COMMUTATIVE_DIAGRAM_FOUND        = true   (D1, D2, D3)
DIAGRAM_YIELDING_TWO_INDEPENDENT_LAWS  = false
MISSING_ARROW                          = un objet grammatical DANS la bande critique
```
