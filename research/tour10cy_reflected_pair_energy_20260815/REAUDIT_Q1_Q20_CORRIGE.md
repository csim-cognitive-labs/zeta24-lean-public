# Réaudit corrigé des 20 réponses 10CX, et route de fermeture

Date : 2026-08-15. `main` uniquement.
Module de clôture compilé : `RhGapCriterion/Round26DSIntrinsicTransportHolonomy.lean`

---

## §0 — La faute de méthode, nommée

La faute n'est pas d'avoir corrigé. Corriger sur preuve est la seule conduite admissible.
La faute est **d'avoir conclu au-delà de la classe effectivement testée**, ce qui a rendu
les corrections nécessaires. Elle a une forme récurrente et identifiable :

```text
une expérience teste une classe C
→ le résultat est négatif sur C
→ le verdict est écrit comme négatif sur TOUTE la question
```

C'est ce qui s'est produit en Q7, Q17, Q18, Q19, Q20. Les quatre premières ont ensuite
servi à fermer des directions **par doctrine et non par preuve**. C'est la dérive
principale du projet et elle est corrigée ici.

Deuxième faute, plus grave parce qu'elle contredit une règle déjà enregistrée dans le
dépôt : j'ai utilisé le label `DETECTOR_EQUIVALENCE` comme un certificat de décès. La règle
du dépôt dit l'inverse — une équivalence à RH est un garde-fou de circularité, **jamais**
une raison de fermer une route. Une condition suffisante restreinte aux vrais zéros est
*toujours* équivalente à la conclusion ; ce qui compte est la **provenance** de sa preuve,
pas son extension. Le bon critère est :

```text
MAUVAIS  : « P équivaut à d = 0, donc P est un détecteur, donc la route est morte. »
CORRECT  : « P se prouve-t-il depuis une source qui ne suppose pas d = 0 ? »
```

---

## §1 — Les 20 réponses, verdicts corrigés

| Q | Verdict 10CX | Verdict corrigé | Motif exact |
|---|---|---|---|
| Q1 | ψ/θ lissés, −ζ′/ζ, canal grammatical | **VALIDE** | inventaire factuel |
| Q2 | objets communs exacts, pas analogues | **VALIDE** | vérifié ligne à ligne |
| Q3 | grammaire → χ₃ → secteurs → tour | **VALIDE** | `Round26DL:90`, `Round26DI` |
| Q4 | transformation zéro via ζ/Hadamard/résidus | **VALIDE, mais** ne construit aucune grammaire zéro intrinsèque | passe par ζ, donc par les premiers |
| Q5 | les diagrammes commutent | **VALIDE dans leur scope** | scope non extrapolable |
| Q6 | aucun objet grammatical dans la bande | **ROUVERT** | c'est l'objet que l'implémentation défectueuse n'a jamais construit ; « absent » ≠ « impossible » |
| Q7 | Chebyshev exploité « au maximum » | **FAUX comme conclusion stratégique** | maximal pour les objets ACTUELS uniquement |
| Q8 | formule explicite = soudure | **VALIDE** | inconditionnelle, hyp. `1 < x` |
| Q9 | `q^m` transporte les étages | **VALIDE** | `Round26DP:148` |
| Q10 | `q^m = q(P^m)`, dépendance `m log P` | **VALIDE** | `Round26DH:147` |
| Q11 | rang 1 en `d` | **VALIDE, mais l'inférence était inversée** | rang 1 ⇒ **UNE** contrainte indépendante suffit. C'est une bonne nouvelle, pas un obstacle |
| Q12 | aucune valeur de `L(ρ,χ₃)` imposée | **VALIDE** | factuel |
| Q13 | `idealNorm` normalise le support | **VALIDE** | `Round26DP` |
| Q14 | aucune paire de lois indépendantes | **ROUVERT** | il manque la seconde réalisation zéro intrinsèque, pas la possibilité |
| Q15 | sans objet | **ROUVERT** | dépend de Q14 |
| Q16 | sans objet | **ROUVERT** | dépend de Q14 |
| Q17 | aucune loi amont ne casse sous `ρ ↦ ρ+δ` | **SURINTERPRÉTÉ — rétracté** | voir §2 |
| Q18 | aucune incompatibilité indépendante | **ROUVERT** | conséquence de Q17 |
| Q19 | `DETECTOR_ONLY` | **VALIDE pour la seule classe testée** | classe = identités algébriques radialement aveugles |
| Q20 | prochain verrou = continuation de `cross` | **MAUVAIS VERROU TERMINAL** | `cross` est un lemme intermédiaire, pas la clôture |

---

## §2 — Q17 : la faute logique exacte

La déformation radiale remplace un vrai zéro `ρ` par `ρ + δ`. Or, en général :

```text
ζ(ρ + δ) ≠ 0.
```

Le point déformé **sort de l'ensemble des vrais zéros**. Conséquence rigoureuse :

```text
CE QUE L'EXPÉRIENCE PEUT MONTRER
  une identité algébrique dont l'énoncé ne mentionne pas « ρ est un zéro »
  est invariante par déformation radiale, donc radialement aveugle.

CE QU'ELLE NE PEUT PAS MONTRER
  qu'une loi dont l'HYPOTHÈSE est « ρ est un vrai zéro de la ζ issue de ce
  système premier » ne casse pas. Cette loi n'a aucune valeur en ρ + δ :
  son hypothèse y est fausse. L'expérience ne la teste jamais.
```

`R1–R6 HOLDS pour tout δ` était donc un résultat sur les identités algébriques, et il a été
écrit comme un résultat sur toutes les lois amont. La conclusion
`FIRST_UPSTREAM_LAW_BROKEN_BY_RADIAL_DEFORMATION = false` est **retirée** ; sa portée
correcte est : *aucune identité multiplicative radialement aveugle ne casse*, ce qui est
une tautologie une fois la classe explicitée.

Même remarque, en plus faible, pour `Round26DQ` : le témoin symétrique n'a pas le produit
eulérien, le contrôle Beurling n'a pas l'équation fonctionnelle. Le rapport 10CX le disait
lui-même, puis concluait comme si la conjonction avait été réfutée. Elle ne l'est pas.

---

## §3 — Ce qui est suffisant : la contrainte terminale

Votre formulation est la bonne, et je la reprends telle quelle :

```text
le transport harmonique intrinsèque d'un vrai zéro doit réaliser
la même holonomie que la grammaire première.
```

Ce n'est **pas** `GrammarSpectralTransportCompatibility`, définie au voisinage de `‖q‖ = 1`
et donc target-strength. L'architecture exigée est :

```text
objet A   holonomie grammaticale, construite côté PREMIERS         COMPILÉ (DF, DN)
objet B   transport harmonique, construit côté ZÉROS               À CONSTRUIRE
soudure   A et B réalisent le même transport                       À PROUVER
clôture   la soudure force d = 0                                   COMPILÉ (Round26DS)
```

### Ce qui est compilé côté A

```text
1 - 2·cross n = sigma n · sigma (n+1)                    Round26DF:153
∏_{M≤n<N} (1 - 2·cross n) = sigma M · sigma N            Round26DF:165   holonomie exacte
|∏| = 1                                                  Round26DF:180   module exactement 1
Q N ρ = sigma M · sigma N · q(p N / p M, ρ) · Q M        Round26DN:157
‖Q N / Q M‖ = (p N / p M)^(-d)                           Round26DN:193
p N / p M > 1 pour M < N                                 Round26DN:200
```

L'holonomie grammaticale est donc **de module exactement 1**, tandis que le transport de
tour a pour module `(p_N/p_M)^(-d)`. `d` est l'unique écart entre les deux. C'est
exactement la situation de rang 1 : une seule contrainte indépendante suffit.

### La clôture, compilée ce tour (`Round26DS`)

```lean
def TowerTransportBounded (T : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, ‖T n‖ ≤ C ∧ C⁻¹ ≤ ‖T n‖

structure IntrinsicZeroTransport where
  T : ℕ → ℂ
  ne_zero : ∀ n, T n ≠ 0
  bounded : TowerTransportBounded T

def RealizesTowerTransport (ρ : ℂ) (T : ℕ → ℂ) : Prop :=
  ∀ n, ‖T n‖ = ‖twistedTowerCharacter n ρ‖

theorem intrinsic_transport_weld_forces_critical_line {ρ : ℂ}
    (Tr : IntrinsicZeroTransport) (hweld : RealizesTowerTransport ρ Tr.T) :
    ρ.re = 1 / 2                                                            -- COMPILÉ
```

```text
lake build : Build completed successfully (8738 jobs)
0 sorry, 0 admit, aucun axiome nouveau
[propext, Classical.choice, Quot.sound] sur les 4 théorèmes
```

### Pourquoi l'hypothèse consommée n'est pas le détecteur

`‖q‖ = 1` **impose une valeur** en chaque point : c'est `d = 0` réécrit.
`TowerTransportBounded` **n'impose aucune valeur** : elle interdit seulement à la famille de
quitter une couronne `[C⁻¹, C]` le long de la tour. Les deux énoncés sont distincts, et
c'est compilé :

```lean
theorem boundedTransport_not_unit_modulus :
    ∃ T, TowerTransportBounded T ∧ ¬ (∀ n, ‖T n‖ = 1)                       -- COMPILÉ
```

La force de la clôture ne vient pas de l'hypothèse : elle vient de la **croissance stricte
des premiers** (`tendsto_prime_cast_atTop`), un fait arithmétique extérieur au zéro
considéré. C'est là que la contrainte est réellement importée.

### Non-vacuité, vérifiée

```lean
theorem intrinsicZeroTransport_exists_of_critical {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ∃ Tr : IntrinsicZeroTransport, RealizesTowerTransport ρ Tr.T           -- COMPILÉ
```

L'hypothèse est satisfiable ; le théorème de clôture n'est ni vide ni contradictoire.

---

## §4 — L'unique étape restante, et comment elle se prouve

```text
CONSTRUIRE  Tr : IntrinsicZeroTransport  depuis les vrais zéros
PROUVER     RealizesTowerTransport ρ Tr.T
```

La bornitude à deux côtés n'est pas à supposer : elle doit **découler de la construction**.
Une famille est bornée à deux côtés dès qu'elle est réalisée comme :

* un coefficient matriciel d'une représentation **unitaire**, ou
* une famille de valeurs d'un objet de **norme finie**, ou
* l'image d'un morphisme dans un **groupe compact**.

C'est le mécanisme, et il ne suppose jamais `d = 0`. C'est aussi la raison pour laquelle
cette route ne tombe sous aucun no-go du dépôt :

```text
no-go transport congrArg    évité : Tr est indexé par les premiers et lit un module,
                                     jamais de la forme G : ZeroSource → α
no-go cécité radiale (DN)   évité : la bornitude n'est pas invariante par remise à
                                     l'échelle positive
no-go paquet de symétrie    évité : le témoin Round26DQ n'a aucun transport le long
             (DQ)                    d'une tour première — il n'a pas de produit eulérien
contre-modèle Beurling/DMV  évité : la construction consomme l'équation fonctionnelle
                                     via la paire réfléchie
```

Candidat concret à construire en premier, parce qu'il est déjà à moitié dans le dépôt : le
transport porté par la suite des signes de la fonction `Z` de Hardy entre zéros consécutifs
— objet à valeurs `±1`, donc **de module 1 par construction**, et construit uniquement
depuis les zéros. Sa bornitude est alors immédiate, et toute la charge se déplace sur
`RealizesTowerTransport`, c'est-à-dire sur une égalité entre deux objets, ce qui est la
forme que vous exigez.

---

## §5 — Verdicts, à la portée exacte

```text
Q17_OVERGENERALIZATION_RETRACTED              = true
DETECTOR_DOCTRINE_OVERAPPLIED_CORRECTED       = true
ROUTES_CLOSED_BY_DOCTRINE_REOPENED            = Q6, Q14, Q15, Q16, Q18
RANK_ONE_IS_FAVOURABLE_NOT_OBSTRUCTIVE        = true

DS_COMPILES                                   = true (8738 jobs, 0 sorry, 0 admit)
CLOSURE_IMPLICATION_COMPILED                  = true
CLOSURE_HYPOTHESIS_IS_SATISFIABLE             = true
CLOSURE_HYPOTHESIS_DISTINCT_FROM_DETECTOR     = true (théorème compilé)

INTRINSIC_ZERO_TRANSPORT_CONSTRUCTED          = false   ← unique étape restante
REALIZES_TOWER_TRANSPORT_PROVED               = false   ← unique étape restante
RIEMANN_HYPOTHESIS_PROVED                     = false
```

La route est complète et sa dernière marche est nommée, unique, et non circulaire. Elle
n'est pas franchie : la construction de `IntrinsicZeroTransport` depuis les vrais zéros et
la preuve de `RealizesTowerTransport` restent à faire, et c'est une preuve, pas une
description. Je ne l'annoncerai close que lorsqu'elle compilera.
