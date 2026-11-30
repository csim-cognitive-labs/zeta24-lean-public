# Campagne finie Q1–Q4 — 2026-08-24

## Statut

```text
ROLE = EXPERIMENT / FALSIFICATION / FORMULATION SELECTION
PROOF_PREMISE = false
TERMINAL_THEOREM = false
INFINITE_SUMS_USED = false
```

Cette campagne accompagne la réorganisation de `docs/RH_Hypotheses.md` autour des quatre questions actives :

```text
Q1 — retour / valeur
Q2 — arête / distinct-member zero-progression
Q3 — grammaire canonique des gaps de hauteur
Q4 — tour / persistance du défaut
```

Elle ne prouve aucune implication RH. Son rôle est de rejeter les formulations trop faibles et de préciser le producteur fini à chercher.

---

## Données

```text
200 000 premiers
last prime = 2 750 159
120 premières hauteurs de zéros non triviaux
aucune partie réelle utilisée dans Q3
```

Les zéros sont calculés par `mpmath.zetazero`; ils servent uniquement de jeu de contrôle expérimental.

---

# Q1 — RETURN / VALUE

## Question expérimentale

Un retour grammatical réel sur deux changements suffit-il, à lui seul, à annuler la mémoire radiale d'une paire OFF ?

## Construction

On détecte les blocs de premiers dont les états modulo 6 vérifient :

```text
state(n) = state(n+2)
state(n) ≠ state(n+1)
```

c'est-à-dire les retours de changement `5→1→5` ou `1→5→1`.

Pour un défaut synthétique `d`, on mesure uniquement le facteur fini :

```text
|(p[n+2] / p[n])^(-2d) - 1|.
```

## Résultat

```text
two-step change-return blocks = 64 015
```

Sur les 20 000 premiers retours testés :

| d | médiane du défaut de retour | minimum | exactement nul à 1e-15 |
|---:|---:|---:|---:|
| 1e-6 | 1.334e-10 | 1.580e-11 | 0 |
| 1e-3 | 1.334e-7 | 1.580e-8 | 0 |
| 1e-2 | 1.334e-6 | 1.580e-7 | 0 |
| 1e-1 | 1.334e-5 | 1.580e-6 | 0 |

### Verdict

```text
GRAMMATICAL_RETURN_LABELS_ALONE_FORCE_FLATNESS = REFUTED_EXPERIMENTALLY
```

Le producteur de Q1 doit consommer une donnée de valeur/charge/capacité du même objet. Le simple mot de transition ou le simple retour d'état ne suffit pas.

---

# Q2 — EDGE / DISTINCT-MEMBER ZERO-PROGRESSION

## Question expérimentale

Le contexte grammatical local d'une transition de famille `0` suffit-il à distinguer un gap exact nul d'un gap premier positif de famille `0` ?

## Résultat premier

```text
family 0 = 84 857
family 2 = 57 570
family 4 = 57 570
change skeleton alternation = 100 %
```

Pour une transition centrale de famille `0`, les couples `(previous family, next family)` observés sont :

```text
0,0 : 12 911
0,2 : 10 458
0,4 : 10 364
2,0 : 10 364
2,4 : 15 174
4,0 : 10 458
4,2 : 15 128
```

Les deux couples absents sont précisément `2,2` et `4,4`, interdits par l'alternance des changements.

Des contextes de rayon 2 et 3 présentent eux aussi de nombreuses réalisations réellement premières autour d'une famille `0` positive.

### Verdict

```text
LOCAL_LABEL_CONTEXT_ALONE_DISTINGUISHES_EXACT_ZERO = FALSE AS A CANDIDATE
```

Une arête zéro peut posséder des labels locaux compatibles avec une vraie arête première de progression positive. La future loi H-L doit lire la progression, le changement d'identité ou une capacité attachée à la transition, et non seulement famille/pattern/transition.

---

# Q3 — HEIGHT-GAP GRAMMAR

## Question expérimentale

Les hauteurs seules portent-elles un squelette de familles/patterns ressemblant à la grammaire première, et un intrus miroir perturbe-t-il ce squelette ?

## Normalisation expérimentale

Pour deux hauteurs successives :

```text
u_n = (γ[n+1]-γ[n]) * log(γ[n]/(2π)) / (2π)
```

Classification pré-fixée :

```text
u < 0.75            → 2
0.75 ≤ u < 1.25     → 0
u ≥ 1.25            → 4
```

Ces seuils sont expérimentaux et ne constituent aucune définition mathématique canonique.

## Holdout

La moitié finale contient 60 gaps :

```text
family 0 = 28
family 2 = 18
family 4 = 14
alternance des changements = 87.0968 %
```

Permutation des mêmes labels :

```text
3000 permutations
p_empirical = 0.0003332
```

Fraction des mots qui respectent le squelette premier "retirer les 0 puis alterner strictement 2/4" :

```text
L1 = 100.0 %
L2 = 98.3 %
L3 = 94.8 %
L4 = 89.5 %
L5 = 82.1 %
L6 = 74.5 %
```

## Intrus

On insère une classe `2` représentant le gap brut forcé `0` à chacune des 59 positions internes du holdout, sans modifier les autres labels.

Résultat :

```text
59 / 59 positions ajoutent exactement une violation d'alternance.
```

### Verdict

```text
HEIGHT_GAP_GRAMMAR_SIGNAL = CONFIRMED_ON_SMALL_HOLDOUT
CANONICAL_EXACT_LAW = NOT_PROVED
```

La piste H-N mérite réplication et recherche d'une définition canonique sans seuil appris. Une simple réduction modulo 6 ou integerisation brute reste rejetée.

---

# Q4 — TOWER / DEFECT PERSISTENCE

## Question expérimentale

Une dilatation positive de la coordonnée hauteur peut-elle effacer le gap exact nul produit par un couple miroir ?

## Construction

Une hauteur centrale est dupliquée, puis toute la suite est dilatée par `1/m` pour :

```text
m = 1, 2, 3, 5, 7, 10, 20.
```

## Résultat

Pour chaque étage :

```text
zero_gap_count = 1
zero_gap_index = 60
```

Et lorsque la normalisation Q3 est définie sur l'arête :

```text
intruder_class = 2
```

### Verdict

```text
SIMPLE_TOWER_DILATION_ERASES_ZERO_GAP = REFUTED
```

Une dilatation peut modifier l'échelle des gaps non nuls et les voisins, mais ne peut supprimer la dégénérescence exacte `0`.

---

# Recroisement Q1–Q4

Les expériences resserrent le manque commun :

```text
labels seuls                              trop faibles
rang passage↔place                        trop faible
gap exact seul                            détecteur mais pas bridge
retour grammatical seul                   trop faible
simple dilatation de tour                 conserve le défaut
grammaire hauteur expérimentale           signal réel mais non canonique
```

La cible active est donc un objet de type :

```text
FINITE-PAIR-ADMISSIBILITY / CAPACITY CERTIFICATE
```

qui consomme simultanément :

```text
même paire
+ même segment zero-gap
+ même vrai bloc premier
+ vrai retour/pivot
+ une donnée de valeur/charge
```

et impose une borne réellement prime-forced que le cas OFF dépasse.

---

# Audit externe associé : `anthropics/zeta-23-lean`

L'audit externe ne fournit pas la fermeture RH recherchée et son argument possède un plafond formel. Il fournit cependant une méthode utile :

- l'attaque initiale par index négatif échoue structurellement ;
- l'idée est retournée vers l'index positif ;
- les contraintes terme-à-terme sur les paires échouent à cause des interactions ;
- une inégalité jointe rang–trace réussit à « tarifer » ensemble plusieurs types de blocs ;
- `Zeta23/ZeroSide/TightMult.lean` prouve ensuite la tightness du certificat : avec seulement les observables consommés, une paire OFF serrée et un zéro double ON sont simultanément extrémaux et ne peuvent être davantage séparés.

Leçon importée : pour H-P, rechercher une **capacité jointe finie** et prouver son cas d'égalité/barrière, plutôt qu'inventer une conservation locale fausse.

Sources externes auditées :

```text
anthropics/zeta-23-lean/README.md
anthropics/zeta-23-lean/AUDIT.md
anthropics/zeta-23-lean/formalization.yaml
anthropics/zeta-23-lean/comparator/README.md
anthropics/zeta-23-lean/Zeta23/LinAlg/RankTrace.lean
anthropics/zeta-23-lean/Zeta23/ZeroSide/TightMult.lean
uploaded: E2-and-E2-pairs.pdf
uploaded: zeta-transcript-explanation.pdf
```

---

# Suite expérimentale immédiate

1. **Q1-CAPACITY** — chercher sur chaque vrai retour `A→B→A` un observable fini de valeur dont le coût OFF est monotone en `|d|` et dont une borne peut être reconstruite depuis le bloc premier seul.
2. **Q2-EDGE-COST** — tester des fonctions de coût attachées à `distinct-member + zero-progression` et vérifier si elles ont un analogue prime-side strictement positif sans égalité de rang.
3. **Q3-REPLICATION** — augmenter fortement le holdout, geler toute normalisation avant mesure, comparer aux contrôles permutés/matched-density, puis chercher une définition arithmétique des seuils ou une classification sans seuil.
4. **Q4-RETURN-COMPOSITION** — tester si une arête zéro persistante peut traverser des compositions de tour/retour finies tout en satisfaisant les mêmes lois entrée/sortie que les vrais blocs premiers.
5. **H-P-BACKSOLVER** — construire des petits problèmes d'optimisation finis : quelles combinaisons d'observables déjà connues rendent l'ensemble des configurations OFF vide tout en gardant les contrôles ON ?
