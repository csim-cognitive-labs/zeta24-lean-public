# RH — TDD SÉMANTIQUE DU CERTIFICAT DE FERMETURE

**Date : 2026-08-23**  
**Statut : conception mathématique uniquement — aucune implémentation Lean autorisée avant preuve sur papier**

## 1. But

Le TDD historique 32/33 a correctement isolé un détecteur terminal mais n'a pas produit son producteur indépendant. Le nouveau TDD ne doit donc pas contenir `orientedFidelity`, `d=0`, `W=0`, unitarité ou une égalité de branches comme champ.

Il doit matérialiser la structure minimale d'une vraie contradiction : **un même observable calculé par deux sources indépendantes qui deviennent incompatibles sous `hoff`.**

## 2. Objet de fermeture

Nom conceptuel :

```text
PrimeSpectralAdmissibilityCertificate
```

Données :

1. `P` — l'histoire première réelle et son canal atomique exact;
2. `rho` — un vrai zéro non trivial;
3. `rho*` — son vrai miroir à même hauteur;
4. `gamma` — la hauteur commune;
5. `M` — la grammaire première canonique;
6. une fibre spectrale exacte à hauteur `gamma`;
7. un observable `Q_gamma` défini **une seule fois** et accessible depuis deux descriptions indépendantes.

Aucune de ces données n'impose la ligne critique.

## 3. Choix primaire de l'observable : fonctionnelle radiale grammaticale E041/E042

Pour la fibre à hauteur `gamma`, écrire

```text
A_gamma(u) = sum_{rho_j : Im rho_j = gamma} m_j exp((Re rho_j - 1/2) u)
M_gamma = A_gamma(0)
E_gamma(p) = A_gamma(log p) - M_gamma.
```

Par réflexion :

```text
A_gamma(u)
 = M_critical + sum_{delta>0} 2 m_delta cosh(delta u).
```

Donc :

```text
fiber vertical -> E_gamma(p)=0
fiber OFF      -> E_gamma(p)>0 and strictly increasing for p>1.
```

Avec l'état premier `b_n in {-1,+1}` et

```text
w_n = (b_(n+1)-b_n)/2 in {-1,0,+1},
```

définir :

```text
F_gamma(n,K) = sum_{k<K} w_(n+k) E_gamma(p_(n+k+1))
S_gamma(N)   = sum_{n<N} w_n E_gamma(p_(n+1)).
```

Les signes des changements non nuls alternent automatiquement.

La moitié OFF de la contradiction recherchée est :

```text
OFF + block contains a change -> F_gamma(n,K) != 0
OFF + cofinal prime changes    -> S_gamma(N) is unbounded.
```

Cette moitié est le candidat historiquement le plus fort parce qu'elle interdit la cancellation interne du défaut radial.

## 4. Seconde lecture obligatoire : prime-side indépendante

Le certificat n'est habité que si l'on construit un objet `PrimeFiberObservable(P,gamma)` **sans utiliser `Re rho` ni supposer RH**, et que l'on démontre deux propriétés.

### P-A — identification exacte

```text
PrimeFiberObservable(P,gamma,u) = A_gamma(u)
```

ou une identification exacte suffisamment forte pour donner le même `F_gamma/S_gamma`.

La source envisagée est le canal atomique dés-lissé de Perron. E040 identifie déjà le canal atomique global; l'extraction exacte d'une fibre individuelle reste à démontrer.

### P-B — admissibilité prime-side

Depuis l'histoire première seule, démontrer une loi sur le même observable qui soit incompatible avec OFF, par exemple une des formes :

```text
BOUND:   S_gamma is bounded
ZERO:    F_gamma(first-return block) = 0
SIGN:    F_gamma lies in a region disjoint from the OFF sign
METRIC:  a prime-defined positive form forces zero radial excess
```

La loi retenue devra avoir une formulation prime-side indépendante et une preuve ne consommant ni `rho.re=1/2` ni une reformulation équivalente.

## 5. Contradiction TDD

Une fois P-A et P-B prouvées :

### Variante globale

```text
hoff
 -> fiber has horizontal extension
 -> S_gamma unbounded                  [zero-side radial theorem]

actual prime history
 -> same S_gamma bounded               [P-A + P-B]

 -> False.
```

### Variante premier retour

```text
hoff
 -> F_gamma(first return) != 0         [strict radial increase + opposite endpoint weights]

actual prime history
 -> same F_gamma(first return) = 0     [P-A + independent prime admissibility]

 -> False.
```

Cette architecture produit réellement la contradiction sans que la conclusion soit un champ de l'objet.

## 6. Statut des propriétés

| Propriété | Statut |
|---|---|
| vrai zéro + vrai miroir | acquis |
| même hauteur/multiplicité | acquis |
| prime grammar réelle | acquis |
| alternance des changements | acquise |
| changements cofinaux | acquis dans l'historique |
| formule radiale `A_gamma` | algébrique / expérimentale forte; à reconstruire entièrement sur papier |
| OFF -> excès radial strict | algébrique |
| OFF -> bloc E041 non nul | candidat de preuve papier prioritaire |
| OFF -> S_N non borné | candidat de preuve papier prioritaire |
| canal atomique prime-side E040 | identité globale exacte identifiée |
| extraction exacte d'une fibre depuis le canal atomique | NON PROUVÉE |
| admissibilité prime-side incompatible avec OFF | NON PROUVÉE |
| contradiction complète | NON PROUVÉE |

## 7. Pourquoi C9 devient secondaire

C9 possède une excellente provenance complexe mais ne donne actuellement même pas `hoff -> C9 != 0`. E041/E042 possèdent déjà une observable radialement positive/croissante pour laquelle la moitié OFF est beaucoup plus proche d'une preuve complète.

C9 reste utile si une loi carrier/prime-side finit par fournir un second calcul exact, mais il ne doit plus gouverner la recherche tant que cette loi n'est pas identifiée sur papier.

## 8. Autres architectures TDD auditées

### 8.1 Oriented fidelity / common holonomy

```text
H_rho = H_rho*
```

ferme immédiatement, mais cette égalité est déjà terminal-equivalente. Elle ne peut pas être le champ d'admissibilité.

### 8.2 Metric / unitarity

Faire de la matrice transportée une isométrie pour une métrique symétrique fixe force également `d=0`, mais la préservation de cette métrique est elle-même la propriété à démontrer. Sans construction prime-side indépendante de la métrique et de sa conservation, ce n'est qu'une reformulation terminale.

### 8.3 Meromorphic pole exclusion

`tdd_meromorphic` donne : criticalité OU pôle du canal premier à l'un des points réfléchis. Cela ne ferme pas parce que le canal log-dérivé premier est précisément autorisé à avoir les pôles correspondant aux zéros. Il faudrait un autre canal indépendamment holomorphe dans la région considérée.

### 8.4 Adjacent correlation

La route `AdjacentCorrelationPowerSaving` possède une formulation prime-side nonterminal-looking. Le projet ne possède que l'exposant `1`; le critère demande `theta<1`. Même si ce power-saving était démontré, il faut encore établir sur papier le chemin complet depuis la continuation connectée jusqu'à une contradiction terminale avant toute implémentation.

## 9. Gate anti-circularité du nouvel objet

Interdits comme propriétés primitives :

```text
rho.re = 1/2
d = 0
W = 0
N = N0
oriented fidelity
H_rho = H_rho*
normality / unitarity of the terminal operator
F_gamma = 0 if F_gamma=0 is already shown equivalent to verticality
S_gamma bounded if boundedness is inserted merely as an unexplained axiom
```

Une propriété forte est admissible uniquement si elle est **dérivée** d'une formulation indépendante de l'histoire première.

## 10. Programme sémantique immédiat

Aucun Lean.

1. reconstruire sur papier la preuve exacte E041 pour un premier retour minimal;
2. reconstruire sur papier E042 et vérifier chaque quantificateur;
3. reconstruire E040 comme identité de distribution;
4. définir précisément ce que signifie « extraction de la fibre gamma » côté premier;
5. tester mathématiquement si cette extraction est unique et quelles bornes le canal premier impose réellement;
6. rechercher dans l'historique toute loi prime-side déjà prouvée pouvant servir de P-B;
7. si aucune n'existe, produire des hypothèses prime-side concrètes et les falsifier numériquement/symboliquement avant de les promouvoir;
8. ne reprendre Lean qu'après une déduction papier explicite `hoff -> False`.

## 11. Critère de succès avant Lean

```text
SEMANTIC_CLOSURE_READY = true
```

seulement lorsqu'on peut écrire sans ellipse :

```text
Theorem A: true zero + hoff -> Q has property A.
Theorem B: actual prime history -> the SAME Q has property B.
Theorem C: A and B are incompatible.
Therefore: hoff -> False.
```

avec preuves mathématiques complètes de A, B et C et audit d'indépendance de B.
