# Audit scientifique — Claude/Anthropic, « More than two thirds of the zeros… »

Date : 2026-08-22

## Statut

```text
SOURCE = ClaudePaperReiman.pdf, 17 pages, dated 2026-08-11
ACTIVE_STRATEGY_CHANGED = false
CURRENT_SEMANTIC_WORKSTREAM = S0-S15 SAME-OBJECT / SAME-EVENT
PAPER_STANDALONE_PROVES_RH = false
PAPER_STANDALONE_REFUTES_CURRENT_STRATEGY = false
NEW_RESERVE_RIGIDITY_FOUND = true
ACTIVE_PRIORITY_OF_NEW_RESERVE = false
```

Le papier est évalué comme source d'une nouvelle rigidité non terminale. Il ne remplace pas la stratégie sémantique courante et ne crée pas un nouveau verrou.

## 1. Résultat effectivement revendiqué par le papier

Le papier établit inconditionnellement des bornes asymptotiques de proportion : au moins `2/3-o(1)` des zéros non triviaux sont simples et sur la ligne critique et au moins `5/6-o(1)` sont distincts, avec de meilleures constantes pour une fenêtre de Montgomery–Taylor.

Il ne démontre pas que tous les zéros sont sur la ligne critique.

## 2. Mécanisme mathématique nouveau pour notre corpus

La nouveauté pertinente n'est pas la borne `2/3`. C'est la conversion d'une paire fonctionnelle hors ligne en information d'inertie d'une compression hermitienne finie de la forme de Weil.

Schématiquement, pour une paire

```text
rho , 1-conj(rho)
```

le vecteur spectral associé s'écrit `v=a+i b`, et la contribution de la paire à la matrice réelle symétrique est de la forme

```text
2 m (a a^T - b b^T),
```

c'est-à-dire le pull-back d'un bloc de signature `(1,1)` équivalent à

```text
m * diag(1,-1).
```

Ainsi les paires hors ligne ne sont pas traitées en supposant une positivité globale de Weil. Leur indéfinitude est conservée et contrôlée par l'indice positif/négatif, via la loi d'inertie de Sylvester.

Cette distinction est essentielle par rapport à nos anciens essais de positivité :

```text
GLOBAL_WEIL_POSITIVITY_AS_PREMISE = RH-equivalent / toujours interdite
FINITE_WEIL_INDEFINITE_COMPRESSION + INERTIA = unconditional / nonterminal
```

Le papier ajoute ensuite une inégalité rang–trace–inertie et une évaluation inconditionnelle du second moment côté premiers.

## 3. Pourquoi le mécanisme du papier seul ne ferme pas RH

Le papier établit lui-même ses limites :

1. ses résultats sont des bornes inférieures de proportion ;
2. les inputs utilisés sont insensibles à `o(N)` zéros hors ligne ;
3. des fonctions analogues où RH est fausse satisfont les mêmes types d'inputs globaux ;
4. à partir de la seule trace, de la norme de Hilbert–Schmidt et de la structure de blocs, les inégalités sont sharp ;
5. même l'extension conditionnelle aux moments supérieurs est présentée comme pouvant certifier 100 % de zéros simples sur la ligne sans atteindre RH elle-même.

Verdict de portée :

```text
PAPER_TRACE_HS_INERTIA_ONLY -> RH = REFUTED_BY_PAPER_SCOPE
```

Cela ne constitue PAS une réfutation de notre stratégie courante, parce que S0-S14 contient beaucoup plus d'information que cette classe de certificats : identité du membre, miroir exact, fibre ordonnée, H3/H11, défaut AV cofinal, premier retour, deux bords opposés, Perron/carrier, Tour, capture complète, M^Z=M, membre right-half identifié et lift entier same-object.

## 4. Correspondances avec notre corpus

### 4.1 Couple miroir

Le couple fonctionnel du papier est exactement de la même nature mathématique que notre `reflectConjZero` :

```text
rho -> 1-conj(rho),
same height,
same multiplicity,
left/right exchange.
```

La nouvelle information n'est donc pas un nouveau partenaire mais une nouvelle représentation de ce même partenaire : une signature hermitienne finie.

### 4.2 Compteurs N, N0, W

Notre identité exacte

```text
N(T) = N0(T) + 2 W(T)
```

est compatible avec les comptages du papier. Attention cependant :

```text
W(T) = multiplicity-weighted right-half pair count
n_+(Q) / n_-(Q) = inertia dimension of finite compression
```

Ces quantités ne doivent PAS être identifiées sans théorème supplémentaire. L'inertie compte des directions/dimensions et peut perdre la multiplicité ou subir des dépendances linéaires après pull-back.

### 4.3 Côté premiers

Le papier fournit un canal prime-side différent de notre grammaire : une évaluation de trace / second moment de la compression issue de la formule explicite et de sommes de von Mangoldt.

Il ne fournit pas directement une loi sur notre bloc grammatical `[start,finish)`. Il fournit néanmoins un budget spectral global inconditionnel auquel une future localisation same-event pourrait être comparée.

## 5. Comparaison avec les anciennes routes de positivité du dépôt

Les anciens audits du projet avaient correctement rejeté comme prémisse :

```text
W(g*g~) >= 0 pour toute fonction test
```

car la positivité globale de Weil est équivalente à RH.

Le nouveau papier n'utilise pas cette hypothèse. Au contraire, il conserve les blocs négatifs des paires hors ligne et exploite leur inertie.

Par conséquent :

```text
OLD_GLOBAL_WEIL_POSITIVITY_ROUTE = NOT_REOPENED_AS_PREMISE
NEW_FINITE_WEIL_INERTIA_ROUTE = GENUINELY_DISTINCT
```

De même, l'échec historique d'une matrice de défaut de scale-four PSD ne réfute pas cette route : la nouvelle matrice est volontairement indéfinie hors ligne et l'information utile est précisément sa signature.

## 6. Nouvelles pistes de réserve

### PAPER-WEIL-INERTIA-SAME-EVENT

```text
STATUS = RESERVE_NON_REFUTED
ACTIVE_PRIORITY = false
NEW_PREMISE = none
```

Objectif éventuel : réaliser, pour le même `FullyAlignedSameEventContext`, une compression finie de Weil qui conserve explicitement l'identité de `rho/rho*`, puis prouver que la contribution de CETTE paire possède une direction positive et une direction négative avant/après pull-back selon les hypothèses de non-dégénérescence réellement disponibles.

Valeur : fournir une nouvelle coordonnée nonterminale du même défaut hors ligne, indépendante du readout radial `d` et du compteur `W`.

Danger : le pull-back peut réduire l'indice. Le papier ne prouve qu'une borne d'indice, pas qu'une paire arbitraire produit toujours une direction globalement détectable après compression.

### PAPER-LOCALIZED-INERTIA-PRIME-BUDGET

```text
STATUS = RESERVE_NON_REFUTED
ACTIVE_PRIORITY = false
NEW_PREMISE = none
```

Objectif éventuel : utiliser nos rigidités supplémentaires — paire identifiée, défaut AV cofinal, premier retour, H3/H11, Perron/carrier et Tour — pour obtenir une localisation ou un lower bound pair-spécifique dans une compression de type Weil, puis le confronter à l'évaluation prime-side trace/HS du papier.

C'est une route enrichie qui n'est ni prouvée ni réfutée par le papier. Elle se situe précisément hors de la classe « bandwidth-one first-two-moments only » pour laquelle le papier démontre un plafond.

## 7. Pistes que le papier ne justifie PAS d'ajouter

```text
FULL_WEIL_POSITIVITY_AS_PREMISE = FORBIDDEN
PAIR_CORRELATION_SUPPORT_GT_1 = CONDITIONAL / NOT ADDED AS PREMISE
HARDY_LITTLEWOOD_HIGHER_MOMENTS = CONDITIONAL / NOT ADDED AS PREMISE
100_PERCENT_ON_LINE -> RH = false as a logical shortcut when multiplicities/exceptional sparse sets are uncontrolled
INERTIA_COUNT = W = NOT PROVED
```

## 8. Valeur pour la stratégie active S0-S15

Le papier apporte surtout un contrôle adversarial très utile : un mécanisme global de premier/second moment peut tolérer une paire hors ligne isolée. Notre S15 doit donc absolument consommer les informations qui distinguent un **membre identifié** d'une densité globale : AV, H3/H11, premier retour, carrier et Tour.

Il renforce ainsi la justification de notre choix méthodologique actuel : ne pas perdre l'identité de `rho/rho*` dans une projection collective avant la contradiction.

Il ne fournit cependant aucune contradiction immédiate avec :

```text
W(T) >= 1,
lift_total-lift_line >= 2,
D_right(T) > 0.
```

## 9. Verdict

```text
PAPER_VALID_SCIENTIFIC_INPUT = YES, under its stated theorem scope
PAPER_PROVES_RH = NO
PAPER_REFUTES_CURRENT_S0_S14 = NO
PAPER_DIRECTLY_CLOSES_CURRENT_S15 = NO
PAPER_ADDS_NEW_NONTERMINAL_RIGIDITY = YES: finite Weil inertia of off-line mirror pairs
NEW_RESERVE_ROUTES_ADDED = 2
ACTIVE_WORKSTREAM_CHANGED = NO
NEXT_ACTIVE_WORK = continue S15 composition of current S0-S14 corpus
```

La route courante reste prioritaire jusqu'à `hoff -> False` ou réfutation scientifique exacte de son type complet.