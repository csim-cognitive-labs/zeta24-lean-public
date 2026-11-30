# Audit de preuve des refutations de la campagne unifiée

Date : 2026-08-27

## Règle appliquée

Une hypothèse n'est `REFUTED` que si son énoncé exact possède :

1. un contre-exemple exact/certifié ; ou
2. une contradiction mathématique démontrée ; ou
3. un no-go exact qui vise exactement le mécanisme revendiqué.

Un échec numérique non certifié, un changement de signe observé, l'échec d'un observable particulier, ou l'absence de theorem trouvé ne réfute pas une classe entière de mécanismes.

Cette règle est plus stricte que le classement automatique du round unifié et suit la doctrine `Aucun constat numérique n'est transformé en théorème` de `docs/RH_METHODOLOGIE_SCIENTIFIQUE.md`.

## Audit des dix fermetures négatives du round unifié

### H8 — changement de degré local au neuvième point

Le test numérique donne le même winding local sur les cas observés. Cela invalide la version observationnelle testée, mais le dossier unifié ne fournit pas ici une certification intervalle du winding du premier zéro non trivial.

Statut audit : `NUMERIC_COUNTEREVIDENCE_STRONG`, pas `REFUTED` sur la seule base de cette campagne.

La route reste scientifiquement faible : le degré local holomorphe d'un zéro simple ne dépend pas de sa position radiale.

### H23 — collapse total / énergie totale nulle

Énergie centrée du quartet : `4*(x^2+gamma^2)`. Pour un zéro non trivial, `gamma != 0` est déjà prouvé dans le dépôt.

Statut audit : `REFUTED_EXACT`.

### H24 — quotient miroir envoie tout OFF à l'origine

Le quotient miroir identifie `x` et `-x` par `y=x^2`. Si `x != 0`, alors `y>0`.

Statut audit : `REFUTED_EXACT`.

### H30 — signe global de la courbure radiale de `log|xi|`

Le round rapporte des changements de signe numériques. Sans arithmétique d'intervalles/certification, cela ne doit pas être promu en réfutation formelle.

Statut audit : `NUMERIC_COUNTEREVIDENCE_STRONG` pour la version simple à signe fixe. La classe plus large des rigidités radiales reste `OPEN`.

### H32 — Wronskien/Jacobien global

Le fait exact `J>0` à un zéro commun simple signifie une intersection transverse orientée ; il n'exclut pas l'intersection. Cette sous-idée est donc exactement réfutée.

Mais l'énoncé large « il existe peut-être un autre invariant Wronskien global » n'est pas réfuté par ce seul fait.

Statut audit : `SPECIFIC_CANDIDATE_REFUTED_EXACT`; famille générale `OPEN`.

### H34 — multiplicité + coût uniforme

Le coût radial particulier `4*x^2` n'a aucun minimum positif uniforme lorsque `x -> 0`. Cette version est exactement réfutée.

Cela ne réfute pas tout mécanisme de packing utilisant une autre quantité ou une séparation supplémentaire indépendamment prouvée.

Statut audit : `4X2_UNIFORM_COST_REFUTED_EXACT`; famille générale `OPEN`.

### H38 — signe du moment orbital réciproque carré

La campagne observe le même signe sur les contrôles testés, mais n'en fournit pas un no-go algébrique universel certifié.

Statut audit : `NUMERIC_COUNTEREVIDENCE`, pas `REFUTED` tant que la formule de signe universelle n'est pas dérivée.

### H26 — rigidité phase/amplitude après cancellation

Le dépôt prouve exactement la cancellation de phase commune et la croissance éventuelle du défaut de lignes miroir. Cette croissance, seule, ne contredit pas zerohood ; le pont terminal manque.

Donc le statement « cette monotonie seule exclut un OFF » est fermé négativement. Mais la structure miroir n'est pas réfutée comme ingrédient d'une autre identité zêta-spécifique.

Statut audit : `STANDALONE_IMPLICATION_CLOSED_NEGATIVE`; structure miroir conservée.

### H27 — transport énergie miroir vers A/G

Le round conclut `CLOSED_NEGATIVE` parce qu'aucun lien exact n'a été identifié. Ceci n'est pas une réfutation scientifique.

Le seul pont explicitement testé et faux (`G=0 => reflectedResidueDifference=0`) reste rejeté. Les liens plus faibles (dérivée, moyenne, transformée intégrale, borne) n'ont pas été exhaustivement exclus.

Statut audit : `OPEN`; un sous-pont particulier est `REFUTED`.

### H31 — courbure des courbes A/G

Les changements de signe numériques excluent seulement une loi naïve de courbure de signe fixe. Ils ne réfutent pas toute invariant géométrique différentiel.

Statut audit : `SIMPLE_SIGN_LAW_NUMERICALLY_DISFAVORED`; famille générale `OPEN`.

## Verdict

Les seules réfutations exactes conservées sans réserve dans ce groupe sont :

- H23 ;
- H24 ;
- le candidat précis `J>0 interdit une intersection` de H32 ;
- le coût uniforme précis `4*x^2` de H34 ;
- l'implication autonome de H26.

H27 doit être rouvert. H30/H31/H38 ne doivent pas être déclarés réfutés universellement à partir des seules données numériques actuelles.

Aucune de ces corrections ne prouve RH.

`RIEMANN_HYPOTHESIS_PROVED = false`
