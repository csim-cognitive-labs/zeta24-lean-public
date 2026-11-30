# Audit corrigé : stabilité grammaticale et limites causales

Date : 23 octobre 2026. Référence : `main` après `bbc5d68b`.

Ce document corrige les conclusions trop larges qui pourraient être tirées des
résultats G1–G3. Les identités arithmétiques démontrées sont conservées ; les
interprétations « la grammaire sélectionne β » ou « la grammaire ferme le reste
commun » sont retirées tant qu'aucun raccord indépendant ne les prouve.

## Résultat nouveau compilé

`experiments/TDD_GrammarPotentialStability.lean` formalise le critère exact du
canal à deux états. Pour une récompense `f` sur les quatre arêtes, il existe un
potentiel `V` tel que `f s t = V s − V t` exactement si les trois contraintes
suivantes sont satisfaites : les deux boucles diagonales ont une valeur nulle et
les deux orientations du cycle croisé ont une somme nulle.

Dans ce cas, toute somme le long d'un mot d'états se réduit aux deux extrémités.
Le cas `orientationEdge` est une différence de potentiel explicite et donne,
pour toute longueur et tout mot abstrait, un déséquilibre absolu au plus égal à
un. Les déclarations compilent avec seulement `propext`, `Classical.choice` et
`Quot.sound`; aucun `sorryAx` n'est utilisé.

Cela établit une root cause réelle, mais sectorielle : la stabilité du canal
orienté vient du caractère cobord de la récompense. Elle ne contrôle pas les
récompenses qui ne sont pas des différences de potentiel.

## Décomposition des degrés de liberté

Pour les premiers authentiques, l'écart possède la décomposition exacte déjà
présente dans `PrimeTransitionDecomposition.lean` :

```text
g = 6 k + 3 a² + a.
```

Le terme `a` est le canal orienté et se télescope. Le terme `a²` compte les
changements et peut s'accumuler. Le terme `k` porte les multiples de six et reste
libre sous les seules contraintes modulo six. Les poids logarithmiques et le
canal commun du reste ajoutent encore une information qui n'est pas une
différence de potentiel sur le graphe des deux états.

La conclusion correcte est donc :

```text
stabilité orientée exacte
  + variation des poids
  -> contrôle sectoriel G1–G3
```

Elle ne devient pas automatiquement :

```text
stabilité orientée -> stabilité de la masse commune -> β = 1/2.
```

Le dépôt contient explicitement `transitions_no_constraint_beyond_telescoping`,
qui confirme que les transitions seules n'imposent aucune contrainte
supplémentaire aux paramètres spectraux au-delà du télescopage. Ce résultat doit
être pris comme un contrôle de non-circularité contre toute fermeture abusive.

## G1–G3 : portée exacte

Complément du 24 octobre : [CONSECUTIVITY_WEIGHT_VARIATION_REFINEMENT_20261024.md](CONSECUTIVITY_WEIGHT_VARIATION_REFINEMENT_20261024.md) affine sur papier les constantes de G2–G3. La formule symétrique de sommation par parties, combinée à la variation exacte d'un poids non négatif unimodal, donne une borne par un seul maximum, sans condition de retour. L'identité et la borne sous hypothèse de variation sont maintenant compilées dans `TDD_GrammarWeightedG4.lean`; l'unimodalité d'un poids particulier reste une instanciation séparée. Cette amélioration G4 ne modifie pas l'exposant et ne borne pas le canal commun.

La sommation par parties pondérée est une majoration par variation totale. Elle
est utile lorsque le poids est connu indépendamment et que sa variation peut
être bornée. Pour `w_P(p)=log(p)(P−p)`, l'unimodalité donne une variation
totale contrôlée par deux maxima et les bornes G2–G3 annoncées dans le plan.

Cette information concerne la différence orientée entre transitions croisées.
Elle ne donne ni une borne équivalente sur la somme des quatre secteurs, ni une
annulation du terme commun centré `primeMass(N)−N²/2`. La promotion de G1–G3 en
borne critique du reste est donc annulée dans l'interprétation, pas dans les
preuves sectorielles.

## Test du potentiel enrichi

La cible suivante est légitime : chercher une quantité arithmétique `Q` et une
décomposition exacte d'un incrément `E_n` sous la forme

```text
E_n = V(s_n,Q_n) − V(s_(n+1),Q_(n+1)) + R_n.
```

Pour produire un gain causal, il faut démontrer séparément une borne sur les
valeurs terminales de `V` et une propriété non tautologique de `R_n`. Définir
`R_n` par différence ne constitue pas une preuve. Les identités de diviseurs,
les puissances premières et les aires de blocs restent les sources autorisées
pour chercher cette information.

Le contre-modèle déjà conservé dans `ASTRA_LUNA_CAUSAL_EXECUTION_RESULTS.md`
montre que l'alternance parfaite peut coexister avec une dérive quadratique du
canal commun dans un système abstrait. Il ne réfute pas une propriété des
premiers authentiques ; il réfute seulement la suffisance des contraintes
modulo six et du télescopage orienté.

## Conséquence spectrale

La nouvelle formalisation ne prouve pas `J_E = 0 → J_L = 0`, ne choisit pas la
phase absolue, ne fixe pas la hauteur suivante et ne donne aucune nouvelle
borne de `remainderExponent`. Le support et les coefficients à représentation
complète fixée restent rigides par `TDD_AstraPrimeWeights`, mais cette rigidité
ne sélectionne pas la partie réelle du zéro.

Le verrou de `DemonstrationChain.lean` reste donc ouvert. Toute affirmation
antérieure présentant l'alternance comme une cause spectrale complète doit être
lue comme retirée. La formulation actuellement justifiée est la suivante :

```text
Les premiers fournissent un canal orienté cobord, stable sur tout préfixe.
Le canal commun et le transport spectral demandent encore un couplage
arithmétique démontré indépendamment.
```

## Obligations restantes

1. Démontrer une contrainte nouvelle sur le canal commun à partir de `Λ`, des
   identités de diviseurs et des masses centrées.
2. Transporter cette contrainte vers une liberté spectrale précise, sans utiliser
   une équivalence avec RH.
3. Ou démontrer une loi indépendante de phase et de raccord qui force la
   conservation de `J=0`.
4. Recompiler la chaîne terminale sans `sorryAx` avant toute conclusion RH.

Aucune fermeture de RH n'est obtenue par ce correctif.
