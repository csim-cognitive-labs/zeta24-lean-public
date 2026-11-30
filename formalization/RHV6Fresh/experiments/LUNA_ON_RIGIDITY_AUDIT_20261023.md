# Audit Luna — rigidité ON et transport de phase

Date de vérification : 23 octobre 2026. Commit de départ : `ec1830b0`.

Ce document complète le plan directeur. Il ne retire aucune piste antérieure. La source de vérité est le code Lean compilé sur le commit vérifié ; les formulations historiques de `CLAUDE.md` et les anciens rapports restent des archives.

## Résultat nouveau effectivement démontré

Le fichier `TDD_ONPhaseTransport.lean` formalise, pour une hauteur positive `T` et une partie réelle positive `β`, les coordonnées

- `u = arctan(T / β) / T` ;
- `v = π / T` ;
- la courbe critique `F(v) = (v / π) arctan(2π / v)` ;
- le défaut `D = u − F(v)` ;
- le défaut normalisé `J = T²D`.

Les théorèmes compilés sont :

| Théorème | Hypothèses | Ce qu’il établit | Ce qu’il ne fournit pas |
|---|---|---|---|
| `heightStep_pos` | `0 < T` | `π/T > 0` | aucune sélection de `β` |
| `onDefect_eq_substituted` | `0 < T` | réduction exacte de `D` à la différence d’arctangentes divisée par `T` | aucune contrainte arithmétique |
| `onDefect_eq_zero_iff` | `0 < T`, `0 < β` | `D = 0` si et seulement si `β = 1/2` | aucune propagation entre deux passages |
| `onDefect_transport_sub` | aucune | télescopage exact de la variation du défaut | aucune annulation de cette variation |
| `normalizedDefect_eq` | `0 < T` | formule exacte de `J` | aucune borne critique sur le reste |
| `phase_span_independent_of_beta` | identité syntaxique | une portée `T/π · log(q/p)` ne contient aucun paramètre `β` | ne démontre pas que des Tours authentiques partagent cette portée |

La courbe ON corrigée est bien

`F(v) = (v/π) arctan(2π/v)`.

La variante `arctan(π/(2v))` correspond à `β = 2`, et non à `β = 1/2`. Cette correction est maintenant protégée par la preuve de `onDefect_eq_zero_iff`.

## Cartographie des théorèmes existants

| Théorème ou module | Hypothèses effectives | Invariant transporté | Information sur `β` | Degré de liberté restant |
|---|---|---|---|---|
| `passage_span_eq_log_occurrences` (`TwoClocks`) | passage authentique, deux hauteurs positives | portée au rang source = `T/π` fois le logarithme du rapport d’occurrences | aucune phase absolue | phase `u`, et magnitude exacte des passages futurs |
| `energyRatio_eq` (`SuccessionInvariants`) | `q > 0` | rapport exact des normes des termes individuels | expose `q^(βL−βE)` | aucune loi première ne force encore ce facteur à être constant |
| `energyRatio_const_iff` | constance du rapport pour tous `q > 0` | défaut de dilatation nul | équivalent à `βE = βL` | il manque l’hypothèse arithmétique qui fournit cette constance |
| `passage_trichotomy_ABC` | passage authentique | ordre hauteur/rayon | classe les mouvements | n’exclut pas le cas mixte |
| `prime_raccord_has_unique_tower_cell` | membre authentique, `q > 0` | existence d’une cellule contenant `q` | aucune | une cellule par Tour n’est pas une Tour unique |
| `every_real_in_unique_cell` | `T > 0`, `q > 0` | unicité de l’indice de cellule pour une Tour fixée | aucune | ne sélectionne pas la Tour ni sa phase |
| `inversion_height`, `inversion_radial` | contacts propres d’une même Tour | reconstruction de ses propres paramètres | reconstruit `T, β` depuis les contacts | les contacts ne sont pas encore produits indépendamment par les premiers |
| `compensation_closure_verdict` | véritable zéro OFF | défaut spectral non effaçable et exposant supercritique | conséquence conditionnelle sous OFF | ne fournit pas la borne critique indépendante |
| `Mod6Rigidity` et transitions | premiers `> 3` | états modulo 6, classes d’écarts, alternance des changements | aucune | les tailles `k_n`, les masses communes et la phase restent libres |

## Réduction exacte du verrou

Le problème de rigidité locale est désormais réduit à une seule obligation : pour chaque passage authentique, démontrer une loi indépendante qui force

`D_L − D_E = 0`,

ou, de façon homogène, une inégalité du type `|J_L| ≤ A |J_E|` avec `A` fini et sans terme additif. Une identité de cycle, une cellule commune, une portée identique ou une compensation orientée ne suffisent pas à elles seules.

La décomposition modulo 6 conserve l’orientation signée, mais elle ne détermine pas la phase. Le raccord arithmétique disponible donne une portée ; il ne donne pas l’ordonnée absolue dans la cellule. L’information manquante est donc une loi authentique sur la position relative dans les cellules, ou une observable collective des premiers qui fixe cette phase sans injecter `β`.

## Contre-modèles à conserver

1. Deux paramètres positifs `β₁ ≠ β₂` à même `T` ont la même portée logarithmique pour un même rapport d’occurrences, mais des phases `u` différentes. Les équations de portée seules ne peuvent donc pas préserver ON.
2. Une conservation de cycle peut avoir des variations intermédiaires non nulles dont la somme est nulle. Elle ne donne pas une conservation passage par passage.
3. Une cellule unique pour chaque Tour existe pour tout `β` ; son existence ne sélectionne donc pas `β = 1/2`.
4. La compensation pondérée des transitions croisées contrôle un canal orienté, pas la masse commune ni le défaut spectral collectif.

Ces contre-modèles sont des tests de suffisance logique. Ils ne construisent pas de nouveaux zéros de zêta et ne contredisent pas les théorèmes authentiques.

## Boucles de raffinement à exécuter ensuite

### A — Positions relatives authentiques

Formaliser `η` depuis la cellule `(C_j, C_{j+1}]`, dériver les identités de raccord, puis inventorier les théorèmes qui comparent réellement deux lectures du même premier. Toute égalité d’`η` obtenue en réinjectant les paramètres du zéro sera classée circulaire.

### B — Observable collective de phase

Partir de `ψ`, du reste lissé exact et du complément spectral complet. Une localisation de pôles ou une somme finie de zéros ne sera acceptée que si le complément et les corrections sont contrôlés. La cible doit être une phase déterminée depuis les événements premiers seuls.

### C — Couplage avec les excursions

Conserver la décomposition `g = 6k + 3a² + a`, les défauts de masse, les aires exactes et les identités de diviseurs. Chercher une équation de transport du terme commun, pas une nouvelle différence qui reste aveugle à la masse commune.

### D — Passage vers le reste

Si A–C produisent une borne uniforme, seulement alors la transporter vers `remainderExponent`. Tant que la borne critique ou une domination universelle intervient, le résultat sera classé conditionnel ou circulaire.

## Vérification effectuée

Les commandes suivantes ont réussi sur le commit courant :

```text
lake env lean experiments/TDD_ONPhaseTransport.lean
lake env lean RHV6Fresh/Terminal/TangentialInversion.lean
lake env lean RHV6Fresh/Terminal/TwoClocks.lean
```

Les `#print axioms` de la nouvelle TDD ne signalent que `propext`, `Classical.choice` et `Quot.sound`. Aucun `sorryAx`, `sorry`, `admit` ou axiome ajouté n’est utilisé.

Le build global a été exécuté après cette modification et échoue au verrou historique :

```text
RHV6Fresh/Terminal/DemonstrationChain.lean:854:39
unsolved goals
authentic_engaged_cascade_forbids_insertion
```

La nouvelle TDD ne crée pas cette erreur. La sortie du build rappelle aussi que `riemannHypothesis_terminal` et `mirror_domination_premise_iff_riemannHypothesis` dépendent de `sorryAx` dans la chaîne historique ; ils ne sont donc pas des preuves certifiées de fermeture. Le verrou historique reste séparé et n’est pas masqué par cette TDD.

## Verdict

Le texte soumis apporte une réduction substantielle : il identifie la phase absolue comme le degré de liberté manquant et fournit une cible de conservation exacte. Il ne fournit pas encore la loi arithmétique qui annule la variation du défaut. La suite prioritaire est donc une recherche de couplage authentique sur la position de cellule et le canal commun, avec les excursions et les masses conservées comme voie quantitative parallèle.
