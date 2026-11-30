# Mission Luna — composition causale de toutes les contraintes vers la clôture de RH

Travaille sur `main` dans `/opt/zeta24-lean`, projet actif `formalization/RHV6Fresh`. L'objectif est un terme Lean inconditionnel de type `RiemannHypothesis`. Poursuis l'implémentation et les expériences nécessaires ; ne te limite pas à produire un nouveau plan.

## Directive de l'auteur

Nous n'abandonnons aucun acquis. Toutes les stabilités de la grammaire et toutes les rigidités connues doivent rester dans le système conjoint de contraintes : rangs et succession authentique, occurrences et minima attendus, classes et magnitudes, alternance, séjours et occupations, canaux pondérés et caractère, G4 et Abel, contacts et miroir, enroulement, cascade, ancre, fibres et comptage, bande sans zéro, reconstruction exacte, contributions imposées, interactions et complément infini.

Ne rejette pas une contrainte parce qu'elle ne ferme rien isolément. Cherche les conséquences de leur COMPOSITION. Une contrainte importée ou ajoutée par `have` mais jamais consommée n'est pas une étape vers la contradiction. Chaque flèche doit être une implication démontrée, avec les mêmes objets et ses hypothèses déchargées. La progression des hauteurs ne doit pas être posée comme cause de la stabilité radiale.

## Lire avant d'agir

1. Le README racine intégral, `CLAUDE.md`, les README de `formalization/` et `RHV6Fresh/`, et les trois maîtres `RHV6final_STRATEGIE_{SEMANTIQUE,MATHEMATIQUE,LEAN}.md`.
2. `formalization/RHV6Fresh/experiments/PLAN_LUNA_CELLULES_GEMINI_20261026.md`.
3. `formalization/RHV6Fresh/experiments/constraint_correlation_20261026/MODELE.md`, `SUMMARY.md`, `composition_checks.json`, `scope.json` et `new_theorems_axioms.json`.
4. `RHV6Fresh/Terminal/ConstraintCorrelation.lean` et les signatures exactes des théorèmes qu'il utilise.

Le catalogue et le graphe complets sont `catalogue.tsv.gz` et `edges.tsv.gz` dans ce même dossier d'audit. Ils distinguent les dépendances de type des dépendances de corps de preuve/définition. Les noms doivent être identifiés par `(module, nom)` : `windowProjection` et `windowProjection_finset_sum` existent dans deux modules distincts. L'export a séparé ces environnements ; ne les fusionne pas silencieusement et traite toute collision d'intégration par une correction de namespace qui préserve les énoncés.

## État vérifié

Huit théorèmes nouveaux sont compilés et importés par `RHV6Fresh.lean` :

- `dwell_character_variation` ;
- `prime_orientation_mass_bound` ;
- `prime_dwell_character_mass_bound` ;
- `passage_magnitude_radial_ledger` ;
- `occurrence_expected_cells_separated` ;
- `cell_separation_with_exact_synchronization` ;
- `chain_states_match` ;
- `spectral_dwell_character_variation`.

Ils utilisent uniquement les axiomes standard. Leurs dépendances annoncées ont été vérifiées dans leurs termes de preuve. La composition des séjours, du caractère et de G4 donne, pour les mêmes états et poids `w_i = log(p_i)(X-p_i)` :

`|(G11-G55) - Σ σ_i w_i| = |G15-G51| ≤ X log X`.

Elle ne borne pas à elle seule le canal de caractère. La version spectrale utilise les vraies contributions lissées et conserve leur variation dans la conclusion : les poids G4 et les poids spectraux ne sont pas interchangeables. L'interprétation en classes premières 1 et 5 exige des premiers supérieurs à 3.

Dernier build vérifié : `lake build RHV6Fresh`, EXIT=1, une erreur `Terminal/DemonstrationChain.lean:856:39`, but `False` dans `authentic_engaged_cascade_forbids_insertion`. Le terme terminal dépend encore de `sorryAx` à cause de ce but ouvert. Les huit compositions ne sont pas encore consommées par une clôture terminale. Vérifie l'état courant avant de travailler et utilise la nouvelle localisation si elle a changé.

## Cible finale conservée

Dériver, dans le contexte de la première rupture authentique, les deux inégalités

`P ≤ C⁺` et `C⁺ < P`,

sur la MÊME cellule, le MÊME ancrage, le MÊME événement premier et la MÊME orientation. Les deux branches doivent venir de contraintes prouvées ; ne suppose aucune des obligations décisives sous un nouveau nom.

La sélection de Gemini organise la comparaison : elle ne remplace ni la grammaire ni la reconstruction spectrale.

## Travail à réaliser

1. Fixe une chaîne authentique et une table commune des variables : membres, rangs, premiers, états, écarts, poids, phases, contacts, ancrages et orientations. Transporte les contraintes par les égalités Lean de cette table. Distingue le passage entrant dans la première rupture du passage sortant gelé ; ne confonds pas le miroir et le successeur sans preuve de consécutivité.

2. Complète la géométrie utile en réutilisant les résultats existants. `pivotCoordinate_mirror_mem` fournit déjà même indice ou indice suivant ; `coordinate_lt_of_gap_ge_pi` sépare déjà les cellules. Gemini utilise `floor(x)` et `[C⁻,C⁺[`, alors que le pivot authentique utilise `ceil(x)-1` et `]C⁻,C⁺]`. Ils diffèrent lorsque `x` est entier. Prouve le raccord aux frontières.

3. Corrige et formalise les seuils. Avec le plancher, `C⁺≤S exp(π/T)` et `S exp(π/T)≤P` ne donnent que `C⁺≤P`. Pour la stricte inégalité, il faut une marge stricte ou exclure la frontière. Avec le pivot, `C⁺<S exp(π/T)`. Exploite aussi le critère exact `log(P/S)>d·π/T`, où `d=ceil(x)-x` pour le pivot, plutôt que d'exiger systématiquement un écart supérieur à une cellule entière.

4. Compose les contraintes grammaticales, radiales et spectrales pour produire le certificat premier indépendant. Consomme les huit lemmes nouveaux et les rigidités antérieures qui alimentent réellement les étapes intermédiaires. Conserve le canal de caractère, les termes radiaux, les interactions et le complément infini. Ne transforme ni une identité ni une caractérisation équivalente à ON/RH en borne indépendante.

5. Dérive l'obligation de lecture sur la cellule du certificat. Si `S=occurrence(a)` et `P=expectedMinimumPrime(a)`, la cellule sélectionnée sur `S` peut différer de celle portée sur `P` ; le lemme de séparation le démontre. L'atteinte de `P` dans sa propre cellule ne prouve pas son atteinte dans celle de `S`. Si tu choisis `S=P`, la cellule contient déjà `P` : ce choix ne produit pas un déficit. Résous ce raccord depuis les propriétés authentiques, sans changement d'ancrage après coup.

6. Examine ensemble les deux configurations miroir et toutes les contraintes disponibles. Un ordre de contacts ne prouve pas qu'un premier est franchi. Certifie les événements avec leurs rangs et leur primalité ; une charge de von Mangoldt peut provenir d'une puissance première. Ne transpose pas une borne finie à la somme infinie sans preuve sur la queue.

7. Utilise des expériences ciblées pour éprouver les implications manquantes, en partant des scripts et données déjà présents. Fixe les ancrages et événements avant les comparaisons, publie aussi les échecs et traite les frontières exactement. Les paramètres OFF synthétiques ne sont pas des zéros authentiques. Une contrainte isolée non discriminante ne prouve pas la compatibilité de toutes les contraintes avec une rupture authentique.

8. Intègre les implications réellement démontrées dans la chaîne unique, jusqu'à la contradiction si tu peux la dériver. Ne ferme pas artificiellement le build par une nouvelle prémisse, un axiome ou une modification affaiblissant la cible. Si le raccord reste ouvert, laisse son but exact visible et indique les causes déjà consommées et la proposition précise encore à démontrer.

## Validation et livraison

- Aucun `sorry`, `admit`, nouvel axiome ou dépendance circulaire à la conclusion.
- Un seul build terminal : `lake build RHV6Fresh` ; contrôler aussi les axiomes des nouveaux lemmes.
- RH est close uniquement avec un terme inconditionnel, un build réussi et `#print axioms riemannHypothesis_terminal` limité à `propext`, `Classical.choice`, `Quot.sound`.
- Mettre à jour le modèle de dépendances, les contrôles de composition et le statut avec les résultats effectivement obtenus.
- Livrer les modifications, les preuves compilées, les expériences reproductibles, les hypothèses restant ouvertes et l'erreur réelle éventuelle. Le nombre de faits ajoutés au contexte n'est pas une mesure de clôture.

Commence maintenant par le build courant et le raccord sur les mêmes objets. Poursuis la recherche et l'implémentation avec l'ensemble des acquis ; ne remplace pas cette mission par un nouvel inventaire général.
