# E359 : sept classes composées, huit chemins d'états — audit de provenance

Audit du 24 octobre 2026, base `a56c7aa1`. Lecture du code et des données déjà publiées ; aucune génération de premiers, fenêtre expérimentale ni nouvelle campagne. Les déductions universelles ci-dessous sont sur papier, pas de nouveaux résultats Lean compilés.

## 1. Résultat décisif : aucune huitième composition manquante établie

`e358_complete_patterns.py` construit `classes=gaps%6` et applique `meta_graph` à ces classes. `e359_family_metapatterns.py` lit `meta_patterns.compositions_2`, puis intersecte les supports des fenêtres. Le champ `universal_sample_edges` de `e359_results.json` contient :

`0>0, 0>2, 0>4, 2>0, 2>4, 4>0, 4>2`.

Ces sept objets sont des couples de **classes d'écarts**. Les huit objets du nouvel automate sont des chemins de **trois états** (deux transitions). Leur projection est :

| Chemin d'états | Couple de classes d'écarts |
|---|---|
| 1→1→1 | 0→0 |
| 1→1→5 | 0→4 |
| 1→5→1 | 4→2 |
| 1→5→5 | 4→0 |
| 5→1→1 | 2→0 |
| 5→1→5 | 2→4 |
| 5→5→1 | 0→2 |
| 5→5→5 | 0→0 |

Les deux chemins de maintien fusionnent en `0→0`. L'image abstraite contient donc exactement sept couples : elle coïncide avec le support enregistré. Il n'y a aucun indice de huitième interdiction arithmétique supplémentaire dans cette comparaison. Cela ne certifie ni la présence individuelle des deux chemins de maintien dans les données, ni la réalisation de tout mot abstrait par les premiers.

Les effectifs `global_edges` publiés sont : 0→0 : 86956 ; 0→2 : 63926 ; 0→4 : 63816 ; 2→0 : 63816 ; 2→4 : 78738 ; 4→0 : 63925 ; 4→2 : 78623. Ce sont des données historiques, pas une preuve universelle.

## 2. Défaut de bornes retrouvé dans le code historique

`meta_graph` utilise `range(len(a)-2)` pour les couples et `range(len(a)-3)` pour les triplets. Pour une liste de longueur L, les bornes exhaustives sont respectivement `range(L-1)` et `range(L-2)` : le dernier couple et le dernier triplet de chaque liste sont omis par cette fonction. Les sommes de `global_edges` valent ainsi 499800, conformément à 100 fois 4998 couples enregistrés.

Ne pas qualifier ces comptages de compositions exhaustives. Cette observation ne change pas la preuve de projection huit-vers-sept. Le défaut concerne `meta_graph`, pas automatiquement la fonction distincte `all_words` qui produit les patterns. Les fichiers historiques ne sont ni réécrits ni régénérés ici. Une correction future du pipeline devra annoncer sa version et traiter séparément les frontières ; elle n'est pas prioritaire pour la mission théorique sans campagnes numériques.

## 3. Réduction universelle nouvelle à formaliser : relever les mots projetés

Pour une longueur L≥1, un mot de classes dans {0,2,4} est l'image d'un chemin abstrait à deux états si et seulement si ses lettres non nulles alternent. Les zéros conservent l'état ; 2 impose 5→1 ; 4 impose 1→5.

Preuve constructive : si une lettre non nulle existe, elle fixe l'état avant et après cette transition ; propager vers la gauche et la droite. Les zéros conservent l'état et l'alternance assure la compatibilité de toutes les transitions suivantes. Le relèvement est unique. Pour le mot tout nul, les deux chemins constants sont possibles.

Conséquences :

- La projection a une seule fibre double (le mot tout nul), toutes les autres fibres sont simples.
- Le nombre de mots projetés abstraits est `2^(L+1)−1` ; pour L=2, il vaut sept.
- Conserver l'état initial rend le relèvement déterminé même pour le mot tout nul.
- La liste des sept couples adjacents **ne caractérise pas à elle seule** les mots plus longs : `2,0,2` possède deux couples autorisés mais n'est pas relevable. Les obstructions générales sont `2,0,…,0,2` et `4,0,…,0,4` entre changements successifs.

Ce dernier point justifie de conserver une mémoire d'état dans les compositions et méta-patterns, au lieu de construire une chaîne sans mémoire sur les seules classes d'écarts. Il réutilise l'alternance connue ; sa nouveauté utile est la caractérisation précise de l'information perdue et de sa restitution. Ce n'est pas une nouvelle inégalité sur les masses.

## 4. Conséquence directe pour la recherche de stabilité globale

Les signatures de classes seules fusionnent les séjours dans l'état 1 et dans l'état 5. Pour toute reconstruction de masses par patterns, conserver un état d'ancrage, les positions authentiques et les poids. La signature ordonnée et l'ancre restituent les types de transitions ; elles ne restituent pas les magnitudes des écarts ni les masses sans ces autres données.

Priorité Luna : composer ce relèvement avec le bilan pondéré aux sommets du cadrage `FOUR_TRANSITION_GLOBAL_STABILITY_PRIORITY_20261024.md`. Vérifier quelles masses sont conservées lors des projections vers les familles, puis calculer exactement le résidu des regroupements. Ne pas poursuivre une recherche de « huitième arête absente » fondée sur des objets différents.

## 5. Familles historiques : définitions retrouvées, raccord encore à vérifier

Dans `formalization/rh_gap_criterion/RhGapCriterion/SemanticGrammarHierarchy.lean`, `RhGap.PatternShape.familySignature` associe à chaque position du pattern `S.gap i % 6`. `PatternFamilySignature k` est `Fin k → ℕ` ; `PatternFamily.Contains` demande l'égalité de signatures. `patternFamilyOf_contains` est une conséquence définitionnelle. Le fichier distingue aussi la famille primitive, la famille de patterns et l'organisation méta-pattern.

Il existe donc une définition historique plus précise qu'une simple étiquette isolée modulo 6. Elle ne doit pas être déclarée absente de tout le dépôt. Mais elle n'est pas automatiquement un import certifié de RHV6Fresh : vérifier ses dépendances et l'accord avec les objets actifs avant de composer ses théorèmes. La signature historique reste une projection ; garder les positions et magnitudes de `PatternShape` lorsqu'une estimation de masse les utilise.

## 6. Rectification additive du rapport historique

La phrase de `E358_E363_FINAL_AUDIT.md` disant que la grammaire « ne contrôle ni les signes » est trop générale : elle contrôle exactement les orientations et leur somme télescopique. La conclusion correcte est qu'aucune borne nouvelle sur le défaut commun centré n'était obtenue par ces expériences. Les signes de ce défaut et ses termes croisés ne sont pas identiques aux orientations grammaticales.

L'audit reçu confirme utilement cette distinction et motive la vérification E359 ; sa conjecture d'une huitième composition manquante doit être abandonnée pour ce jeu de données précis. Aucune piste de stabilité authentique n'est invalidée par cette correction de représentation.

Statut : provenance vérifiée, projection expliquée, défaut de comptage identifié, obligation de relèvement universel proposée. Aucun gain d'exposant, aucune conservation ON nouvelle, aucun build Lean exécuté dans cette itération documentaire.
