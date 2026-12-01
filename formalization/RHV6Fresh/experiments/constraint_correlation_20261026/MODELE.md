# Modèle de dépendances et de composition des contraintes

Le modèle conserve les contraintes du dépôt et distingue trois niveaux : dépendance dans un terme Lean, composition sémantique sur les mêmes objets, puis utilisation dans la contradiction terminale. Une implication conditionnelle compilée reste conditionnelle : ses prémisses figurent dans le catalogue. « Corrélation » désigne ici ces dépendances logiques, pas un coefficient statistique.

## Objets communs et règle de combinaison

Fixons une chaîne authentique `c : ZeroChain m`, son rang initial `r₀`, ses membres `zⱼ`, les premiers `pⱼ=fnPrimeAtRank(r₀+j)`, les états `sⱼ=state6(pⱼ)` et les écarts `Iⱼ=[pⱼ,pⱼ₊₁]`. Pour un membre fixé, conserver aussi `(β,T)`, la phase `φ`, l’ancrage `S`, l’indice `k`, les deux contacts et l’orientation.

On impose **simultanément** les contraintes sur ce même ensemble de variables :

`C_joint = C_rangs ∩ C_grammaire ∩ C_poids ∩ C_spectre ∩ C_contacts ∩ C_miroir ∩ C_cascade ∩ C_comptage ∩ C_bande`.

Cette intersection décrit le système d’obligations ; elle n’est pas une nouvelle hypothèse Lean. Chaque contrainte doit être obtenue d’un théorème avec ses hypothèses déchargées. La conclusion visée est que la branche de première rupture ne peut appartenir à cette intersection. L’intersection n’est pas déclarée vide avant d’en avoir une preuve.

Règles de jointure : même rang, mêmes extrémités d’écart, même poids, même canal (brut/lissé/comptage), même ancrage, même orientation, mêmes quantificateurs. Une flèche n’est valide que si ces identifications sont démontrées. Une borne sur une somme finie ne se transporte pas à une série infinie sans contrôle de la queue.

## Graphe de composition

Trait plein : implication existante ou composition vérifiée dans le nouveau module. Trait pointillé : raccord de recherche, non démontré. Les voies conditionnelles restent présentes dans la matrice ci-dessous.

```mermaid
flowchart TD
  A[Passages authentiques et rangs] --> B[Premiers et états de la même chaîne]
  B --> C[Classes 0 2 4, magnitudes, écarts logarithmiques]
  B --> D[Orientation et séjours]
  B --> E[Poids premiers log p fois X-p]
  D --> F[Identité séjour = caractère - orientation]
  E --> G[Concavité puis unimodalité puis borne G4]
  D --> G
  F --> H[Borne séjour moins caractère sur les mêmes poids]
  G --> H
  C --> I[Registre exact hauteur + grammaire + part radiale]
  A --> I
  J[Reconstruction lissée par tous les vrais zéros] --> K[Contributions exactes sur les mêmes écarts]
  K --> L[Borne de variation séjour-caractère spectrale]
  D --> L
  M[Réflexion, phase, contacts, sélection] --> N[Deux cas miroir et seuil de cellule]
  O[Ancre, cascade, fibre, comptage, bande sans zéro] --> Q[Profil contraint de la première rupture]
  I -.-> R[Certificat arithmétique de déficit]
  H -.-> R
  L -.-> R
  Q -.-> R
  N --> U[Conversion du seuil en inégalité de contact]
  R -.-> U
  A -.-> V[Lecture obligatoire sur cette même cellule]
  J -.-> V
  Q -.-> V
  U -.-> W[C+ inférieur à P]
  V -.-> X[P inférieur ou égal à C+]
  W --> Y[Contradiction]
  X --> Y
```

Les derniers raccords sont précisément distingués : le graphe ne prétend pas que toutes les branches atteignent déjà `False`. Il préserve leurs contributions potentielles et expose les interfaces qu’il reste à démontrer.

## Matrice des contraintes et des théorèmes associés

| Famille conservée | Théorèmes de référence | Effet conjoint et hypothèses à respecter |
|---|---|---|
| Ordre, unicité, rang et premier partagé | `eventIndex_succ_of_passage`, `expectedMinimumPrime_eq_laterOccurrence`, `ZeroChain.sourceIndex`, `ZeroChain.occurrence_eq` | Fixent les événements ; aucun premier choisi après le test. `chain_states_match` vérifie le transport aux états de la chaîne. |
| Grammaire mod 6 et magnitudes | `primeGap_eq_magnitude_class`, `eventClass_mem`, `eventClass_transitions`, `eventClass_alternates` | `g=6m+a`, classes admissibles, transitions. Respecter `p>3` ; l’alternance des deux écarts consécutifs exige leurs classes non nulles. |
| Planchers et progression des fenêtres | `primeAtRank_two_step_ge_six`, `primeGapLogRatio_two_step_ge`, `chain_two_step_floor` | Bornent deux pas et alimentent le registre cumulé ; ne fournissent pas automatiquement une borne sur chaque pas. |
| Orientation grammaticale | `orientation_telescopes`, `orientation_abs_le_one`, `window_channel_lock` | Contrainte de bord exacte, utilisée dans les identités et bornes pondérées. |
| Séjours et occupations | `n11_eq`, `n55_eq`, `dwell_balance_eq_occupancy_minus_orientation`, `dwell_balance_iff_occupancy` | Les séjours et occupations sont liés, pas deux budgets indépendants qu’on pourrait additionner. |
| Canaux pondérés et caractère | `weighted_dwell_balance`, `weighted_character_channel`, `weighted_orientation_eq_abel`, `weighted_orientation_abs_le` | Les mêmes `s,w,n` donnent une identité exacte puis une borne de variation. Nouvelle composition `dwell_character_variation`. |
| G4, concavité, unimodalité | `AstraGrammarG4.massWeight_concaveOn`, `log_mul_sub_unimodal_on_increasing`, `weighted_orientation_log_mul_sub_bound` | Instanciés sur les premiers : `prime_orientation_mass_bound`, puis `prime_dwell_character_mass_bound`. Borne `X log X`, pas une borne uniforme du reste. |
| Cinématique et télescopage | `passage_ledger_radial`, `grammar_kinematics_abel`, `chain_raccordShift_eq`, `chain_from_line_radial_content` | Conservent la part radiale et la relient au registre. Nouvelle composition explicite avec magnitude/classe : `passage_magnitude_radial_ledger`. |
| Cellule propre et arrêt minimal | `entry_lt_pivot`, `pivot_le_lastRay`, `pivotCoordinate_isLeast`, `firstTower_contactPair_unique`, `towerRaccordOf` | Fixent une cellule pour un pivot donné. Aucun transfert automatique de la cellule de l’occurrence à celle du minimum attendu. |
| Miroir et sélection | `mirror_phase_lt`, `pivotCoordinate_mirror_mem`, `pivotCoordinate_sameHeight_shift_le_one`, `contactAt_consecutive_logWidth` | Deux indices possibles au même ancrage, sens du saut et largeur. La consécutivité du miroir exige une preuve distincte. |
| Écart contre largeur | `sameRing_imp_gap_lt_pi`, `coordinate_lt_of_gap_ge_pi`, `secondTower_reads_of_gap_ge_pi` | Certificat d’écart ⇒ cellules distinctes. Nouvelle spécialisation `occurrence_expected_cells_separated`. Une lecture n’est pas une contradiction. |
| Amplitudes, phases, interactions | `zeroTerm_norm`, `energyRatio_eq`, `pairAmplitude_prime_step`, `beat_arguments_prime_step`, `ownEnergy_le_first_iff` | Le même écart agit sur les amplitudes et battements. Une identité d’énergie n’apporte pas à elle seule la borne des interactions. |
| Reconstruction et unicité spectrale | `localSynchronization`, `smoothedLocalContribution_summable`, `localResidual_eq_tail`, `imposed_contribution_eq`, `imposed_contribution_unique` | Contributions imposées dans le canal lissé, avec tous les autres vrais zéros. Nouvelle borne `spectral_dwell_character_variation`, sans oublier la variation des poids. |
| Enroulement et décalage radial | `windingNestedAtInfinity_of_precedes`, `radialShiftAt_const`, `interlacing_frequency_reading`, `passage_reading_chain` | Emboîtement, pas et stabilité du décalage ; distinguer asymptotique en indice et premier contact, contact et enveloppe. |
| Régime engagé, voisins et gel | `engaged_on_regime_stability`, `zero_linked_to_both_neighbours`, `low_arrival_freezes_cascade`, `off_disturbance_profile` | Contraignent une première rupture et son passage sortant. La stricte progression globale n’est pas supposée ; elle est équivalente à RH dans `strict_frequency_cascade_iff_riemannHypothesis`. |
| Fibre et comptage | `lowCount_eq_highCount`, `zeroCountDeficit_eq`, `low_member_deficit_ge_two`, `fiber_exit_from_high`, `cascade_resumes_after_fiber` | Le miroir impose un déficit de comptage et des conditions de sortie de fibre. Ne pas identifier point, multiplicité et rang de premier. |
| Ancre et bande analytique | certificats `ZetaBox*`, `first_three_canonical_onLine`, `low_member_above_28`, `zeroFree_band`, `low_member_band_of_height` | Localisent et bornent les mêmes membres de rupture ; la bande fournit une contrainte radiale, pas l’égalité à un demi. |
| Lois quantitatives premières | `PrimeGrammarQuantitative` : résidus, lois pondérées et implications vers les demi-plans sans zéro | Conserver la loi au poids `1/p` et les réductions conditionnelles ; une borne au poids `p^(-α)` plus forte doit être déchargée avant usage. Voir types exacts du catalogue. |
| Opérateur grammatical et complément | `grammarObservable_split_pair`, `grammar_operator_two_lemma_closes`, `GrammarTailBound` | Chaîne de fermeture conditionnelle : réclame notamment une borne collective et une borne du complément. G4 ne les remplace pas automatiquement. |
| Rigidité radiale finie | `FiniteRadialRigidity.finite_exponential_sum_bounded_imp_nonpos` | Famille finie, couples distincts, coefficients non nuls et borne uniforme ⇒ exposants non positifs. Préserve une contrainte possible ; le passage depuis la somme infinie doit être justifié. |

Cette matrice est une synthèse par familles, pas une sélection qui efface les autres résultats. Le catalogue exporté couvre les modules compilés indiqués dans `scope.json`; ses fichiers exposent les autres théorèmes, leurs types et leurs dépendances.

## Huit compositions désormais vérifiées par Lean

Implémentation : [ConstraintCorrelation.lean](../../RHV6Fresh/Terminal/ConstraintCorrelation.lean), importée par la racine du build unique. Le fichier n’importe pas `DemonstrationChain`.

1. `dwell_character_variation` : réécrit le canal de caractère en occupations, utilise l’identité des séjours, réduit le défaut au canal orienté, applique sa borne de variation.
2. `prime_orientation_mass_bound` : injecte les vrais premiers dans G4 ; primalité et stricte croissance déchargent les hypothèses sur les poids.
3. `prime_dwell_character_mass_bound` : consomme le résultat 2 et les identités pondérées pour borner le défaut séjour/caractère.
4. `passage_magnitude_radial_ledger` : obtient le premier partagé du passage authentique puis remplace l’écart logarithmique par sa magnitude et sa classe, sans perdre le terme radial.
5. `occurrence_expected_cells_separated` : combine positivité des deux premiers et certificat d’écart pour obtenir une stricte augmentation d’indice.
6. `cell_separation_with_exact_synchronization` : spécialise la séparation et la reconstruction au rang du même membre. **C’est une conjonction compatible, pas encore une implication de la reconstruction vers le déficit.**
7. `chain_states_match` : transporte l’état premier sur la chaîne par l’égalité d’occurrence prouvée, avec `j≤m`.
8. `spectral_dwell_character_variation` : instancie le résultat 1 avec la partie réelle des contributions lissées du même vrai zéro sur les mêmes écarts. **Le poids spectral n’est pas remplacé par le poids G4** ; la variation reste dans la conclusion.

Pour 2 et 3, poser `X=p_(a+n)`, `wᵢ=log(p_(a+i))(X-p_(a+i))`, `σᵢ=±1` selon l’état. On obtient exactement :

`|(G11−G55) − Σ σᵢwᵢ| = |G15−G51| ≤ X log X`.

C’est une combinaison effective de rigidités, et non une collection de faits inutilisés. Elle ne fournit pas une borne sur `|Σσᵢwᵢ|` : ce canal reste une quantité distincte à contrôler conjointement avec le reste du système.

Les identités booléennes restent valides pour les premiers initiaux 2 et 3. Leur interprétation comme les deux classes 1 et 5 modulo 6 (et comme caractère modulo 3 sur les premiers) requiert une fenêtre au-delà de 3 ; ne pas omettre cette condition sémantique quand on utilise ce vocabulaire.

## Contrôles de composition et verrou final

| Contrôle | Résultat |
|---|---|
| Même séquence de premiers pour états et poids | Définie une seule fois par `primeStates` et `primeMass`, paramètres `a,n` partagés |
| Même rang que la chaîne authentique | `chain_states_match`, via `ZeroChain.occurrence_eq` |
| Même minimum attendu et occurrence suivante | Théorème du passage consommé dans `passage_magnitude_radial_ledger` |
| Même canal spectral | Poids lissés explicitement conservés dans `spectral_dwell_character_variation` |
| Dépendances circulaires à RH | Nouveau module indépendant du théorème ouvert ; axiomes standard dans le journal |
| Confusion « importé » / « utilisé » | Catalogue distingue `deps_type` et `deps_proof` ; le contexte terminal est rapporté séparément |
| Confusion « deux bornes ⇒ contradiction » | Contradiction autorisée seulement si les deux bornes portent sur les mêmes `P,C+` |
| Plancher / plafond au contact | `pivot_gemini_boundary` : indices égaux hors des entiers ; indice pivot inférieur d'une unité aux entiers, résidu nul |
| Deux modules portant un nom identique | Export en environnements séparés, identité d’un nœud = module + nom ; incidents conservés |

Le raccord géométrique de Luna compile : `pivot_upper_contact_lt_exp_width` prouve la borne stricte du contact supérieur du pivot ; `pivot_upper_below_expected_of_exp_margin` consomme la marge `S·exp(π/T)≤P` pour conclure `C⁺<P`. Correction de l'audit : `pivot_phase_residual_threshold` donne seulement la borne grossière `π/T`. `DemonstrationChain` rend l'implication disponible, mais NE la consomme PAS vers `False`. L'alias `hGeometricCell` a été retiré ; aucun acquis mathématique n'est supprimé.

Le complément de revue formalise `pivotResidual = (ceil(x)-x)·π/T`, son intervalle `[0,π/T[`, et `pivot_log_contact_ratio`. `pivot_reading_iff_residual` en déduit exactement `P≤C⁺ ↔ log(P/S)≤pivotResidual`. `pivot_reading_excluded_of_residual_gap` consomme ce résultat et une comparaison stricte pour exclure la lecture (équivalemment `C⁺<P`). `passage_reading_excluded_of_residual_gap` transporte l'événement vers l'occurrence suivante PAR `expectedMinimumPrime_eq_laterOccurrence`. `expected_reading_excluded_of_magnitude_gap` consomme la décomposition magnitude/classe au rang authentique dans ce même critère. Ces compositions sont conditionnelles : elles ne produisent pas la comparaison stricte.

Les huit compositions initiales restent conservées. Les flèches grammaire pondérée / registre radial / reconstruction / profil de rupture vers le certificat restent pointillées. Ni un ordre de contacts miroir, ni la conjonction `cell_separation_with_exact_synchronization`, ni une borne du seul canal orienté ne les déchargent. L'exclusion géométrique peut être dérivée pour n'importe quel vrai membre sous son certificat ; le caractère contradictoire doit donc provenir d'une obligation de lecture spécifique à la première rupture, encore à démontrer.

**Critère de fermeture maintenu :** `C_joint + première rupture ⇒ P≤C+` et `C_joint + première rupture ⇒ C+<P`, donc `False`. Toutes les rigidités restent dans le modèle ; aucune flèche encore ouverte n’est déclarée démontrée pour donner artificiellement l’impression d’une fermeture.

## Reproduction et périmètre exhaustif

`python3 experiments/constraint_correlation_20261026/extract.py` exporte les théorèmes depuis leurs termes compilés, avec le type, les axiomes et les constantes utilisées séparément dans le type et la preuve. Il réutilise l’extracteur du dépôt, enrichi de ces deux listes. Il n’interprète pas un nombre d’hypothèses comme une mesure de force mathématique.

`DumpEdges.lean` exporte séparément les dépendances de type et de corps des théorèmes et des définitions, avec leurs modules de provenance. `python3 experiments/constraint_correlation_20261026/summarize.py` produit le catalogue, les arêtes et les contrôles. `SUMMARY.md` donne les nombres réellement exportés et les exclusions. Les constantes auxiliaires générées sont conservées dans ce graphe afin de ne pas couper les chemins de dépendance.

Le théorème terminal ouvert est traité à partir du source et du journal récent, jamais depuis un ancien `.olean` supposé valide. Les collisions d’imports sont consignées dans `scope.json`. Une vérification des huit compositions dans le build ne constitue pas une vérification sémantique manuelle de chaque théorème du catalogue ; leur typage et leurs axiomes sont exportés, et les jointures du présent modèle sont explicitées ci-dessus.
