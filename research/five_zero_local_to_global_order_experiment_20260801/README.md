# Expérience exploratoire — seuil de constellation, ordre premier et raffinement étiqueté

**Date initiale :** 2026-08-01  
**Dernière extension :** checkpoint 35 (`a16a052dc889a0ac005cc6e61b4e90fc841dfa59`).  
**Statut :** expérience exploratoire non probante, utilisée uniquement pour sélectionner les priorités.  
**Objectif :** étudier ce que plusieurs contributions de zéros conservent collectivement, comparer une paire conjuguée isolée aux constellations cumulatives disponibles, puis croiser les représentants de zéros avec l’ordre réel des transitions premières.

**Rectifications du checkpoint 36 appliquées à ce dossier :** les configurations dites « zéro isolé » sont des **paires conjuguées isolées** ; la matrice est une **demi-table** des représentants positifs ; `input_zeros.csv` est **réellement relu** ; la somme collective est identifiée comme projection `2·Re` conjugate-symétrique et sans phase.

Le nom historique du dossier est conservé pour la traçabilité. Le chiffre `5` n’est plus interprété comme une constante théorique : il est uniquement le premier seuil expérimental disponible. La notion stratégique devient une **constellation canonique contenant au moins cinq paires conjuguées**, puis une famille emboîtée de constellations plus grandes.

Cette expérience :

- ne démontre aucune partie de RH ;
- ne transforme aucune observation numérique en axiome ;
- ne remplace pas les maîtres sémantique et formel ;
- conserve séparément les résultats calculés, les théorèmes Lean déjà compilés et les hypothèses à tester.

---

## 1. Entrée et convention de constellation

Les cinq représentants de hauteur positive fournis sont :

```text
ρ₁ = 1/2 + 14.134725 i
ρ₂ = 1/2 + 21.022040 i
ρ₃ = 1/2 + 25.010858 i
ρ₄ = 1/2 + 30.424876 i
ρ₅ = 1/2 + 32.935062 i
```

Leurs conjugués sont inclus dans les reconstructions collectives par regroupement conjugué. Le calcul collectif contient donc dix termes de zéro, organisés en cinq paires.

Le seuil expérimental est formulé ainsi :

```text
CONSTELLATION INITIALE
  au moins cinq représentants de hauteur positive
  avec leurs conjugués inclus ;

CONSTELLATION FORMELLE C_T
  tous les zéros non triviaux tels que |Im ρ| < T ;

SEUIL CINQ
  uniquement la première valeur testée avec succès,
  jamais une constante de la démonstration.
```

Le dépôt possède déjà les ensembles finis canoniques par hauteur et la convergence symétrique de leur série vers la série complète :

```text
nontrivialZetaZerosByHeightFinset
nontrivial_zero_residue_series_symmetric_convergent
```

Fichier d’entrée : `results/input_zeros.csv`. Depuis le checkpoint 36, ce fichier est **réellement relu** par le script s’il existe (option `--input-zeros`) ; sinon il est écrit depuis la table par défaut. La lecture est idempotente : relire le fichier que le script vient d’écrire reproduit exactement les mêmes résultats.

---

## 2. Questions testées

1. Une paire conjuguée isolée conserve-t-elle son identité ?
2. Quelle qualité de reconstruction obtient chaque paire conjuguée isolée ?
3. Comment la reconstruction évolue-t-elle lorsque les représentants sont ajoutés cumulativement ?
4. Le seuil disponible de cinq paires fournit-il le meilleur résultat parmi les tailles `1..5` testées ?
5. Où se trouve l’ordre intérieur lorsqu’une contribution totale de bloc ne dépend que de ses bords ?
6. Peut-on construire une table étiquetée `zéro × transition première` sans perdre l’identité des lignes ni l’ordre des colonnes ?

Réponses exactes dans le périmètre testé :

```text
identité d’un zéro individuel            : certifiée formellement (Lean) ;
zéro complexe seul testé numériquement   : non — seules des paires conjuguées ;
reconstruction isolée complète           : non ;
meilleure taille cumulative parmi 1..5   : 5 ;
constante théorique égale à 5            : non établie ;
ordre visible dans un bloc isolé          : non, fait DÉFINITIONNEL
                                            (le « négatif certifié » V7 est
                                             dégénéré — checkpoint 36) ;
ordre visible dans la famille raffinée    : les incréments suivent les premiers un par un ;
cohérence terminale d’une constellation   : ouverte.
```

---

## 3. Code et reproductibilité

Script :

```text
run_five_zero_order_experiment.py
```

Évolutions apportées :

- le nombre de représentants est paramétré par les lignes d’entrée ;
- `5` est contrôlé comme seuil expérimental minimal, pas comme invariant mathématique ;
- comparaison de chaque paire conjuguée isolée ;
- comparaison des constellations cumulatives `1..5` ;
- production d’une matrice étiquetée `zéro × transition première` ;
- vérification numérique du télescopage premier par premier ;
- croisement explicite avec les théorèmes Lean des checkpoints 33–35 ;
- import de `matplotlib` uniquement avec `--plot` ;
- écriture de tous les CSV avec fins de ligne LF.

Reproduction sans dépendance graphique :

```bash
PYTHONPATH=. ./venv/bin/python \
  research/five_zero_local_to_global_order_experiment_20260801/run_five_zero_order_experiment.py \
  --output-dir research/five_zero_local_to_global_order_experiment_20260801/results
```

Tracé optionnel :

```bash
.../run_five_zero_order_experiment.py --plot
```

Dépendances obligatoires : `mpmath`, `sympy`, `pandas`. `matplotlib` est optionnel.

---

## 4. Reconstruction collective initiale

Avec les cinq paires disponibles, les comptages restent proches des valeurs réelles :

| Borne | Estimation | Comptage réel | Écart |
|---:|---:|---:|---:|
| 10 | 3.996331 | 4 | -0.003669 |
| 20 | 8.105048 | 8 | +0.105048 |
| 50 | 15.256118 | 15 | +0.256118 |
| 100 | 25.395458 | 25 | +0.395458 |
| 200 | 45.095981 | 46 | -0.904019 |
| 1000 | 167.899231 | 168 | -0.100769 |

Avec la convention « hausse de l’arrondi = événement premier probable », les quinze premiers événements prédits sont exacts :

```text
2, 3, 5, 7, 11, 13, 17, 19, 23,
29, 31, 37, 41, 43, 47.
```

Première erreur : `52` au lieu de `53`. Elle est rejetée par la grammaire primitive modulo `6`.

Fichiers :

```text
results/count_comparison.csv
results/predicted_events.csv
```

---

## 5. Comparaison des paires conjuguées isolées

Fichier : `results/individual_zero_comparison.csv`.

**RECTIFICATION — checkpoint 36.** Ces configurations ne testent **pas** un zéro complexe seul. La reconstruction utilise `2·Re(...)`, qui regroupe chaque représentant positif avec son conjugué. L’objet testé est donc une **paire conjuguée isolée**.

```text
SINGLE_COMPLEX_ZERO_ALONE_TESTED = false
SINGLE_CONJUGATE_PAIR_TESTED     = true
```

| Configuration | Préfixe exact initial | RMSE sur les bornes testées | Première erreur |
|---|---:|---:|:---|
| paire conjuguée 1 isolée | 8 | 0.645129115 | 24 au lieu de 23 |
| paire conjuguée 2 isolée | 4 | 0.635158612 | 10 au lieu de 11 |
| paire conjuguée 3 isolée | 7 | 0.723785053 | 20 au lieu de 19 |
| paire conjuguée 4 isolée | 7 | 0.644321095 | 20 au lieu de 19 |
| paire conjuguée 5 isolée | 4 | 0.624617151 | 10 au lieu de 11 |

Conclusion exacte :

```text
une paire conjuguée isolée conserve son identité de paire ;
son signal isolé contient déjà une information arithmétique ;
aucune des cinq paires isolées ne reproduit
la cohérence obtenue collectivement.
```

Il est interdit d’écrire qu’un zéro isolé « perd son identité ». Il est également interdit d’écrire que ces lignes testent un zéro complexe seul : aucune configuration de ce dossier ne le fait.

---

## 6. Comparaison des constellations cumulatives

Fichier : `results/cumulative_constellation_comparison.csv`.

| Représentants positifs + conjugués | Préfixe exact | RMSE |
|---:|---:|---:|
| 1 paire | 8 | 0.645129115 |
| 2 paires | 8 | 0.524565026 |
| 3 paires | 12 | 0.539109217 |
| 4 paires | 12 | 0.488226520 |
| 5 paires | **15** | **0.420403922** |

La progression n’est pas strictement monotone pour chaque mesure : trois paires ont une RMSE légèrement supérieure à deux. Cependant, parmi les tailles `1..5` testées, cinq paires donnent à la fois le préfixe exact le plus long et la meilleure RMSE.

Statut :

```text
CALCULÉ
  cinq est le meilleur seuil parmi 1..5 dans cette expérience ;

NON ÉTABLI
  cinq est minimal ;
  cinq est optimal à toute hauteur ;
  cinq est une constante universelle ;

PRIORITÉ
  étudier des constellations canoniques C_T
  contenant initialement au moins cinq paires,
  puis augmenter T sans redéfinir les membres déjà présents.
```

---

## 7. Grammaire et ordre des familles

Les transitions réelles du préfixe sont conservées dans `results/grammar_transitions.csv`.

Après les cas initiaux :

```text
famille 0 : maintien de l’état ;
famille 2 : passage 5 → 1 ;
famille 4 : passage 1 → 5.
```

Les familles non nulles alternent nécessairement. Le déséquilibre `#4 - #2` est une pure donnée de bord et sa valeur absolue est au plus `1`.

L’audit jusqu’à un million est conservé dans `results/family_statistics.csv`. Les parts observées restent expérimentales ; l’alternance et la loi de bord sont désormais aussi certifiées en Lean au checkpoint 34.

---

## 8. Progrès formel des checkpoints 33–35

Fichier machine : `results/proof_crosswalk.csv`.

### Checkpoint 33 — identité

```text
voiceScaleCharacter ρ a = exp((ρ - 1/2) a)
voiceScaleCharacter_injective
```

Le caractère d’échelle conserve fidèlement l’identité individuelle. Une représentation fondée seulement sur les modules/intensités est réfutée comme ancrage.

### Checkpoint 34 — porteur réel et loi de bord

```text
realOrderedBlock_occurrences_prime
realOrderedBlock_order_strictMono
real_block_change_skeleton_alternates
real_block_imbalance_join
imbalance_cannot_separate_block_interiors
```

Le bloc utilise les vrais premiers et le vrai ordre. Mais son déséquilibre grammatical ne voit que les bords, pas l’ordre intérieur.

### Checkpoint 35 — attachement exact et raffinement

```text
blockZeroContribution ρ n k
scale_factor_eq_voiceScaleCharacter
blockZeroContribution_join
blockZeroContribution_boundary_only
blockZeroContribution_step
```

La contribution individuelle provient du terme exact de la formule, sans coefficient libre. Son facteur analytique de changement d’échelle est le caractère de voix. Une valeur totale de bloc ne voit que les bords ; les incréments de la famille de raffinement suivent les transitions premières une par une.

Réserves obligatoires :

```text
ANALYTIC_SCALE_TRANSPORT_PROVED = true
REAL_PRIME_BLOCK_CROSS_SCALE_TRANSPORT_PROVED = false

PARALLEL_JOIN_LAWS_PROVED = true
GRAMMAR_VOICE_COUPLING_PROVED = false

CONJUGATE_SEPARATION_AT_TRANSPORT_FACTOR = true
CONJUGATE_SEPARATION_ON_BLOCK_VALUE = false
```

---

## 9. Matrice étiquetée zéro × transition première

Fichier : `results/zero_prime_refinement_matrix_positive_half.csv`.

Pour chaque représentant positif `ρ_j` et chaque transition première réelle `p_t → p_{t+1}`, le script calcule la forme normalisée à multiplicité unitaire :

```text
A(j,t) = -p_(t+1)^ρj / (ρj(ρj+1))
         + p_t^ρj / (ρj(ρj+1)).
```

La multiplicité exacte du terme Lean reste `zetaZeroMultiplicity ρ`. Le CSV numérique publie uniquement la forme normalisée à multiplicité `1`; il ne suppose pas la simplicité des zéros comme fait de preuve.

Chaque ligne de la matrice conserve :

- l’indice et la hauteur du zéro ;
- la partie réelle et imaginaire de sa contribution ;
- son module et sa phase.

Chaque colonne conserve :

- le rang de transition ;
- les deux vrais premiers ;
- l’écart ;
- la famille modulo `6` ;
- la transition grammaticale.

**RECTIFICATION — checkpoint 36.** Cette table n’est **pas** un prototype de l’objet Lean. Les lignes conjuguées ne sont jamais matérialisées : elle ne contient que les représentants positifs. C’est une **demi-table**.

```text
CONJUGATE_ROWS_MATERIALIZED_IN_MATRIX = false
MATRIX_IS_POSITIVE_HALF_ONLY          = true
```

L’objet Lean `heightConstellation T` est strictement plus fin : il porte ρ **et** conj ρ comme deux lignes distinctes (`conjugate_rows_distinct`, checkpoint 36). Toute rédaction appelant cette matrice « table symétrique complète » ou « prototype de la table étiquetée » est interdite.

La somme collective incluant les conjugués est publiée séparément dans `results/constellation_refinement_totals.csv`. Cette somme est `2·Re(...)` : **conjugate-symétrique, réelle, sans phase**. C’est une projection dérivée ; elle ne remplace jamais les lignes individuelles étiquetées, et aucune fonctionnelle de voix ne peut être construite sur elle.

---

## 10. Vérification du télescopage

Fichier : `results/refinement_telescoping_checks.csv`.

Pour chaque zéro :

```text
somme des incréments premier par premier
=
valeur au dernier premier - valeur au premier initial.
```

Les erreurs numériques publiées sont de l’ordre de `10^-43` ou nulles à la précision utilisée. Cette vérification reproduit numériquement la structure du théorème `blockZeroContribution_step` et du recollement `blockZeroContribution_join` ; elle n’ajoute aucune preuve au Lean.

---

## 11. Définition stratégique d’une constellation cohérente

Une constellation cohérente n’est pas une somme anonyme. Elle doit satisfaire simultanément :

```text
1. CANONICITÉ
   C_T contient tous les zéros avec |Im ρ| < T ;

2. IDENTITÉS ÉTIQUETÉES
   chaque zéro conserve son caractère propre ;

3. ORDRE DES ZÉROS
   les hauteurs et séparations restent visibles ;
   NON SATISFAIT — ni par cette expérience,
   ni par la table Lean du checkpoint 36
   (un Finset ne porte aucun ordre) ;

4. ORDRE DES PREMIERS
   chaque colonne est une vraie transition première ;

5. EXTRACTION EXACTE
   chaque entrée vient du terme individuel de la formule ;

6. RAFFINEMENT PREMIER
   ajouter une colonne ajoute exactement le premier pas suivant ;

7. AGRANDISSEMENT EN HAUTEUR
   augmenter T ajoute des lignes sans redéfinir les anciennes ;

8. RECOLLEMENT
   les sommes de sous-blocs se composent exactement ;

9. NON-DILUTION
   la somme collective reste une projection des lignes étiquetées ;

10. COMPLÉTUDE À LA LIMITE
    T → ∞ restitue la série complète des zéros.
```

La cohérence terminale n’est pas encore prouvée. La contradiction prioritaire à tester devient :

> un zéro hors ligne peut-il appartenir à une constellation canonique dont les identités, les deux ordres et les deux raffinements restent simultanément cohérents ?

Cette proposition est une hypothèse de recherche, pas un résultat.

---

## 12. Discipline local → global enrichie

La démarche locale → globale comporte désormais deux directions :

```text
AXE PREMIER
  raffinement du bloc : k → k+1 ;

AXE ZÉRO
  agrandissement de la constellation : T → T' > T.
```

Le prochain objet formel doit prouver que les deux opérations sont compatibles : raffiner le bloc puis agrandir la constellation doit restituer le même tableau que procéder dans l’ordre inverse, au niveau des entrées déjà communes.

Il faut ensuite rechercher une propriété **sensible à l’ordre**. Les sommes de bord, les fréquences et les modules seuls sont insuffisants.

---

## 13. Hiérarchie de priorités mise à jour

```text
PRIORITÉ 1
  construire la table formelle étiquetée
  zéro × transition première ;

PRIORITÉ 2
  prouver les lois de raffinement et d’agrandissement ;

PRIORITÉ 3
  définir une fonctionnelle sensible à l’ordre intérieur
  et réfuter immédiatement toute fonctionnelle de bord seulement ;

PRIORITÉ 4
  définir renforcement, compensation et transmission
  directement sur les entrées étiquetées ;

PRIORITÉ 5
  tester l’impossibilité d’une constellation cohérente
  contenant un membre hors ligne.
```

Priorités diminuées : densités brutes, excès numérique d’une famille, somme collective non étiquetée, valeur d’un bloc isolé.

---

## 14. Ce que l’expérience ne démontre pas

```text
cinq est la taille canonique ;
une constellation de cinq suffit à RH ;
une matrice numérique prouve une loi sur tous les zéros ;
les zéros connus sont simples ;
le facteur analytique transporte un bloc premier vers un autre bloc premier ;
la loi grammaticale et la contribution de voix sont déjà couplées ;
une constellation cohérente force déjà Re ρ = 1/2 ;
RH.
```

---

## 15. Fichiers publiés

```text
README.md
MANIFEST.md
run_five_zero_order_experiment.py
results/input_zeros.csv
results/count_comparison.csv
results/predicted_events.csv
results/grammar_transitions.csv
results/family_statistics.csv
results/individual_zero_comparison.csv
results/cumulative_constellation_comparison.csv
results/zero_prime_refinement_matrix_positive_half.csv
results/constellation_refinement_totals.csv
results/refinement_telescoping_checks.csv
results/proof_crosswalk.csv
results/summary.json
```

---

## 16. Verdict exploratoire courant

```text
COLLECTIVE_RECONSTRUCTION_OBTAINED              = true
INDIVIDUAL_IDENTITY_PRESERVED_FORMALLY          = true
INDIVIDUAL_ZERO_TO_PRIME_ASSIGNMENT             = false
BEST_TESTED_CUMULATIVE_SIZE_AMONG_1_TO_5        = 5
FIVE_IS_THEORETICAL_CONSTANT                    = false
CANONICAL_CONSTELLATION_BY_HEIGHT_AVAILABLE     = true
SINGLE_BLOCK_SEES_INTERIOR_ORDER                = false
REFINEMENT_STEPS_FOLLOW_TRUE_PRIME_ORDER        = true
LABELLED_ZERO_PRIME_TABLE_PROTOTYPED            = true
CONSTELLATION_COHERENCE_THEOREM_PROVED          = false
GRAMMAR_VOICE_COUPLING_PROVED                   = false
PROOF_CLAIM                                     = none
```
