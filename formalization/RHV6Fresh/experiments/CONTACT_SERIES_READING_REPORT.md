# Rapport — lecture des transitions par la progression des contacts sur une série, raccord individuel–collectif et information radiale du miroir (E428, 2026-11-04)

Chaîne de l'auteur : zéros authentiques → Tours et contacts réels → lecture exacte de T, β, phases, amplitudes ; lecture
individuelle (contacts → identité de chaque zéro) et collective (tous les zéros → écarts premiers → grammaire) ;
obligation de compatibilité au point de rencontre. Quatre obligations A–D (§19.42.5) et quatre corrections (§19.42.6)
intégrées avant compilation. Pièces : `Terminal/ContactSeriesReading.lean` (isolé, 24 déclarations, aucun `sorry`),
`E428_ContactSeriesReading/{README.md, RESULTS.md, scripts/e428{a,b}*.py, data/, logs/}`.

## 1. Compilé (`ContactSeriesReading.lean`)

| Obligation | Énoncés | Nature |
|---|---|---|
| A0 raccord individuel–collectif | `individualStepContribution`, `truncatedStep_eq_sum_individual`, `individual_contribution_eq_own_contact_accumulation`, `collective_eq_individual_add_rest`, `reconstructedVonMangoldt_eq_limit_of_individual_sums` | identités ; même troncature, même lissage, même limite que la reconstruction compilée |
| A1–A2 progression des indices | `seriesShift_telescopes`, `cellIndex_difference_bounds`, `log_ratio_bracket` | identité ; encadrement `|Δk − T·log(q'/q)/π| < 1` pour tout (β, T) |
| A3 arrondi certifié (corrigé) | `seriesEstimate`, `estimate_brackets`, `certified_rounding`, `certified_unique_integer`, `true_threshold_also_certifies` | encadrement non centré ; certification lue sur `(p, T, Δk)` ; **l'ancien seuil certifie aussi** (défaut pratique, non mathématique — le compilateur décide) |
| A4 amplitude sur série | `mirror_series_amplitude_difference(_eq_zero_iff)` | identité ; nulle ⟺ ligne |
| C indices du miroir (corrigé) | `mirrorPhaseShift`, `mirror_contact_log_ratio`, `mirrorPhaseShift_eq_zero_iff`, `mirror_stagePosition_difference`, `mirror_series_shift_difference_le_one` | identités ; différences de série Tour/miroir dans {−1, 0, 1}, jamais présumées égales |
| C minoration miroir (précisé) | `mirrorMode_sub_norm`, `mirrorMode_sub_norm_on_line`, `mirror_floor_not_transported` | la minoration ≥ 2 ne porte que sur la somme des modes normalisés |

## 2. Mesuré (voir `RESULTS.md`)

* (a) 96 120 lectures, 36 141 certifiées, **0 certifiée fausse**, 0 transition fausse entre lectures certifiées ; portée
  de certification = premiers < T/(2π), identique pour β = 0,3 ; 0,5 ; 0,7 ; jumeau mpmath exact.
* (b) C : écarts de série Tour/miroir dans {−1, 0, 1} sans exception ; fraction non nulle 2 % (rang 1) → 0 (rang
  ≥ 10 000), décroissance en 1/T ; identités de phase et de normes à 10⁻¹⁵. A0 : identité à 10⁻¹³ ; une Tour seule ≤ 0,75
  du collectif. A4 : **aucune** grandeur sur série fonction du mot (276 groupes de mots partagés).

## 3. Tableau de traçabilité

| Obligation de l'auteur | Théorème existant | Théorème nouveau | Expérience | Verdict |
|---|---|---|---|---|
| A raccord individuel–collectif | `truncatedStep_eq`, `contact_accumulation_eq_endpoint_difference`, `reconstructedVonMangoldt_eq_limit_contact_accumulation` | `truncatedStep_eq_sum_individual`, `individual_contribution_eq_own_contact_accumulation`, `collective_eq_individual_add_rest`, `reconstructedVonMangoldt_eq_limit_of_individual_sums` | E428(b) A0 | établi (identités) |
| B lecture du mot par la série | `cellIndexAt_eq_ceil`, `contactAt_ratio`, `transitionOf_cls` | `cellIndex_difference_bounds`, `estimate_brackets`, `certified_rounding`, `certified_unique_integer` | E428(a) | **établi** : le mot d'une série est lu, certifié, depuis un ancrage et la fréquence ; portée T/(2π) |
| B conservation géométrique sur série | `contact_weighted_balance_abs_le`, `logRatio_not_determined_by_transition` | `mirror_series_amplitude_difference` | E428(b) A4 | **négatif** : aucune grandeur fonction du mot |
| C sensibilité radiale | `inversion_from_consecutive_contacts`, `mirrorMode_add_norm_ge`, `return_drift_eq_one_iff` | `mirror_contact_log_ratio`, `mirror_series_shift_difference_le_one`, `mirrorMode_sub_norm` | E428(a) Δk vs ½, E428(b) C | **mesuré** : l'information radiale des indices existe, décroît en 1/T, est hors des lectures certifiées ; les valeurs et amplitudes la portent exactement (identités) |
| D fermeture | `grammar_operator_two_lemma_closes` | — | non exécuté | frontière inchangée |

## 4. Audit de non-tautologie

* La lecture certifiée (A3) n'est pas une tautologie : `q̂` est calculé sans le premier à lire, et la certification
  ne lit que l'ancrage, la fréquence et des entiers de contact ; la validation vient après. Mais ce que la Tour
  fournit est **sa fréquence et rien d'autre** : la portée T/(2π) et les entiers lus sont identiques pour β = 0,3 ;
  0,5 ; 0,7. La lecture ne répond donc pas à la question « information issue des Tours ou recalcul ? » par un contenu
  radial : elle **recalcule exactement** les premiers d'une série depuis un ancrage et un rapport de longueurs
  entier (Δk), ce qui est la conversion rapport → différence entière demandée, obtenue par la série.
* L'information radiale (C) est réelle et compilée (décalage de phase, normes miroir, amplitudes `(1 − 2β)log`), mais
  sur les indices elle est de taille `(1 − 2β)/(πT)` : une fraction d'unité, visible seulement aux basses fréquences,
  jamais dans le régime certifié. Sur les valeurs et amplitudes elle est exacte à toute fréquence (identités déjà
  compilées : inversion de β).
* A4 : les candidats sont des fonctions de longueurs ou de valeurs de Tours, pas du mot ; le résultat négatif est
  l'attendu compilé (`logRatio_not_determined_by_transition`), étendu à la série.
* Honnêteté sur A3 : l'auteur affirmait que l'ancien seuil « ne suffit pas à garantir » l'arrondi ; le compilateur
  montre qu'il suffit (`true_threshold_also_certifies`) et la mesure ne trouve aucun désaccord entre les deux seuils.
  Le défaut réel de l'ancien seuil est qu'il n'est pas lisible sans connaître `q` ; la correction de l'auteur est
  donc nécessaire pour **certifier**, pas pour **garantir**.

## 5. Verdict

* **A0, A1–A3 : réussis** (identités compilées, 0 lecture certifiée fausse, jumeau exact).
* **C : la correction de l'auteur est confirmée** (indices Tour/miroir distincts hors ligne, écart dans {−1, 0, 1}) ;
  l'information radiale des indices est mesurée et décroît en 1/T ; aucune conclusion sur β n'en est tirée.
* **B conservation, A4 : négatif.** Aucune loi de conservation géométrique sur série n'est fonction du mot.
* **D : non exécuté ; frontière inchangée** : la contradiction reste réduite aux deux bornes de
  `grammar_operator_two_lemma_closes`, aucune démontrée. RH non démontrée ; rien n'exclut un zéro OFF.

Prochaine étape non présumée : puisque la série lit le mot exactement par la fréquence et que l'information radiale
vit dans les valeurs et amplitudes (exactes) et non dans les indices (évanescente), la compatibilité au point de
rencontre doit être cherchée entre le mot certifié (fréquence) et les valeurs signées aux contacts de la même série
(radial), c'est-à-dire sur l'objet `classWeightedCurvature` déjà compilé, sans poser sa borne.
