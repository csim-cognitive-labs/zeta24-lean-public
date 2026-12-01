# Contacts zéro-only : port et frontière d'authenticité

> Rapport historique sous le contrat antérieur à `b67c8620`.
> La dernière instruction autorise désormais zéro → occurrence M9 → floor → contacts.
> La frontière C décrite ci-dessous est levée pour ce nouveau contrat par
> `Tower/M9AuthenticContacts.lean`. Voir `M9_AUTHENTIC_CLOSURE_20260920.md` pour
> le statut actuel. Le sélecteur origine 2 reste un contrôle, jamais le producteur actif.

HEAD au début de la reprise : `5879a960524fa888bffee73cf957766c4cc133c3`.
Corrections intégrées par fast-forward : `ddb3d538`, puis
`1be1b403b5f0105d0a2e1ac480f00fea9f55b0bb`.
Les modifications Lean de cette session restent dans le workspace, non commitées.
Les maîtres sémantique et mathématique n'ont pas été modifiés.

## Résultat construit

`RHV5Fresh/Tower/ZeroOnlyContacts.lean` porte le sélecteur historique RHV2.
`thresholdStateFromZero : (z : TUpperNonTrivialZetaZero) → TTrueHarmonicTowerState z`
ne reçoit que le vrai zéro. Les seuls champs de données sont les deux incidences
calculées ; les champs de lois sont prouvés. L'adresse est privée et calculée :

```text
z → beta = Re z, T = Im z
  → phi = arctan(T/beta)
  → threshold = (T log 2 - phi)/pi
  → ceil_nat(max(0, threshold)), converti en entier (privé)
  → C- = exp((phi + address*pi)/T)
  → C+ = exp((phi + (address+1)*pi)/T)
  → décodage T, beta, support complexe de z
```

La constante réelle `2` est utilisée comme seuil. Aucun test de primalité,
comptage, occurrence, rang premier ou M9 n'intervient dans ce producteur.
La règle est la première incidence **non négativement indexée** atteignant 2,
conformément au `max 0` historique ; aucun indice externe n'est reçu.

| Propriété | Déclaration produite |
|---|---|
| Deux incidences successives | `thresholdContactMinus_eq_incidence`, `thresholdContactPlus_eq_nextIncidence` |
| Largeur et logarithme du quotient | `threshold_width`, `threshold_log_ratio` |
| Hauteur exactement récupérée | `threshold_recover_height` |
| Loi tangentielle et beta récupéré | `threshold_tangent`, `threshold_recover_beta` |
| Même membre | `threshold_recovers_member` |
| Span relu égal à 1 | `threshold_decoded_span` |
| Unicité sous la règle explicite | `thresholdState_unique_under_selector`, `thresholdSelector_exists_unique` |
| Contacts ≥ 2 | `thresholdContactMinus_ge_two`, `thresholdContactPlus_ge_two` |
| Minimalité de la règle | `thresholdContactMinus_minimal` |

`PThresholdSelected` décrit exactement la règle calculée, pas une authenticité
supposée. Son existence et son unicité sont prouvées, sans hypothèse scientifique.
On ne prouve pas l'unicité de tous les habitants de `TTrueHarmonicTowerState z`.

## Comparaison des producteurs : dépendances réelles

Chemins Lean historiques relatifs à `formalization/` ; chemins expérimentaux
relatifs à `research/`. Les classifications portent sur les corps, pas les noms.

| Source | Graphe inputs → sélection → contacts | Classe | Portée |
|---|---|---|---|
| `rh_gap_criterion/RiemannHypothesisProof/RHV2TrueContacts.lean` | vrai membre → `(beta,T)`, seuil 2 → plafond tronqué à 0 → incidences successives | `ZERO_ONLY` | Round-trip ; aucune identification à SAME EVENT |
| `rhv3_lean/RHV3Lean/Objects/CanonicalTrueTowerState.lean` | même formule → mêmes contacts | `ZERO_ONLY` | Définitionnellement égal au nouveau port ; contrôles de cellule vide également présents |
| `rh_gap_criterion/RhGapCriterion/TrueZeroTangentContactGeometry.lean` | vrai membre + `k` + span → `trueZeroTangentContact`, `trueZeroTangentStageRight` | `ARBITRARY_K_FAMILY` | Tangente et largeur ; pas de sélection authentique |
| `rhv3_lean/RHV3Lean/Objects/HarmonicTower.lean` | vrai zéro → phase/hauteur ; `k` externe → `rTowerIncidence` | `ARBITRARY_K_FAMILY` | Tour entière et conservation de la source |
| `rhv3_lean/RHV3Lean/Objects/ContactsAndCell.lean` | zéro + fenêtre fournie → contacts → cellule/inversions | `ARBITRARY_K_FAMILY` | Certificats conditionnés aux données fournies |
| `RHV5Fresh/RHV5Fresh/Tower/TowerOfTrueZero.lean` | zéro → famille entière ; contrôle `betaTContactState` fixe 0,1 | `ARBITRARY_K_FAMILY` / `ZERO_ONLY` de contrôle | La paire de base n'est pas déclarée authentique |
| `RHV5Fresh/RHV5Fresh/Tower/EffectiveContact.lean` | état S fourni → projections C-,C+ → décodage/cellule | `DERIVED_ONLY` | Ne produit pas S depuis z |
| `RHV5Fresh/RHV5Fresh/Tower/AuthenticAddress.lean` | zéro + adresse externe → paire adressée | `ARBITRARY_K_FAMILY` | L'import M9 n'est pas un sélecteur dans ces corps |
| E41 `prime_zero_inverse_certification_20260825/run_experiment.py` | pivots fixés + données E38 → contacts reçus/inversion ; fonction `contact` reçoit un indice | `PRIME_DEPENDENT_CONTROL` / `DERIVED_ONLY` pour l'inversion | Ne fournit pas un producteur authentique zéro-only |
| E44 `e44_full_quartet_15_heights_20260825/run_e44_full_quartet_15.py` | beta,gamma,stage,branch → `forward_contacts` ; protocole supérieur fixe stage=1,branch=0 | `ARBITRARY_K_FAMILY` | Contrôle à origine choisie ; la formule générale stage≠1 n'est pas celle du span corrigé E45 |
| E45 `e45_corrected_tower_three_prime_gap_audit_20260901/run_experiment.py` | hauteurs E44 + pivot E41 → `floor((T log pivot - phase)/pi)` → C-,C+ | `PRIME_DEPENDENT_CONTROL` | Stage 1 élémentaire ; recherche ultérieure du premier span à trois premiers |
| E60 `e60_singleton_center_off_collision_20260902/run_experiment.py` | tableau figé `(n,T,pivot,k)` E45 → contacts ; pivot → premier span de capture commune | `PRIME_DEPENDENT_CONTROL` | Les beta OFF du script sont explicitement contrefactuels, pas des zéros certifiés |
| E61 `e61_tower_rotation_prime_gap_20260902/run_experiment.py` | résultats E45 : k,C- → C+ à k+1 → lecture du premier/rotation | `DERIVED_ONLY` | Dépendance au pivot héritée d'E45 |
| E65 `e65_true15_event_contacts_chebyshev_20260913/run_analysis.py` | C- figé E45 + T → C+ = C- exp(pi/T) → comptage | `DERIVED_ONLY` | « TRUE-ZERO-ONLY dataset » n'efface pas la provenance de C- |
| E67 `e67_historical_cell_recovery_20260919/run_recovery.py` | E60.ROWS, pivot q → floor et ceil-1 → comparaison des incidences | `PRIME_DEPENDENT_CONTROL` | Égalité d'encodage au même pivot, pas élimination du pivot |

E69/E70 ne sont pas disponibles dans les chemins et historiques recherchés.
L'utilisateur a demandé de poursuivre sans eux ; aucun résultat ne leur est attribué.

`n` est le rang du zéro dans l'ordre des vrais zéros. Les tableaux numérotent
les observations de 1 à 15 ; `nZeroSourceIndex` dans Lean compte les prédécesseurs
et est à origine 0. `k` est une période tangentielle, jamais ce rang. `m` est le
span, fixé à 1 dans le port et récupéré depuis la largeur.

## Identification historique et portée scientifique

Dans `RHV5Fresh/Diagnostics/ThresholdSelectorScope.lean` :

```lean
theorem thresholdState_eq_historical (z : TUpperNonTrivialZetaZero) :
    thresholdStateFromZero z = canonicalTrueTowerState z := rfl
```

Cette égalité certifie le port RHV3 de la formule RHV2 ; ce n'est pas une égalité
avec les contacts expérimentaux. Le projet RHV2 historique a une autre version
de Lean ; ses objets ne sont pas importés directement dans RHV5.

La lecture après sélection est possible. Cependant le théorème historique
`thm_canonicalCell_foundCount_eq_zero_of_height_large` donne, sur un vrai zéro z :

```text
2*pi ≤ log(3/2)*T(z)
  → cellule du sélecteur vide de premiers
  → l'occurrence M9 du membre n'appartient pas à cette cellule.
```

Ces conséquences sont compilées sous les noms `thresholdCell_empty_of_height`
et `threshold_does_not_capture_M9_of_height`. La borne de hauteur est explicite
dans ces diagnostics ; elle n'est pas une prémisse ajoutée à un terminal RH.

Le premier raccord concret examiné, correspondant à la capture de l'ancre
historique `PMemberAnchorLandsInOwnCell`, aurait le type exact :

```lean
∀ z : RHV3Lean.TUpperNonTrivialZetaZero,
  (RHV5Fresh.thresholdStateFromZero z).contactMinus <
      (RHV5Fresh.memberMZOccurrence z : ℝ) ∧
    (RHV5Fresh.memberMZOccurrence z : ℝ) ≤
      (RHV5Fresh.thresholdStateFromZero z).contactPlus
```

Cet énoncé est seulement vérifié comme TYPE (`#check`), pas déclaré théorème,
axiome ou hypothèse. Il est exclu pour chaque membre satisfaisant la borne de
hauteur ci-dessus. Il ne peut donc servir de raccord supposé au nouveau port.
Le contrat complet d'événement géométrique terminal n'a pas de prédicat
intrinsèque déjà construit permettant de prouver une autre identification.
Le décodage du membre et la minimalité au seuil 2 ne fournissent pas cette loi
du voyage terminal. M9 reconstruit l'histoire première ; il ne localise pas
rétroactivement les contacts de la cellule choisie.

La première frontière restante est C : **sélecteur zéro-only construit →
identification à l'événement authentique requis**. Ce n'est plus l'existence
d'un état calculé ni son round-trip. Aucune fermeture OFF/RH n'est revendiquée.

## Contrôle numérique séparé

Sur les 15 hauteurs enregistrées dans E45, le calcul à 80 chiffres donne :

```text
k_seuil = [3,5,6,7,7,8,9,10,11,11,12,12,13,13,14]
k_E45   = [4,10,14,22,26,33,37,42,50,53,60,66,70,74,81]
égalités = 0/15
```

Au premier point, les contacts du seuil sont environ `(2.17148, 2.71196)` ;
le contact gauche E45 vaut environ `2.71196`. Ce calcul n'est pas une preuve
Lean sur les vrais zéros et n'alimente aucun théorème.
Résultats détaillés : `audits/continuous-chain/threshold-vs-e45.json`.

## Vérifications reproductibles

```sh
lake build RHV5Fresh.Tower.ZeroOnlyContacts
lake build RHV5Fresh.Diagnostics.ThresholdSelectorScope
lake build RHV5Fresh.Diagnostics.ZeroOnlySelectorAudit
lake build
```

`ZeroOnlySelectorAudit.lean` affiche signatures, corps du producteur et axiomes,
et parcourt la clôture transitive type + corps, y compris les constantes privées.
Les seules adresses rencontrées par le port sont celles calculées depuis z.
Le contrôle interdit les dépendances scientifiques premières, rangs, M9,
occurrences, comptage, fenêtres, chainState et receptionState.
Résultat : 52 681 constantes, aucune dépendance interdite ; axiomes
`propext`, `Classical.choice`, `Quot.sound` uniquement.

Les fichiers de production/audit ajoutés n'ont aucun trou de preuve et aucun
nouvel axiome. Le scan du corpus hors dépendances `.lake` trouve zéro `sorry`
dans RHV5 et RHV3, mais un `sorry` préexistant dans
`rhv4_lean/RHV4Lean/Pending/ExperimentalInterMemberPiOverT.lean` ; il n'est pas
importé par le producteur ni utilisé pour ses preuves. Aucun `admit` ni
déclaration `axiom` dans les cinq projets Lean.
