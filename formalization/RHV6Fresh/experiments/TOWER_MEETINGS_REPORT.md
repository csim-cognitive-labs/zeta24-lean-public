# Rapport — rencontres entre Tours sur l'axe réel (E426, `Terminal/TowerMeetings.lean`, 2026-11-03)

## 0. Où sont toutes les analyses avec les contacts (index)
| Étape de la chaîne | Module compilé (isolé) | Expérience | Rapport |
|---|---|---|---|
| Tours → contacts réels (valeurs signées, alternance, inversion tangentielle, entrelacement) | `ContactRealValue.lean` (32 décl.) | E420–E423 (`E420_ContactRealValues`, `E421_ContactInterleaving`, `E422_CollectiveRealValueAtContacts`, `E423_OnOffContactDisplacement`) | `CONTACT_REAL_VALUE_REPORT.md`, §19.38 |
| Lecture croisée entre Tours successives aux contacts (amplitudes croisées, phases relatives, paire miroir) | `SuccessiveContactConstraints.lean` (24 décl.) | E424 (`E424_E425_SuccessiveContacts`) | `SUCCESSIVE_CONTACT_REPORT.md`, §19.39 |
| **hors route** (sauts d'étapes) : premier de même rang vs contacts ; cran OFF/ON ; instanciations porteur OFF | idem (§ OffCarrier) | E425 | note de correction en tête de `SUCCESSIVE_CONTACT_REPORT.md` |
| **Points de rencontre entre Tours** (A coïncidences de contacts, B rencontres de valeurs, C succession / cassure) → raccordement aux écarts | `TowerMeetings.lean` (27 décl.) | E426 (`E426_TowerMeetings`) | ce rapport, §19.40 |

## 1. Les trois objets de l'auteur, compilés
* **A. Coïncidence de contacts** : `contactsCoincide_iff` (relation exacte des abscisses logarithmiques) ;
  `contactsCoincide_not_meeting` : **jamais une rencontre de valeurs** à même position radiale et hauteurs distinctes.
* **B. Rencontre de valeurs** (`towerMeeting`) : `unit_difference`, `unitMeeting_iff` : pour les trajectoires unitaires,
  deux réseaux exacts, lent (`slowMeetingLog`, pas 2π/(T₁−T₂)) et rapide (`fastMeetingLog`, pas 2π/(T₁+T₂)) ;
  `gap_of_slowMeetings` : **l'écart est relu exactement dans deux rencontres lentes consécutives** ; `sum_of_fastMeetings` ;
  `slowMeetingLog_zero_pos/_lt` : la rencontre lente d'indice 0 est collée à l'abscisse 1 ; `towerMeeting_iff_same_radial`,
  `towerMeeting_of_unitMeeting_iff` : la rencontre brute est déplacée du réseau unitaire sauf aux passages par zéro.
* **C. Succession / cassure** : `slowMeetings_coincide_iff` (coïncidence des rencontres lentes de deux paires voisines ⟺
  relation exacte entre les deux écarts consécutifs et les phases) ; `gap_of_slowMeetings_at_primeGap` : si deux rencontres
  lentes consécutives tombent aux bouts d'un écart premier (la seconde au point de rencontre), l'écart des zéros vaut 2π sur
  la longueur logarithmique de l'écart premier — énoncé conditionnel, hypothèse explicite, jamais posée.

## 2. Ce que la mesure dit (E426, détails dans `E426_TowerMeetings/RESULTS.md`)
1. Identités retrouvées à l'arrondi (10⁻¹⁶ ; jumeau mpmath 10⁻¹⁰ aux hauteurs 10⁵ et 10⁶).
2. La première rencontre lente de deux zéros consécutifs est à x₁ ≈ T/2π en médiane (rapport u₁/log(T/2π) = 1,03–1,04
   dans toutes les bandes), avec la dispersion des écarts.
3. Près de chaque rencontre lente la géométrie brute est invariante en hauteur : deux racines disparaissent, la racine
   voisine est déplacée d'environ 0,6 pas rapide et porte une valeur non nulle ; loin des rencontres lentes, les
   rencontres brutes se collent au réseau rapide quand la hauteur croît. **Influence des hautes hauteurs** : elle
   simplifie le bulk (rapide pur) et laisse intacte la structure au rendez-vous lent.
4. Cassure : la rencontre lente suivante se place sur le réseau précédent selon le rapport des écarts consécutifs ; 0
   coïncidence exacte ; rien au-delà de la statistique des rapports.
5. Raccordement aux écarts premiers : équiréparti et indiscernable du jumeau de densité ; aucune relation paire à paire.

## 3. Ce que cela ne dit pas
Aucune contrainte radiale ; aucune exclusion OFF ; RH non démontrée. Le raccordement « rencontre lente ↔ écart premier »
n'existe que comme énoncé conditionnel compilé et n'est pas réalisé par les données (0 coïncidence).

## 4. Suite possible, non présumée porteuse
* Rencontres **collectives** au sens strict (trois Tours consécutives, même valeur) : système de deux équations, à compiler
  comme condition exacte avant toute mesure.
* Rencontres lentes de paires **non consécutives** (n, n+k) : réseau de pas 2π/(T_{n+k} − T_n), lecture des écarts cumulés.
