# Correction du verdict d'E346 (audit externe collé par l'auteur, 2026-10-20)

La conclusion générale publiée le 2026-10-20 (« aucune contrainte examinée ne réduit l'ensemble des continuations `(β, T)`
au-delà des identités de reconstruction et des bornes géométriques », « résultat négatif publié avec contre-exemples ») était
TROP FORTE. Elle est RETIRÉE. La distinction qui l'invalide :

- constat établi : « E346 n'a pas identifié de critère discriminant parmi ceux testés » ;
- affirmation NON établie, jamais démontrée par E345 ni E346 : « les continuations OFF satisfont toutes les contraintes
  arithmétiques et géométriques ». Elle demanderait une démonstration de compatibilité globale ; aucun certificat de cette
  nature n'existe (la formule explicite du canal de comptage n'est pas compilée, aucune borne indépendante du complément
  n'a été obtenue).

## 1. Ce qui a réellement été réfuté, test par test

| Test E346 | Résultat | Ce qu'il ne démontre PAS |
|---|---|---|
| B. Régression linéaire entre trois Tours | `R² = 0,003` à `0,020` (= contrôles) | l'absence d'une loi collective non linéaire |
| C. Marges de contacts | 0/220 fenêtres discriminantes | l'absence d'une contrainte utilisant ENSEMBLE amplitude exacte et contacts |
| E. Inversion sur 128 écarts | plusieurs `β` admissibles au seuil choisi | l'existence de véritables zéros OFF compatibles |
| D. Résidu après troncature | aucune borne indépendante de la queue | que la queue puisse compenser n'importe quelle configuration |
| F. Neuf paires miroirs synthétiques | géométrie locale compatible avec les bornes testées | une continuation authentique compatible avec toute la reconstruction ; de plus ce sont des zéros FABRIQUÉS, archivés hors des résultats validés (règle de l'auteur, 2026-10-15) : ils ne portent aucun énoncé sur zêta, ni positif ni négatif |

## 2. L'erreur logique

L'ensemble admissible de §E est construit sur une grille numérique finie, un seuil de coût fixé à 5 % de la réduction
obtenue, un nombre fini de premiers (horizon 727), un complément spectral non borné indépendamment, et trois contraintes
géométriques (hauteur qui monte, côté haut exclu, emboîtement `k ≥ 1`) qui ne représentent qu'une partie des conditions de
la chaîne canonique. Une cellule admissible dans cette grille n'est donc PAS une continuation mathématiquement admissible de
zêta. L'expérience établit uniquement que les filtres sélectionnés n'éliminent pas certaines cellules ; elle ne démontre pas
que ces cellules satisfont les autres contraintes du système.

## 3. Résultat positif sous-exploité (E346-A)

Une variation radiale `δβ = −0,1` modifie de plus de 20 % les apports exacts dans 623 fenêtres sur 640 (variation relative
médiane 43,8 % ; portée précisée par la reconstruction : variation de l'enveloppe de comptage `x^{δβ}`, l'amplitude
intrinsèque du mode normalisé ne varie pas en `u`), alors que les contacts changent de `log λ ≤ 5e−4`. La position radiale
est fortement visible dans les apports exacts et faiblement dans les contacts. Il manque une valeur imposée indépendante pour
transformer cette sensibilité en contrainte : c'est précisément la propriété qui n'a PAS été testée, pas un résultat négatif
sur la possibilité d'un raccordement collectif.

## 4. Le test manquant : la nécessité mutuelle

La liaison demandée par l'auteur est « annulation du miroir ⟷ stabilité collective des signaux ». E346 a étudié apports,
contacts et résidus principalement comme observables SÉPARÉES. Il n'a établi aucune contrainte indépendante de la forme
`𝒞(apports exacts, contacts, succession canonique, fond arithmétique) ≥ 0` satisfaite par les données authentiques et
incompatible avec le gel horizontal ; il n'a pas non plus démontré qu'une telle contrainte ne peut pas exister. Recherche
infructueuse ≠ impossibilité démontrée.

## 5. Verdict corrigé (remplace §9 du rapport)

E346 a réfuté plusieurs candidats particuliers : raccordement linéaire entre voisins, discrimination par les marges de
contacts, sélection par ajustement fini sur une grille. Les tests n'ont produit aucune inégalité indépendante excluant le gel
horizontal. Ils n'établissent cependant ni l'admissibilité des continuations OFF authentiques ni l'impossibilité d'une loi
collective reliant l'annulation du miroir à la stabilité de la reconstruction arithmétique. La forte sensibilité radiale des
apports exacts demeure une propriété exploitable ; son raccordement indépendant aux contraintes de succession canonique reste
à démontrer.

## 6. Conséquence pour Lean (`DemonstrationChain.lean`, but `:854`)

`hImposedBreak`, `hImposedNext`, `hGapSync` sont des identités de reconstruction ; leur présence en contexte ne suffit pas
à contredire `hFrozen`. Cela ne signifie pas que la reconstruction collective est impuissante : le théorème de raccordement
qui en tirerait une contrainte supplémentaire n'a été ni formulé ni prouvé. Erreur à éviter : `imposed_contribution_eq`
exprime chaque contribution à l'aide du reste des contributions authentiques (reste des premiers − part fixe des autres
vrais zéros) ; ce n'est PAS une détermination indépendante de chaque signal à partir des seuls premiers.

Verdict final : E346 est un résultat négatif sur des tests DÉTERMINÉS, pas un résultat négatif sur la nécessité de
l'annulation du miroir. La conclusion générale antérieure est retirée ; les valeurs, identités et tables sont conservées.
