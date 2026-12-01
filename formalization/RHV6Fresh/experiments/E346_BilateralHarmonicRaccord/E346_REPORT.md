# E346 — Raccordement harmonique bilatéral des Tours (2026-10-20)

Mission de l'auteur : découvrir une loi indépendante reliant les corrections premières exactes, les contributions
individuelles des zéros, leurs phases, leurs contacts et le complément spectral ; déterminer si les cinq fréquences
retrouvées par E345 peuvent être prolongées arbitrairement ou si la grammaire première impose une compatibilité
bilatérale rigide entre Tours successives. Aucun Lean modifié ; but `:854` inchangé.

Producteur : `e346_bilateral_raccord.py` (33 s). Entrées : les sept CSV, `results.json` et les fonctions d'E345,
consommés tels quels et recalculés indépendamment (non-régression à 5e−10 sur les 128 `D_j`, les 640 `d_ij`, les
compléments et les 231 contacts). Les contributions authentiques d'E345 sont immuables ; les candidats OFF de la
section F sont des configurations distinctes, jamais substituées aux données de référence.

Bilan (producteur relancé le 2026-10-20 après correction du verdict) : 4 PASS (non-régression), 5 IDENTITÉ, 2 THÉORÈME COMPILÉ, 9 MESURE,
1 CONTRE-EXEMPLE (à la loi LINÉAIRE entre voisins seulement), 1 ZÉROS FABRIQUÉS (archivé, sans énoncé sur zêta), 1 CONJECTURE OUVERTE.
**Verdict corrigé (2026-10-20, `CORRECTION_VERDICT_20261020.md`)** : résultat négatif sur des tests DÉTERMINÉS (raccordement
linéaire entre voisins, marges de contacts, ajustement fini sur grille) ; aucune inégalité indépendante excluant le gel n'a été
produite ; ni l'admissibilité des continuations OFF authentiques ni l'impossibilité d'une loi collective ne sont établies. La
phrase antérieure « aucune contrainte examinée ne réduit l'ensemble des continuations » est RETIRÉE (trop forte).

## 1. Objet : le vecteur de raccordement par écart

Pour chaque écart `I_j = [p_j, p_{j+1}]` le registre `V_j = (D_j, d_{1,j}…d_{5,j}, R_{>5,j}, Φ_{1,j}…Φ_{5,j}, C_j)` est
conservé (`sensitivity_table.csv`, `triplet_register.csv`, `contact_margins.csv`). L'identité `D_j = Σ_i d_{i,j} + R_{>5,j}`
est tenue pour un contrôle (statut IDENTITÉ : c'est la définition du complément), jamais pour la loi.

## 2. E346-A — conservation exacte et sensibilité des contributions

| Résultat | Statut | Valeur |
|---|---|---|
| `∂d_ij/∂β = −2 Re[x^ρ/ρ]_{p_j}^{p_{j+1}}`, `∂d_ij/∂T = 2 Im[x^ρ/ρ]_{p_j}^{p_{j+1}}` | IDENTITÉ (`countingGapTerm_radial_hasDerivAt` : la dérivée radiale de la contribution de comptage est le terme de Tour) | écart aux différences finies 5,8e−9 |
| `∂ log C_k/∂β = −1/(β² + T²)`, indépendant de `k` | IDENTITÉ (`abs_log_radialFactor_le`) | Z1 −5,0e−3 … Z5 −9,2e−4 |
| sensibilité relative des apports `|∂d/∂β|/|d|` (médiane) | MESURE | 5,77 (≈ log x), soit 3609 fois celle des contacts |
| déplacement fini `δβ = −0,1` : variation relative médiane des apports | MESURE | 0,438, dont amplitude 0,437 et phase/contacts 0,000 |
| déplacement des contacts pour le même `δβ` | MESURE | `log λ ≤ 5,0e−4` |
| fenêtres où `δβ = −0,1` change l'apport de plus de 20 % | MESURE | 623/640 |

Les trois phénomènes sont séparés : pour un déplacement radial, l'apport de comptage change par son **amplitude**
(facteur `x^{δβ}`), la part de phase est nulle au premier ordre (la phase `T log x` ne dépend pas de `β`), et les contacts
ne bougent que de `log λ`, mille fois moins. **Test décisif** : la lecture de comptage voit un déplacement radial que les
contacts ne voient pas, dans toutes les fenêtres. Mais ce qu'elle voit est la valeur de `d_ij(β)`, une fonction de
`(β, T)` et des deux bornes : la sensibilité mesure, elle ne contraint pas. Une contrainte exigerait une valeur imposée de
`d_ij` indépendante du zéro, c'est-à-dire une borne du complément (§5).

## 3. E346-B — collaboration bilatérale sur trois Tours

Registre complet par triplet (`triplet_register.csv` : contribution centrale, voisines, phases, contacts avant/après,
changements de signe, complément hors triplet). Relation recherchée : `d_center ≈ a·d_prev + b·d_next`.

| Triplet | R² authentique | non voisins (Z1Z3Z5) | ordre permuté | synthétique (médiane sur 50 familles) |
|---|---|---|---|---|
| Z1Z2Z3 | 0,003 | 0,020 | 0,017 | 0,013 |
| Z2Z3Z4 | 0,010 | 0,020 | 0,001 | 0,011 |
| Z3Z4Z5 | 0,020 | 0,020 | 0,014 | 0,016 |

Statut CONTRE-EXEMPLE : aucune relation entre voisins au-delà de ce que trois sinusoïdes de fréquences distinctes donnent
(le maximum synthétique 0,954 n'apparaît que pour deux fréquences presque confondues). Chaque `d_ij` est une fonction de
`(β_i, T_i, p_j, p_{j+1})` seuls (IDENTITÉ, `prime_gap_contributions_determine_point`) ; `B_ij` est la somme de trois telles
fonctions ; la « collaboration » est l'interférence des phases, pas une relation entre voisins. Les figures d'E345 restent
les références ; la figure B ajoute la phase et la sensibilité radiale synchronisées.

## 4. E346-C — contacts bilatéraux et fenêtres premières

220 marges `m⁻_{i,k} = log C_{i,k} − log C_{i+1,k}`, `m⁺_{i,k} = log C_{i−1,k} − log C_{i,k}` calculées aux indices
`k ≥ 1`, domaine exact de `windingNested_of_onLine` et de `towerRoomAtInfinity` (`contact_margins.csv`). Comparées à la
sensibilité radiale `1/(β² + T²)`, elles donnent le déplacement radial linéarisé qui fermerait la marge :

- plus petite marge : `|δβ| = 50,7` nécessaire, soit cent fois la bande entière ;
- fenêtres discriminantes à `|δβ| < 1/2` : **0/220** (THÉORÈME COMPILÉ : `abs_log_radialFactor_le`, et
  `parameter_grid_admissible` : toute `β ∈ ]0, 1/2]` satisfait les contacts) ;
- décalage des contacts entre un membre bas et son miroir à même hauteur : 5e−5 à 2e−3 (IDENTITÉ), très inférieur à toute
  marge entre hauteurs distinctes.

La carte demandée est donc uniforme : aucune fenêtre de contacts n'est discriminante. Aucun indice de contact n'est
traité comme donnée indépendante de la Tour.

## 5. E346-D — complément spectral sous contrôle

`R_{>N}(W) = D(W) − Σ_{i≤N} d_i(W)` par fenêtres de `W = 1, 2, 4, 8, 16` écarts consécutifs et `N = 5, 10, 50, 300, 1000,
5000` (`complement_windows.csv`, figure D). Trois objets strictement séparés :

1. **Complément mesuré** (MESURE) : RMS par écart 0,446 → 0,271 → 0,011 pour N = 5, 50, 5000 ; par fenêtre de 16 écarts
   0,554 → 0,287 → 0,0087 ; différences entre fenêtres adjacentes 0,73 (N = 5) à 0,020 (N = 5000), corrélation lag-1 −0,33
   après 5 zéros ; jamais nul. Un résidu obtenu en soustrayant les vrais zéros n'est pas un certificat.
2. **Borne indépendante disponible** : AUCUNE dans le canal de comptage (CONJECTURE OUVERTE). La formule explicite de `J`
   n'est pas compilée (`CountingExplicitFormula` nommée) ; l'enveloppe par zéro `2p^{β−1}g/log p` ne décroît pas en `T`
   (somme divergente, colonne `envelope_sum_5_to_5000`). Dans le canal lissé la seule borne compilée est
   `localHeightResidual_bound`, d'exposant 1, valable pour toute famille (`tail_bound_any_family`).
3. **Hypothèses nécessaires** à une borne discriminante : exposant `< 1/2 + d` sur la queue, c'est-à-dire une bande sans
   zéro contenant le miroir du candidat (force de RH quantifiée).

Les différences entre fenêtres adjacentes ne font apparaître aucune contrainte collective invisible sur un seul écart.

## 6. E346-E — inversion avec contraintes bilatérales (`admissibility.csv`, figure C)

Seuil explicite et non optimal : une cellule `(β, T)` est admissible si son coût ne dépasse pas celui du meilleur candidat
de plus de 5 % de la réduction obtenue (`coût ≤ best + 0,05 (base − best)`). Grille `T ∈ [2, 70[` pas 0,1, `β ∈ [0,05, 0,95]`
pas 0,025 (25 160 cellules).

| Régime | Données | meilleur `(T̂, β̂)` | cellules | `β` admissibles à `T̂` | vallées |
|---|---|---|---|---|---|
| I | 128 `D_j` | (14,20 ; 0,475) | 9 | [0,400 ; 0,525] | 2 |
| II | 384 niveaux | (14,10 ; 0,525) | 4 | [0,475 ; 0,550] | 1 |
| III écarts, Z1 donné → Z2 | 128 `D_j` − Z1 | (27,70 ; 0,425) | 13 | [0,350 ; 0,475] | — |
| III écarts, Z2 donné → Z3 | | (25,10 ; 0,475) | 6 | [0,400 ; 0,525] | — |
| III écarts, Z3 donné → Z4 | | (30,40 ; 0,400) | 25 | [0,325 ; 0,450] | — |
| III écarts, Z4 donné → Z5 | | (32,90 ; 0,500) | 5 | [0,450 ; 0,550] | — |
| III niveaux, Z1 → Z2 | 384 niveaux − Z1 | (21,00 ; 0,525) | 4 | [0,475 ; 0,550] | 3 |
| III niveaux, Z2 → Z3 | | (25,00 ; 0,525) | 4 | [0,475 ; 0,550] | 3 |
| III niveaux, Z3 → Z4 | | (30,40 ; 0,500) | 8 | [0,450 ; 0,550] | 5 |
| III niveaux, Z4 → Z5 | | (32,90 ; 0,550) | 5 | [0,475 ; 0,575] | 3 |

Lecture : les 384 niveaux intérieurs lèvent l'ambiguïté de fréquence du régime par écarts (Z2 : 27,7 contre 21,0) ; la
fréquence du zéro suivant est identifiée à 0,05 près dans les quatre continuations engagées ; **l'intervalle de `β`
admissible à cette fréquence reste de largeur 0,10 à 0,125** à l'horizon 727 (profil plat déjà vu en E345 §8).

Contraintes indépendantes ajoutées au régime III par écarts : hauteur qui monte (`passage_height_le`), côté haut exclu
(`passage_entry_radial_le_half`), emboîtement des contacts `k ≥ 1` sous la Tour précédente (`towerRoomAtInfinity`). Elles
retirent les cellules de hauteur plus basse et de côté haut (13 → 10, 6 → 5, 25 → 22, 5 → 3) et l'emboîtement est
satisfait par **toutes** les cellules restantes (10/10, 5/5, 22/22, 3/3) : **l'intervalle de `β` à `T̂` est inchangé**.
Statut MESURE (corrigé le 2026-10-20, anciennement « CONTRE-EXEMPLE ») : les TROIS contraintes testées, sur cette grille finie,
à ce seuil de coût (5 %) et à cet horizon (727), ne retirent aucune cellule basse. Une cellule admissible de cette grille n'est pas
une continuation mathématiquement admissible de zêta : le complément n'est pas borné indépendamment et ces trois contraintes ne
sont qu'une partie des conditions de la chaîne canonique.

## 7. E346-F — gel et paires miroirs OFF hors des hauteurs certifiées (`off_pairs.csv`)

Neuf paires `ρ = β + iT`, `ρ* = 1 − β + iT`, `T ∈ {17,5 ; 30,3 ; 44,4}` (à plus de 0,05 de toute hauteur publiée ; jamais à la
hauteur d'un ON), `β ∈ {0,3 ; 0,4 ; 0,45}`. Pour chacune : apports, phases, contacts, marges bilatérales, décalage des deux Tours.

- Gel géométrique : même pas `π/T`, contacts translatés l'un de l'autre de 5e−5 à 1,3e−3 (THÉORÈME COMPILÉ,
  `low_arrival_freezes_cascade`) ; traité comme un fait du modèle, pas comme une contradiction.
- Marges aux deux Tours ON voisines à `k = 1` : 0,003 à 0,045, toutes positives : chaque paire est admise par tous les
  contrats de contacts.
- Apports de la paire : RMS 0,187 à 0,363 ; écart au double ON de même hauteur 6,6e−3 à 0,130 (paire en `d`, ordre `d²`).
- Défaut d'insertion (0,187 …) et de remplacement du ON voisin (0,154 …) : contrôles de non-correction
  (`insertTwo_not_reconstruct`, aveugle à `β` ; `replacement_not_reconstruct`), **pas** des exclusions d'un OFF authentique.

Statut corrigé (2026-10-20) : zéros FABRIQUÉS, archivés hors des résultats validés (règle de l'auteur, 2026-10-15 ;
`../E345_E346_STABLE_TOWERS_REBUILD/archives_controles_fabriques/`). Ils ne portent aucun énoncé sur zêta : ni « le gel est
admis » ni « le gel est exclu ». Seul reste le constat limité : aucune des contraintes examinées dans cette section n'a fourni
d'inégalité indépendante contre le gel.

## 8. E346-G — lois candidates et confrontation Lean (`candidate_laws.csv`)

| Régularité | Source | (1) non identité | (2) sans supposer ON | (3) contrôles | (4) contrat Lean | Statut | Réduit ? |
|---|---|---|---|---|---|---|---|
| `∂d/∂β = −2 Re Δ(x^ρ/ρ)` | A | non (dérivée de Ei) | toute `β` | — | `countingGapTerm_radial_hasDerivAt` | IDENTITÉ | non |
| signe = `−cos(T log √(p p'))` | E345/A | non (lecture de phase) | toute `β` | 623/640 | `marginal_contribution_re` | IDENTITÉ approchée | non |
| `d_c ≈ a d_p + b d_n` | B | oui | — | R² ≤ synthétique | aucun | CONTRE-EXEMPLE | non |
| marges ≫ déplacement réalisable | C | oui | toute `β` | 60 indices | `abs_log_radialFactor_le`, `parameter_grid_admissible` | THÉORÈME COMPILÉ (aveugle) | non |
| borne indépendante du complément | D | mesure | — | jamais nul | `localHeightResidual_bound` (lissé, exposant 1) | CONJECTURE OUVERTE | non |
| hauteur + côté + emboîtement réduisent l'admissible | E | oui | sans ON | 4 continuations | `passage_height_le`, `passage_entry_radial_le_half`, `towerRoomAtInfinity` | CONTRE-EXEMPLE | non |
| gel exclu par une contrainte arithmétique | F | — | hauteurs égales permises | 9 paires | `low_arrival_freezes_cascade`, `insertTwo_not_reconstruct` | CONTRE-EXEMPLE | non |
| correction + raccordement + complément ⟹ incompatibilité du gel | G | — | — | — | formes quantifiées ⟺ RH | CONJECTURE OUVERTE | cible non atteinte |

## 9. Verdict (corrigé le 2026-10-20 ; texte antérieur retiré, voir `CORRECTION_VERDICT_20261020.md`)

E346 a réfuté plusieurs candidats particuliers de raccordement linéaire, de discrimination par les contacts et de sélection par
ajustement fini. Les tests n'ont produit aucune inégalité indépendante excluant le gel horizontal. Ils n'établissent cependant
ni l'admissibilité des continuations OFF authentiques ni l'impossibilité d'une loi collective reliant l'annulation du miroir à
la stabilité de la reconstruction arithmétique. La forte sensibilité radiale des apports exacts (E346-A) demeure une propriété
exploitable, mais son raccordement indépendant aux contraintes de succession canonique reste à démontrer. Ce que ce dossier
n'a pas testé : une contrainte conjointe `𝒞(apports exacts, contacts, succession canonique, fond) ≥ 0` satisfaite par les
données authentiques et incompatible avec le gel. Aucune insertion ni aucun remplacement n'est compté comme exclusion d'un OFF
authentique ; aucun OFF n'a été placé à une hauteur ON ; les neuf paires de §7 sont des zéros fabriqués, archivés.
