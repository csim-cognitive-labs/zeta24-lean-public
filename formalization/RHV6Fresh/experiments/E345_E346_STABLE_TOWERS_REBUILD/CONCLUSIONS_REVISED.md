# CONCLUSIONS_REVISED — E345 et E346 reclassées (décision de l'auteur, 2026-10-20)

Décision appliquée : E345 et E346 sont reclassées **expériences exploratoires non concluantes sur la stabilité harmonique**.
Leurs données et identités restent exactes (toutes les valeurs numériques recalculées sont identiques à 1e−9, `results_comparison.csv`) ;
leurs conclusions négatives sur la loi recherchée sont SUSPENDUES. Formule rigoureuse : E345 et E346 n'ont pas trouvé la loi dans
les conditions employées ; elles n'ont pas démontré son absence dans le système des Tours stables.

## Archivés hors des résultats validés (étape 1 du plan fusionné, 2026-10-20)
- Le contrôle de remplacement (§9 d'E345 recalculée) et les neuf paires miroirs fabriquées (§F d'E346 recalculée) : zéros fabriqués, contrôles de méthode seulement ; déplacés dans `archives_controles_fabriques/`. Aucune ligne ci-dessous ne s'appuie sur eux.

## Conservées (identités, théorèmes compilés, mesures sur l'objet C)
- 128 corrections `D_j = 1 + sauts internes − ΔF` ; 640 apports `d_ij` ; `S_i = F_i − F_{i−1}` ; compléments par N (0,446 → 0,011) ; identité de transport `d_ij = ∫ (e^{βu}/u)(−2 cos Tu) du` (quadrature 3e−15).
- Sensibilités `∂d/∂β = −2 Re Δ(x^ρ/ρ)`, `∂d/∂T = 2 Im Δ(x^ρ/ρ)` ; `∂log C_k/∂β = −1/(β²+T²)`.
- Signe de `d_ij` lu par la phase de la densité exacte (623/640) — objet précisé : densité, pas Tour (327/640 avec la phase de `Q`).
- Contacts : pas `π/T` (identité) ; `C_k ≠` extremum de `S` (décalage `arctan(β/T)/T`) ; emboîtement `k ≥ 1` entre Tours ON consécutives (compilé).
- Inverse premiers seuls : 5/5 fréquences à 0,05 ; `β̂` entre 0,507 et 0,545 (profil plat à l'horizon 727) — identification de `T` et de `β` séparées.
- Régimes I–III : mêmes meilleurs couples et mêmes intervalles de `β` (la représentation stable n'ajoute aucune information arithmétique).

## Corrigées
- « Variation d'amplitude de 44 % sous δβ = −0,1 » → variation de l'ENVELOPPE de comptage `x^{δβ}` (0,437/0,438) ; l'amplitude intrinsèque `A = 2/|ρ|` ne varie pas en `u`, le mode normalisé garde module 1 et fréquence T.
- « Contacts synchronisés aux écarts » → les contacts sont les points où `Q` est réel ; les signes des apports suivent la densité de `S` ; deux phases différentes.
- Marges C : `|δβ| = 50,71` ne lisait que la marge vers la Tour suivante ; le même domaine `[2, p_129]` donne 0/220 discriminantes dans les deux sens (verdict inchangé, portée limitée).

## Suspendues (retrait de portée générale)
1. « Aucune loi de collaboration bilatérale n'existe » : NON DÉMONTRÉ. Portée réelle : une régression linéaire `d_center ≈ a d_prev + b d_next` sur l'objet C (R² ≤ 0,02) et, désormais, la même régression sur les modes stables A (R² ≤ 0,13 ; attendu faible pour trois sinusoïdes de fréquences distinctes).
2. « Les contributions voisines ne présentent aucune relation » : limité à cette régression. Relation EXACTE du système stable : dérive de phase linéaire `(T_b − T_a)u + Δφ`, battement `2π/ΔT` (0,91 à 2,50 en `u`) ; transport mesuré : le triplet de signes des modes (phase de densité) égale celui des apports exacts sur 121–123/128 écarts.
3. « Les contacts ne permettent pas de discriminer les régimes » : limité aux 220 marges et aux contraintes examinées (`abs_log_radialFactor_le`, `parameter_grid_admissible`).
4. « La stabilité ON ne peut pas être transmise » : NON ÉTABLI par ces expériences. (La comparaison des neuf paires miroirs fabriquées est archivée : elle ne vérifie que des identités déjà compilées, `mirror_modes_same_frequency`.)

## Invalidées
- Toute lecture d'une figure en abscisse `x` comme preuve d'une « fréquence qui évolue » ou d'une « amplitude qui se dilate » : effet de coordonnée (figure 0).
- La somme des modes normalisés comme reconstruction de `J0` : non (résidu 0,262 contre 0,236 ; `modes × √x/log x` 0,236 = approximation asymptotique seulement) ; seule la contribution exacte entre dans l'identité (règle D).

## Portée du système stable (challenge du 2026-10-20, compilé)
Un déplacement radial ne change la Tour normalisée que par une phase constante (`normalizedMode_radial_shift_is_constant_phase`) : le système stable identifie `β` par la translation des contacts (inversion compilée) mais ne la contraint pas (tout jeu de contacts admissible est satisfait par toute `β ∈ ]0, 1/2]`, `parameter_grid_admissible`). Le transport des signes 121–123/128 est lu avec la phase de la densité (objet exact), pas avec celle de `Q` : il compare deux lectures du même objet exact. Le chaînon manquant du but `:854` (reconstruction ⟶ contacts du pas sortant figé) n'est touché par aucune relation de ce dossier ; voir `../E348_InequalityCandidates/`.

## Correction du verdict d'E346 (audit externe collé par l'auteur, 2026-10-20 ; `../E346_BilateralHarmonicRaccord/CORRECTION_VERDICT_20261020.md`)
La suspension ci-dessus ne suffisait pas : la conclusion générale d'E346 (« aucune contrainte examinée ne réduit l'ensemble des
continuations ») est RETIRÉE comme trop forte. « E346 n'a identifié aucun critère discriminant parmi ceux testés » n'implique pas
« les continuations OFF satisfont toutes les contraintes arithmétiques et géométriques » ; la seconde demanderait une démonstration
de compatibilité globale que ni E345 ni E346 n'ont fournie. Réfuté réellement : la loi LINÉAIRE entre voisins (R² = 0,003–0,020),
la discrimination par les 220 marges de contacts, la sélection par ajustement fini sur une grille (seuil 5 %, horizon 727, complément
non borné, trois contraintes géométriques partielles). Non établi : l'admissibilité des continuations OFF authentiques ;
l'impossibilité d'une loi collective reliant l'annulation du miroir à la stabilité de la reconstruction ; une contrainte conjointe
`𝒞(apports exacts, contacts, succession canonique, fond) ≥ 0` n'a pas été testée. Propriété exploitable non exploitée : la position
radiale est fortement visible dans les apports exacts (623/640 fenêtres modifiées de plus de 20 % sous δβ = −0,1, par l'enveloppe
de comptage) et faiblement dans les contacts ; il manque une valeur imposée indépendante. Côté Lean : `hImposedBreak`, `hImposedNext`,
`hGapSync` sont des identités ; `imposed_contribution_eq` exprime chaque contribution par le reste des contributions authentiques, ce
n'est pas une détermination indépendante depuis les seuls premiers ; le théorème de raccordement qui tirerait une contrainte
supplémentaire n'a été ni formulé ni prouvé.

## Suite de la recherche, uniquement depuis les résultats validés
1. Chercher la loi de raccordement bilatéral DANS le système stable : objets `Q_i` (module 1, fréquence `T_i`, phase `−arg ρ_i`) et contacts `C_{i,k}` ; les seules relations exactes connues sont la dérive de phase linéaire et le pas `π/T_i` ; une loi candidate doit être écrite sur ces objets.
2. Démontrer son transport vers les contributions exactes par la conversion `d_ij = ∫ (e^{βu}/u)(−2 cos Tu) du` (identité) ; mesurer le transport (121–123/128 pour les signes) avant toute conclusion.
3. Toute loi candidate doit être fausse pour la paire miroir `(β, 1−β)` à même fréquence et ne doit pas être une forme quantifiée ⟺ RH (`amplitudeStable_law_iff_riemannHypothesis`, `no_sameHeight_iff_riemannHypothesis`).
4. Aucune insertion ni remplacement de zéro ; aucune normalisation dans les études radiales ; abscisse `u` pour toute figure de Tour.
