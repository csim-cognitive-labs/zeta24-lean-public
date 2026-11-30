# Plan TimesFM sur la cascade — remplacement intégral d'E377/E378 (Fable, 2026-10-27)

Statut : PLAN SOUMIS AVANT EXÉCUTION. Aucune ligne de `Terminal/DemonstrationChain.lean` n'est modifiée.
E377 et E378 sont RÉFUTÉES par l'auteur (2026-10-27) : aucune de leurs sept questions ne porte sur
l'objet de la clôture. Elles restent dans le dépôt comme trace d'exécution ; aucune de leurs conclusions
n'est réutilisée ici.

## 0. Pourquoi E377/E378 étaient hors sujet (constat, pas excuse)

| Ce qu'E377/E378 mesuraient | Pourquoi c'est hors clôture |
|---|---|
| Prévisibilité du reste `R(x)/√x` sur une grille `u = log x` | Le reste est une somme sur TOUS les zéros jusqu'à l'infini ; il ne dit rien du PROCHAIN zéro, qui est l'objet du pas de cascade. |
| Grammaire mod 6 comme covariable du reste | La grammaire est définie sur les ÉCARTS de premiers consécutifs (états 11/15/51/55) ; son intérêt est sa RIGIDITÉ (alternance stricte, `N15 − N51 ∈ {0, ±1}`), pas sa valeur prédictive sur un reste. |
| Signe des défauts demi-échelle | Le signe change par construction (`1 − 2^{1−ρ}` tourne). Ce qui compte : le BILAN cumulé et sa régularité. |
| Contact supérieur du zéro OFF | L'objet de la clôture est le contact de son MIROIR `z* = 1−β+iT` (lecture `C_lecture`, `secondTowerOf`), pas celui de `z`. |
| « Perturbation spectrale OFF » détectée par anomalie | Notion non définie dans la chaîne. L'objet défini est l'insertion d'un passage miroir horizontal à la rupture, qui consomme deux rangs et gèle le pas. |

## 1. L'objet exact : ce que le but `False` attend

Contexte compilé au point `DemonstrationChain.lean:797` (rien n'est supposé) :

- `hLow` : membre de rupture `z = canonicalMember n`, `β_n < 1/2`, tout l'historique ON.
- `hFreeze` : le pas sortant `z → canonicalMember (n+1)` garde la hauteur ; `interlacingOffset … (k+1) = interlacingOffset … k`
  (décalages `δ_k` CONSTANTS). Sur un pas authentique ON→ON ils sont strictement décroissants
  (`arrival_meetings_inward_by_height`, part `π(1/T_l − 1/T_e) < 0`).
- `hImposedBreak`, `hImposedNext` : contribution de chaque membre imposée par le reste des premiers moins les autres vrais
  zéros, tout `x > 1`.
- `hGapSync` : sur CHAQUE écart premier `[p_k, p_{k+1}]`, le reste des premiers est la somme de tous les vrais zéros.
- `hMirror` : les contacts de `z*` ne coïncident jamais avec ceux de `z` (`β < 1/2`).
- `hProfile` : fibre finie, miroir distinct après la rupture, pas gelé, DÉFICIT DE COMPTAGE ≥ 2 (deux rangs consommés
  par la paire `(z, z*)` à la même hauteur).
- `hGeometricImplication` : SI `Occ(z)·e^{π/T} ≤ p_min(z)` ALORS `C⁺(z) < p_min(z)` ; prémisse non démontrée, et
  fausse génériquement (voir §3.2).
- Identification des rangs : `occurrence z = p_{rang(z)}` (`occurrence_eq_primeAtRank`), `expectedMinimumPrime z = p_{rang(z)+1}`.

Ce qui manque est UNE implication, lue sur les premiers et non sur `β`, que le gel `δ_{k+1} = δ_k` contredit.
Toute expérience du plan est jugée sur sa contribution à cette implication, et à rien d'autre.

## 2. Conversion en temps : l'horloge de la cascade

Le temps n'est ni `u = log x` ni la hauteur `T` : c'est le RANG `n` de la cascade, parce que la rigidité
(`occurrence_eq_primeAtRank`) identifie le `n`-ième zéro au `n`-ième premier, et qu'une insertion horizontale décale cette
identification de deux rangs pour tout le futur (`hProfile`). Toutes les séries sont indexées par `n` (2 001 052 zéros Odlyzko
`zeros6`, SHA `2ef7b752…` ; premiers jusqu'à `p_{2 001 052} = 32 925 739 < 10⁹`, base E327).

| Famille | Série au rang `n` | Objet Lean | Valeur sous gel (monde OFF) |
|---|---|---|---|
| F — fréquence | `f_n = 1/T_n`, `Δf_n = f_{n+1} − f_n`, `δ_k(n) = (φ_{n+1}+kπ)/T_{n+1} − (φ_n+kπ)/T_n` | `cascadeIncrement`, `interlacingOffset` | `Δf = 0`, `δ_{k+1} − δ_k = 0` |
| G — grammaire des écarts | `g_n = p_{n+1} − p_n`, état `s_n ∈ {11,15,51,55}` (`p_n, p_{n+1} mod 6`), bilans cumulés `B_n = N15 − N51`, `A_n = N11 − N55` | `GoodMod6`, `state6`, alternance (`E102`), `G11 − G55` (`ConstraintCorrelation`) | inchangée en valeur, DÉCALÉE de deux rangs |
| C — cellule et contacts | phase `θ_n = frac((T_n log p_n − φ_n)/π)`, marge `m_n = log(p_{n+1}/p_n) − π/T_n`, lecture `r_n = [C⁺_n < p_{n+1}]`, contact miroir `θ*_n` (`φ* = arctan(T/(1−β))`) | `pivotPair`, `lastRayContact`, `secondTowerOf`, `C_lecture` | `θ*_n − θ_n = (2β−1)/(πT²)` (E085 : 0–1/300 lectures changées) |
| H — bilan demi-échelle | `D_n = Σ_{m≤n} sgn·|1 − 2^{1−ρ_m}|·w_m` cumulé par rang, et `E − 4E(x/2)` lu aux occurrences `x = p_n` | multiplicateur `1 − 2^{1−ρ}` | module `|1 − 2^{1−ρ}|` déplacé par `β` : `2^{1−β}` contre `2^{1/2}` |

Deux témoins obligatoires (§8.4) portent sur l'horloge : DÉCALAGE DE RANG (`n ↦ n+2` sur une famille, pas sur l'autre, qui
est exactement l'effet d'une insertion) et PERMUTATION CONTRAINTE (permutation des écarts qui CONSERVE l'alternance stricte
et les bilans `B_n`, `A_n`, donc la rigidité ; une permutation libre ne la conserve pas et n'est pas un témoin valable).

## 3. Usage de TimesFM : trois rôles, chacun doublé d'un jumeau déterministe (patron internal-app)

TimesFM 3.0 (`timesfm` 3.0.2, CPU, poids locaux) est utilisé pour ce qu'il sait faire et qu'un AR linéaire ne sait pas :
prévision multi-horizon avec COVARIABLES passées et futures, QUANTILES, contexte long (768–2048). Trois rôles :

- **R1 — transport d'information entre horloges.** Prévoir la famille F (fréquence) avec pour covariables la famille G
  (grammaire des écarts) alignée au rang `n`, puis décalée de `±1, ±2, ±5` rangs, puis permutée sous contrainte. Si l'erreur
  est minimale à l'alignement `0` et se dégrade au décalage `2`, la grammaire des écarts PORTE le rang : c'est le contenu
  empirique de la rigidité, et c'est ce que l'insertion détruit. Jumeau : régression de `Δf_n` sur `(g_n, s_n)` aux mêmes
  décalages, information mutuelle, et calcul EXACT par la formule de Riemann–von Mangoldt
  (`Δf_n ≈ −2π/(T_n² log(T_n/2π))` + fluctuation `S(T)`), qui dit à l'avance quelle part de `Δf_n` ne dépend PAS des premiers.
- **R2 — régularité des bilans.** Quantiles TimesFM des séries `B_n`, `A_n`, `D_n` : largeur des bandes à horizon `H`,
  comparée à la loi déterministe prouvée (`|B_n| ≤ 1` est un théorème d'alternance ; `A_n` n'est pas borné par théorème,
  son ordre empirique `O(√n)` ou `O(log n)` est l'inconnue). Jumeau : bornes exactes, variance par blocs, test de Hurst.
- **R3 — le pas gelé comme anomalie de cascade.** Monde OFF construit SELON `hProfile` : à un rang `n₀`, insertion de la paire
  `(β+iT_{n₀}, 1−β+iT_{n₀})` dans l'ÉNUMÉRATION (deux rangs consommés, `Δf = 0` sur le pas, décalage de deux rangs de
  l'identification zéro–premier pour tout `n > n₀`). On ne demande PAS à TimesFM de détecter `Δf = 0` (trivial, visible à
  l'œil) : on lui demande si, à partir des seules covariables G (écarts), il prévoit la famille F mieux SANS le décalage
  qu'AVEC. Jumeau : la même régression R1 au décalage 2, dont la dégradation est connue d'avance si R1 a donné un signal.

Règle : aucune conclusion TimesFM n'est retenue sans son jumeau (`AGREE` ≤ 10 %, `REVIEW` ≤ 25 %, `DIVERGE`), aucune
série synthétique n'est prise pour une donnée, aucun gain statistique n'est présenté comme une preuve.

### 3.2 Deux faits déterministes posés AVANT exécution (pré-enregistrement)

1. La marge `m_n = log(p_{n+1}/p_n) − π/T_n` : avec `p_n ~ n log n`, `T_n ~ 2πn/log n`, `m_n ≥ 0 ⟺ g_n ≳ (log n)²/2`,
   c'est-à-dire un écart de taille Cramér. La prémisse de `hGeometricImplication` est donc FAUSSE pour presque tout `n` ;
   la lecture `r_n` (taux 0,446, E377/E085) n'est pas la marge exponentielle. Le plan ne cherche pas à sauver cette prémisse.
2. Le contact miroir diffère du contact ON de `(2β−1)/(πT²)` en phase de cellule : E085 l'a mesuré (0/300, 1/300). Toute
   expérience « contact du miroir » qui compare `θ*_n` à `θ_n` est donc vide. L'objet utile est le DÉCALAGE DE RANG que le
   miroir impose (il occupe le rang `n₀+1`, donc `Occ(z*) = p_{n₀+1} = expectedMinimumPrime(z)`, `consecutivePairArithmeticChain`),
   et la question `C_lecture` devient : la cellule de `z*` ancrée en `p_{n₀+1}` lit-elle `p_{n₀+2}` ? C'est une question sur
   DEUX écarts consécutifs `(g_{n₀}, g_{n₀+1})` et une seule hauteur `T_{n₀}`, pas sur `β`.

## 4. Expériences (numérotation E379–E383, dossier `E379_TimesFM_Cascade/`)

Chaque ligne suit la grille §8.5 : théorème candidat / observables / contre-exemple cherché / résultat invalidant / résultat
justifiant une tentative Lean / traduction Lean.

### E379 — Rigidité de l'identification rang à rang (R1)
- Candidat : « la suite `(Δf_n)` porte l'identification `n ↔ p_n` : l'information de `(g_n, s_n)` sur `Δf_n` est maximale au
  décalage 0 et strictement moindre au décalage 2. »
- Observables : MAE TimesFM de F avec covariables G aux décalages `{−5,−2,−1,0,1,2,5}`, 2 000 origines sur 2 M de rangs,
  contexte 1024, horizon 64 ; jumeau régression/IM aux mêmes décalages ; part déterministe RvM retirée AVANT (on prévoit la
  fluctuation, pas la tendance).
- Contre-exemple cherché : témoin « permutation contrainte » qui donne le même profil (alors l'information vient des bilans,
  pas des écarts individuels) ; témoin Cramér (écarts synthétiques) qui donne le même profil (alors rien n'est arithmétique).
- Invalidant : profil plat en décalage (erreur identique à 0 et à ±2) dans TimesFM ET dans le jumeau. Conséquence : la
  grammaire des écarts ne porte pas le rang ; l'insertion est invisible par cette voie ; E379 ferme la voie.
- Justifiant une tentative Lean : minimum net à 0, dégradation à 2 confirmée par le jumeau, absente sur Cramér et sur
  permutation contrainte, stable sur quatre fenêtres de hauteur.
- Traduction Lean : la cible n'est pas une statistique mais l'identité exacte qui la produit : la formule explicite sur
  l'écart `[p_n, p_{n+1}]` (`hGapSync`) lue avec les deux membres du pas (`hImposedBreak`, `hImposedNext`). Si E379 est positif,
  la tentative porte sur `localSynchronization` restreinte au pas gelé : montrer que deux membres à la MÊME hauteur ne peuvent
  reproduire le reste sur DEUX écarts consécutifs avec le déficit de deux rangs.

### E380 — Régularité des bilans de grammaire (R2)
- Candidat : « `A_n = N11 − N55` est de variation bornée en moyenne par `o(√n)` et SANS dérive à toute hauteur ; `B_n ∈ {0,±1}`. »
- Observables : quantiles TimesFM 5–95 % de `A_n`, `B_n` à horizons 64/256/1024, largeur comparée à `√H` (marche) et à
  `log H` ; jumeau : variance par blocs, Hurst, et borne prouvée `|B_n| ≤ 1`.
- Contre-exemple : fenêtre de hauteur où la bande TimesFM s'élargit comme `√H` (alors `A_n` est une marche, sans rigidité).
- Invalidant : `A_n` se comporte comme la marche de Chebyshev `Σχ₃` (E378 : TF = persistance). Conséquence : seule
  l'alternance `B_n` est rigide, ce qui est déjà un théorème ; aucune nouvelle contrainte.
- Justifiant : bande sous-diffusive confirmée par le jumeau, identique sur les quatre fenêtres, absente sur Cramér.
- Traduction Lean : borne sur `G11 − G55` dans `ConstraintCorrelation` (déjà `dwell_character_variation`), à instancier sur
  les deux écarts du pas gelé.

### E381 — La cellule du miroir lit-elle deux écarts ? (R1 + jumeau exact)
- Candidat : « pour `n` assez grand, la cellule ancrée en `p_{n+1}` à la hauteur `T_n` (celle de `z*`) ne contient jamais
  `p_{n+2}` : `C⁻(z*) < p_{n+2}` ET `Occ(z*) = p_{n+1} ≤ C⁻(z*)` est impossible. » (Reformulation de `C_lecture` en termes
  de `(g_n, g_{n+1}, T_n)` seuls, conformément à §3.2.2.)
- Observables : série `L_n = [p_{n+1} ≤ C⁻(T_n, ancre p_{n+1}) < p_{n+2}]` sur 2 M de rangs, taux par fenêtre ; TimesFM :
  prévision de `L_n` depuis G (les deux écarts) ; jumeau : calcul exact de `L_n` (c'est une inégalité fermée), fraction
  théorique `≈ (T_n/π)·log(p_{n+2}/p_{n+1}) ∧ 1`.
- Contre-exemple : `L_n = 1` pour une fraction non nulle à toute hauteur.
- Invalidant : fraction `L_n` qui NE décroît PAS vers 0 avec `n`. Conséquence : la lecture miroir n'est pas exclue par la
  géométrie de cellule ; `C_lecture` reste data-dépendante ; voie fermée.
- Justifiant : `L_n → 0` avec une vitesse `(log n)²/n` prouvable par PNT+ (`ZetaZeroFree`), ET le cas `L_n = 0` suffisant au
  but (vérifier par lecture du contexte : `secondTowerOwnContacts_meets_arithmeticChain` donne `Occ(z*) < C⁺` et
  `C⁻ < p_min(z*)` ; il manque `Occ(z*) > C⁻` pour tout `n`, ce qui exige `g_{n+1} > 0` ET un contrôle de phase, non
  statistique).
- Traduction Lean : `secondTower_reads_occurrence_iff_coordinate_lt` + borne de phase ; l'obstacle connu est que le taux
  empirique est 0,446 et NON 0 : E381 teste si c'est un effet de petits `n` (hauteurs `T < 10⁴`) ou une loi stable.
  Pré-enregistré : si le taux reste `≈ 0,45` sur la fenêtre `[1,5·10⁶ ; 2·10⁶]`, la voie est fermée.

### E382 — Bilan demi-échelle lu aux occurrences (R2)
- Candidat : « le bilan cumulé `D_n` du multiplicateur `1 − 2^{1−ρ}` lu aux occurrences `p_n` est régulier (sous-diffusif) ;
  tout membre `β ≠ 1/2` y introduit une dérive `∝ (2^{1−β} − 2^{1/2})` cumulée. »
- Observables : `D_n` sur 2 M de rangs (5 000 zéros suffisent pour le terme spectral : on lit `E − 4E(x/2)` en `x = p_n`
  avec la troncation contrôlée E377, 2,7·10⁻⁵) ; quantiles TimesFM ; jumeau : bornes par blocs ; témoin OFF SELON
  `hProfile` (paire insérée à `n₀`, deux rangs), pas « OFF quartet » sur un reste.
- Invalidant : dérive OFF du même ordre que la fluctuation ON à toute hauteur (`2^{1−β} − 2^{1/2}` noyé) ; alors le bilan
  demi-échelle ne sépare rien.
- Justifiant : dérive OFF détectée par le jumeau à `β = 0,45` pour `T ≥ 10⁴`, absente ON ; traduction : inégalité sur le
  multiplicateur, à prouver pour le seul pas gelé (pas universel).

### E383 — Le pas gelé (R3, synthèse)
- Monde OFF unique, construit selon `hProfile` à trois rangs `n₀ ∈ {10³, 10⁵, 10⁶}` et `β ∈ {0,45 ; 0,30}` ; familles F, G, C, H
  recalculées avec le décalage de deux rangs.
- Question : TimesFM, nourri des covariables G, prévoit-il F mieux sans le décalage qu'avec, pour TOUT `n > n₀` (effet
  persistant) ? Jumeau : régression E379 au décalage 2. Résultat attendu si E379 est positif : dégradation persistante ;
  si E379 est négatif : rien, et E383 n'est pas exécutée.

## 5. Critères de décision (pré-enregistrés)

1. E379 négatif (profil plat) ⇒ E383 annulée, voie « grammaire porte le rang » fermée, rapport, décision L maintenue.
2. E381 : taux de lecture stable `≈ 0,45` à grande hauteur ⇒ `C_lecture` n'est pas un théorème de cellule, voie fermée.
3. Une tentative Lean n'est ouverte QUE si un jumeau déterministe produit une IDENTITÉ ou une INÉGALITÉ EXACTE (pas un gain),
   énoncée sur les hypothèses déjà dans le contexte du but (`hImposed*`, `hGapSync`, `hFreeze`, `hProfile`, `hBand`), et vraie
   dans le monde témoin ON sans exception sur 2 M de rangs. Elle sera soumise comme plan séparé avant toute modification.
4. Interdits (prompt maître) : axiome, `sorry`, hypothèse ⟺ RH, affaiblissement du théorème, résultat conditionnel à la
   place du but, confusion expérience/preuve.

## 6. Coût et exécution

- Bases : `zeros6` (2 001 052), premiers ≤ 10⁹ (crible E327, 12 s, cache). Séries de rang : < 100 Mo, non versionnées,
  régénérées par script ; `metadata.json` versionné avec contrôles exacts (identification `occurrence = p_n` vérifiée par
  programme sur les 5 000 premiers via le code canonique, pas supposée).
- TimesFM CPU : ~2 s/prévision en lot ; E379 : 7 décalages × 3 témoins × 2 000 origines ≈ 42 000 prévisions ≈ 6–8 h ;
  réduit à 400 origines par fenêtre × 4 fenêtres en première passe (≈ 1,5 h). E380/E381/E382 : < 1 h chacune.
- Protocole borné : `nohup`, contrôle toutes les 5 minutes, journaux et JSON de résultats, vérification Python
  (`e379_verify.py` …, pytest) avant tout rapport.

## 7. Ce qui ne change pas

`authentic_engaged_cascade_forbids_insertion` reste ouvert, `⊢ False`, sans `sorry`. Le plan ne promet pas une clôture : il
remplace des questions hors sujet par les questions qui portent sur le pas gelé, avec, pour chacune, le résultat qui la ferme.

## 8. Addendum (2026-10-27, soir) — intégration du texte « E379 — Constrained TimesFM Zero–Prime Forecast »

Texte transmis par l'auteur. Décision, point par point ; E379–E383 ci-dessus sont conservées telles quelles.

### 8.1 Retenu : le validateur de contraintes et la matrice de séparation (nouvelle E384)

Apport réel : séparer trois catégories (contraintes PROUVÉES, imposées par un validateur déterministe ; relations OBSERVÉES,
fournies comme variables ; propriétés CHERCHÉES, jamais imposées) et mesurer, pour chaque contrainte `C_j` du contexte du but,
`D_j(δ, n) = 1` si le candidat OFF `β = 1/2 − δ` au rang `n` la viole. Mon plan n'avait qu'un monde OFF à trois rangs ; la
matrice `D_j` sur tous les rangs est une généralisation utile, à une condition pré-enregistrée (8.3).

E384 — Admissibilité du zéro suivant sous contraintes compilées.
- Ligne de données par rang : `X_n = (T_n, T_{n+1} − T_n, p_n, g_n, log(p_{n+1}/p_n), π/T_n, s_n, θ_n, C⁻_n, C⁺_n)`,
  raccord canonique `Occ(z_n) = p_n`, `p_min(z_n) = p_{n+1}` (pas une hypothèse : `occurrence_eq_primeAtRank`).
- Catalogue `C_j` : UNIQUEMENT des théorèmes déjà compilés, cités par nom, avec leurs hypothèses, et l'indicateur
  « prend `hβ` en hypothèse ou non ». Membres : `imposed_contribution_eq`, `localSynchronization`, `low_arrival_freezes_cascade`,
  `off_disturbance_profile` (déficit ≥ 2), `low_member_band_of_height`, `mirror_contacts_never_coincide`,
  `mirror_amplitude_ratio` (`q^{1−2β}`), `consecutivePairArithmeticChain`, `secondTower_cell_contains_own_expected`,
  `dwell_character_variation`, `cascadeIncrement_neg`, `arrival_meetings_inward_by_height`.
- Candidats au rang `n` : ON (`β = 1/2`) et OFF (`β = 1/2 − δ`, `δ ∈ {0,05 ; 0,2 ; 0,4}`), constellation complète
  `{β+iT, 1−β+iT}` et conjugués, multiplicité conservée, premiers authentiques, autres zéros authentiques, mêmes règles.
- Sortie : `V_ON`, `V_OFF(δ, T)` ; une séparation n'est retenue que si elle est (i) portée par une contrainte sans hypothèse
  équivalente à RH, (ii) reproduite par le jumeau exact, (iii) stable en hauteur.

### 8.2 Retenu : la prévision de `p_{n+1}` et de `T_{n+1}` comme cibles tenues hors contexte

Prévoir `p̂_{n+1}` depuis les zéros (famille F en entrée, famille G en cible) est la bonne forme de la question « le zéro
suivant lit-il le premier suivant ? » ; elle est ajoutée à E379 comme cible symétrique (G depuis F, et F depuis G). Le vrai
`p_{n+1}` et le vrai `T_{n+1}` ne sont jamais dans la fenêtre de contexte. `T̂_{n+1}` est prévue sur la fluctuation
`S(T)` seulement (le terme de Riemann–von Mangoldt est retiré avant, sinon le gain est trivial). `Ĉ⁻`, `Ĉ⁺` ne sont pas des
sorties du modèle : ce sont des fonctions exactes de `(T̂, p̂)`, calculées par le validateur.

### 8.3 Rejeté ou corrigé

- `β̂_{n+1}` comme sortie de TimesFM : sans objet. Les 2 M de zéros ont tous `β = 1/2` ; aucune série ne porte `β` ; le
  modèle renverrait `1/2` par construction. `β` n'entre que par le candidat OFF du validateur (8.1), jamais par la prévision.
- Pré-enregistrement de la matrice `D_j`, dérivable de Lean AVANT toute exécution : toute contrainte dont le théorème n'a pas
  `hβ` en hypothèse (« toute position radiale ») est satisfaite par le candidat OFF par construction ; `D_j = 0` identiquement.
  Les seules contraintes capables de séparer sont celles où `β` entre par l'amplitude (`mirror_amplitude_ratio`,
  `zeroTerm_norm`, bande `low_member_band_of_height`, reconstruction locale sur les deux écarts du pas). Sur celles-ci, la
  séparation numérique est exactement la visibilité `2x^{1/2−β}/|ρ(ρ+1)|` déjà mesurée : nulle pour `T ≥ 50` à `δ ≤ 0,05`.
  E384 ne sera donc exécutée qu'après l'inventaire Lean des hypothèses (coût nul, script sur les signatures), et seulement sur
  les contraintes marquées sensibles à `β`. Si l'inventaire ne laisse que des contraintes d'amplitude, E384 est annulée : son
  résultat est déjà connu et n'est pas universalisable (critère de non-circularité de la décision L).
- Priorité aux « contraintes collectives de reconstruction et de reste arithmétique » (§7 du texte) : acceptée sous forme
  LOCALE uniquement, `localSynchronization` sur les deux écarts `[p_n, p_{n+2}]` du pas gelé avec les deux membres à la même
  hauteur, qui est la traduction Lean de E379. La forme globale (`R(x)/√x` sur une grille) est celle d'E377, réfutée, et
  n'est pas reprise.

### 8.4 Ordre d'exécution révisé

Inventaire Lean des hypothèses `hβ` (script, 0 h) → E379 (avec cible `p̂_{n+1}`) → E381 → E380 → E382 → E384 si l'inventaire
laisse une contrainte sensible à `β` autre que l'amplitude → E383. Règle de décision §5 inchangée.

## 9. Addendum (2026-10-27, nuit) — résultats d'exécution et plan de demain

### 9.1 Résultats consignés (détail : `E379_TimesFM_Cascade/E379_RESULTS.md`, commits `b457b122`, `b859c562`, `87835f17`)
- Inventaire Lean des `hβ` : E384 annulée. E379 (rang à rang, TimesFM + jumeau) : profil plat, E383 annulée. E381 : taux de lecture miroir 0,38→0,19 (≈1/log n, non nul, β-aveugle). E380 : `A = Σχ₃ − B` (biais de Chebyshev). E382 : OFF invisible (SNR ≤ 0,0024).
- E385 / E385 bis (table TabICL de 2 001 049 rangs, jumeau exact + inférence TabICL par cellules, 6 min) : les contacts réels de la Tour n'améliorent pas la prévision de la transition de grammaire au-delà des contrôles décalé/permuté ; la phase `u` n'est pas prévisible depuis la grammaire (MAE 0,25003 = constante). Les contacts sont indépendants de la grammaire de classe.
- Décision L inchangée ; Lean intact.

### 9.2 Révision complète (2026-10-28, après les corrections de l'auteur)
But terminal transformé (`1c2ef553`) : `ExpectedFrequencyRises` est l'unique obligation ; `hFreeze` ferme le théorème. Audit de la
demande, chaînon par chaînon : `AUDIT_FREQUENCE_ATTENDUE_20261028.md` (erreurs reconnues §0 ; demande = J(p) > 0, `interTowerExcess_eq` ;
dix maillons compilés toute position radiale ; chaînon manquant §3 ; « le OFF use de β, non de T » = `window_drift_telescopes`).

### 9.3 Plan (déterministe, sans TimesFM, sans run long)
1. Démontrer la demande (§3 de l'audit) : la contribution requise sur l'écart suivant a la forme d'un pas contracté (voie T), non
   d'une translation rigide à fréquence fixe (voie β). Entrées : `localSynchronization`, `gap_reading_height_only`, verrou du couple,
   facteur hyperbolique de la paire miroir, `hHist`, `hBand`. Interdits : position radiale du membre arrivant, tout `_iff_riemannHypothesis`.
2. Puis l'argument de l'auteur pour le zéro hors ligne (voie β ≠ voie T), déjà compilé en deux moitiés.
3. Contrôle numérique par identités seulement (minutes) ; aucune donnée ne contient de zéro hors ligne, la demande ne s'y teste pas.
4. Toute pièce Lean nouvelle : plan séparé soumis avant modification de la chaîne.

### 9.4 Ce qui est compilé et ne doit plus être nié
Stabilité, domination du premier zéro, annulation du miroir, fréquence engendrée par les premiers, lecture de la fréquence depuis un
écart. Interdit uniquement : poser leur transport au membre arrivant ; formuler l'obligation sur la position radiale.
