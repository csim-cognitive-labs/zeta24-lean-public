# E268–E288 — synchronisation locale des 300 zéros : première arrivée OFF, rigidité / identifiabilité, contacts, campagne (C126)

Date : 2026-10-14. Répertoire : `experiments/E264_E300_LocalSynchronization/` (E264–E267 : autre agent, non refaits ici).
Aucun fichier Lean touché ; aucun commit. Scripts : `common_e268.py` (conventions), `e268_off.py`, `e269_rigidite.py`, `e270_contacts.py`,
`e271_e288_campagne.py`, `make_metrics.py` → `e268_e288_metrics.json`. Sorties détaillées : `E268_premiere_arrivee_OFF/e268_output.md`,
`E269_rigidite_identifiabilite/e269_output.md`, `E270_contacts_contributions/e270_output.md`, `E271_E288_campagne/e271_e288_output.md`.

**AVERTISSEMENT (répété dans chaque sortie).** Les paires `1/2 ± d + iT` et le point `1/4 + iT` sont des PERTURBATIONS HYPOTHÉTIQUES, jamais des
zéros de zêta. Zéros 1–300 : certifiés ON et exhaustifs HORS Lean (Arb, E174) ; 1–3 : démontrés ON dans Lean ; 301–5000 : numériques publiés
(Odlyzko). Observation ≠ preuve. Aucune contradiction mathématique n'est obtenue ni revendiquée.

**Temps d'exécution** : E268 5,4 s ; E269 94–120 s (la partie (c), Gauss–Newton à 600 inconnues, domine) ; E270 3,0 s ; E271–E288 (E274bis comprise) 17 s ;
matrice 5000 × 1000 du canal J mise en cache (`_CJ5000.npy`, 10,6 s). Total ≈ 2,5 min.

## 0. Conventions et formule exacte de l'auteur

Canal de comptage J : contribution d'un point `ρ = β + iT` (multiplicité 1, conjugué regroupé) à une portion `[a, b]` :

> **C(a, b) = −2 ∫_a^b t^{β−1} cos(T log t) / log t dt** (formule de l'auteur, citée telle quelle)
> = −2 Re[Ei(ρ log b) − Ei(ρ log a)], `Ei(z) = −E1(−z) + iπ sgn(Im z)`.

Égalité vérifiée (E270 §0) sur 22 cellules (β ∈ {0,1 ; 0,25 ; 0,3 ; 0,4 ; 0,5 ; 0,6 ; 0,75 ; 0,9}, T_1 … T_300) : écart max **6,7e−14** → `EXACT_INTEGRAL_EQUALS_EI = PASS`.
Densité locale `D(x) = −2 x^{β−1} cos(T log x)/log x`, `dC/dx = D(x)`, `sign D = −sign cos(T log x)`, zéros de la densité
`x_k = exp((π/2 + kπ)/T)`, indépendants de β (vérifié par racines pour β = 0,25 / 0,5 / 0,75 : écart 2e−15 → `DENSITY_SIGN_CHANGES_BETA_INDEPENDENT = PASS`).
Aucune oscillation harmonique à amplitude fixe n'est substituée : la densité porte l'enveloppe `x^{β−1}/log x`.
Cible locale `ΔJ0_n = 1 + Σ_{q^k ∈ ]p_n, p_{n+1}[, k ≥ 2} 1/k` (milieu des sauts), fond `Δli_n`, correctif `R_n = −∫ dt/(t(t²−1)log t)`, sommation
par hauteur croissante, paires `±T` regroupées, aucun résidu transféré d'un écart à l'autre. Canal lissé ψ (loi démontrée en Lean) :
`Cψ_{ρ,n} = 2 Re[−(q^ρ − p^ρ)/(ρ(ρ+1))]`. Canal ψ brut : `−2 Re[(q^ρ − p^ρ)/ρ]` (= `∂_β C_J`, E274). Contacts de phase
`C_k = exp((arctan(T/β) + kπ)/T)`, `λ = exp((arctan(T/β) − arctan 2T)/T)`.
Contrôle de la loi locale J (1000 écarts, 2 ≤ p ≤ 7927) : résidu médian `|ΔJ0 − Δli − R − Σ_{j≤N} C_j|` = 0,41 (N = 10), 0,28 (300), 0,045 (5000).

## E268 — première arrivée OFF (paires hypothétiques contre le zéro ON de même hauteur)

- **Hypothèse** : la paire `ρ± = 1/2 ± d + iT` modifie la contribution locale de chaque écart d'un facteur hyperbolique exact ; la modification
  croît avec p ; elle casse la reconstruction seulement si les autres contributions sont supposées inchangées.
- **Formule** : `e^{ρ−t} + e^{ρ+t} − 2e^{ρ0 t} = 2(cosh(dt) − 1)e^{ρ0 t}` ⟹ `ΔC_n = C_{ρ−,n} + C_{ρ+,n} − 2C_{ρ0,n} = −2 Re ∫_a^b 2(cosh(dt) − 1)e^{ρ0 t}/t dt`.
- **Protocole** : d ∈ {0,01 ; 0,05 ; 0,10 ; 0,20 ; 0,25 ; 0,40} × T ∈ {T_1, T_2, T_3, T_10, T_100, T_300}, 1000 écarts ; quadrature mpmath (30 déc.)
  sur 20 cellules ; même test pour le canal ψ lissé ; pente log-log de `|ΔC_n| log p_n/g_n` sur les écarts résolus (`T·g_n/p_n < 0,5`, filtre
  sinc ≈ 1) comparée à la pente de l'enveloppe exacte `2(p^d + p^{−d} − 2)p^{−1/2}` et à la valeur asymptotique `d − 1/2` ; défauts de
  reconstruction : remplacement double ON → paire (`ΔC`), simple ON → paire (`C− + C+ − C0`), insertion (`C− + C+`), rapportés à la norme du
  résidu de troncature à 300 zéros ; contributions partielles `C(p_n, x)` et densités à 9 positions dans 6 écarts (2–3, 7–11, 23–29, 113–127,
  1009–1013, 7001–7013) pour ρ−, ρ+, paire, ON (`t2bis_contributions_partielles.csv`).
- **Données** : `t1_identite_hyperbolique.csv`, `contrib_d{0.05,0.25}_T{1,10}.csv`, `t2bis_contributions_partielles.csv`, `e268_metrics.json`.
- **Résultat** : identité hyperbolique J : écart max **6,3e−14** (`HYPERBOLIC_FACTOR_IDENTITY = PASS`) ; canal ψ lissé : l'identité NUE (coefficient
  `−1/(ρ0+1)` commun) est fausse (erreur relative jusqu'à 25 %), avec les coefficients propres `−1/(ρ±+1)` l'écart est 2,8e−14 ; `ΔC_n ≠ 0` sur
  100 % des écarts dès d = 0,01 (`OFF_LOCAL_MODIFICATION_NONZERO = TRUE`) ; pente mesurée = pente de l'enveloppe exacte à 0,06 près (médiane), la
  valeur asymptotique `d − 1/2` n'est pas atteinte sous p = 8000 pour d ≤ 0,2 (`p^d + p^{−d} − 2 ≈ (d log p)²` croît encore) ; rapport médian
  `|ΔC|/|C_ON|` : d = 0,01 → 1,4e−3 (p < 100) / 7e−3 (p > 1000) ; d = 0,25 → 0,94 / 6,2 ; d = 0,40 → 2,7 / 26 (indépendant de T en enveloppe) ;
  défaut double→paire / résidu de troncature : 2,7e−4 (d = 0,01) … 1,51 (d = 0,40), insertion 0,08 … 1,68 (`OFF_REPLACEMENT_BREAKS_RECONSTRUCTION = TRUE`
  sous l'hypothèse « autres inchangées ») ; densités : zéros `x_k` identiques pour ρ−, ρ+, ρ0 (2058 racines, écart log max 1,2e−14), `D− + D+ =
  2cosh(d log x)·D0` exactement (1,3e−15) : le facteur hyperbolique module l'amplitude seule ; λ(ρ±) = 1 ± 1,2e−3 (T_1, d = 0,25), → 1 en T.
- **Interprétation** : trois niveaux à ne jamais confondre : (a) modification locale non nulle — toujours vraie dès d ≠ 0 ; (b) violation de la
  reconstruction complète — seulement sous l'hypothèse de remplacement/insertion hypothétique à autres contributions inchangées (Lean :
  `replacement_not_reconstruct`, `insertTwo_not_reconstruct`) ; (c) contradiction mathématique — JAMAIS obtenue : une famille authentique de
  zéros reconstruit par théorème quelles que soient ses positions (`authentic_family_reconstructs_any_radial`). `OFF_MATHEMATICAL_CONTRADICTION = NONE`.
- **Limites** : fenêtre p ≤ 7927 ; régime non résolu (T·g/p ≥ 0,5) exclu de l'ajustement de pente ; le résidu de troncature à 300 zéros (0,28 médian)
  est le seul étalon disponible pour « casser ».
- **Conséquence Lean** : rien de nouveau à compiler ; l'identité hyperbolique sur les densités est le pendant intégral de `pairOverDouble_eq` /
  `radialCurvature_ge_sq` (E159) ; la non-identité du canal lissé rappelle que `−1/(ρ+1)` n'est pas commun à la paire.

![E268 T1](figures_E268_E288/E268_fig_ON_vs_OFF_T1.png)
![E268 T10](figures_E268_E288/E268_fig_ON_vs_OFF_T10.png)
![E268 croissance](figures_E268_E288/E268_fig_croissance.png)
![E268 densité](figures_E268_E288/E268_fig_densite_partielle.png)

## E269 — rigidité et identifiabilité (centrale)

- **Hypothèse** : l'application `(β, T) ↦ (C_{ρ,n1}, …, C_{ρ,nr})` est localement injective dès peu d'écarts ; cette rigidité identifie `β` mais ne
  le contraint pas ; depuis le signal total à autres contributions inconnues, l'identifiabilité n'est que conditionnelle.
- **Formule** : jacobien exact `∂_β C = −2 Re[(q^ρ − p^ρ)/ρ]`, `∂_T C = 2 Im[(q^ρ − p^ρ)/ρ]` ; densité : `∂_β D = log x · D` (mêmes zéros `x_k`),
  `∂_T D = 2x^{β−1} sin(T log x)` (déplace `x_k` : `dx_k/dT = −x_k log x_k/T`) — séparation exacte amplitude (β) / fréquence (T).
- **Protocole** : (a) différences finies centrales à pas 1e−2 … 1e−7 contre les dérivées exactes ; rang, σ₁, σ₂, conditionnement pour
  j ∈ {1, 2, 3, 10, 100, 300}, r ∈ {1, 2, 3, 5, 10, 20, 50}, trois jeux d'écarts (premiers, p ≈ 500, p ≈ 5000). (b) grille β ∈ [0,05 ; 0,95] (37)
  × T ∈ [T_j − 2, T_j + 2] (801), r ∈ {1, 2, 3, 10} : distance relative des signatures, minima locaux ; inversion par moindres carrés (9 départs)
  pour β ∈ {0,5 ; 0,25 ; 0,4}, j ∈ {1, 10, 100}, bruit 0, 1e−6, 1e−4, 1e−2. (c) signal total `S_n = Σ_{j≤300} C_{j,n}` ; zéro cible k = 10 ;
  (i) autres connues ; (ii) autres ON à hauteurs inconnues (301 inconnues, départ perturbé ±0,3 puis ±0,05) ; (iii) β et T des autres libres
  (600 inconnues) ; r ∈ {20, 100, 400, 1000} ; solutions multiples explicites : zéro 10 remplacé par une paire d = 0,25, autres réajustées
  (coefficients libres ; hauteurs ON) sur r ∈ {20, 100, 250} écarts, résidu dans / hors fenêtre.
- **Données** : `e269_output.md`, `e269_metrics.json`.
- **Résultat** : (a) plateau stable des différences finies à h = 1e−4 … 1e−5 (écart 3e−10 aux dérivées exactes) ; rang 2 dès **r = 2** pour toutes
  hauteurs et tous jeux (`JACOBIAN_RANK_TWO_MIN_GAPS = 2`) ; conditionnement médian σ₁/σ₂ : 7,2 (r = 2), 3,2 (5), 1,6 (10), 1,2 (50) ; autour de
  p ≈ 5000 à T_1 : 300 (r = 2) → 3 (r = 50). (b) T_1 : 42 minima secondaires à r = 1 (courbe d'ambiguïté : une équation réelle), 6 à r = 3, **0 à
  r = 10** ; inversion exacte : erreurs ≤ 2e−15 pour β = 0,5, 0,25 et 0,4 à toutes hauteurs (`IDENTIFIABILITY_ISOLATED = PASS`,
  `OFF_AS_IDENTIFIABLE_AS_ON = TRUE`) ; bruit 1e−2 : erreur sur β ≤ 1,3e−3. (c) (i) erreurs 7e−15 ; (ii) r = 20, 100 < 301 : résidu 1e−14 dans la
  fenêtre pour une famille FAUSSE (β_k erroné de 0,3), résidu hors fenêtre > 1 ; r = 400, 1000 depuis ±0,3 : non convergé (résidu 0,3–0,8 :
  non-convexité) ; r = 1000 depuis ±0,05 : tout retrouvé (β_k 2e−15, hauteurs 1e−14) ; (iii) r ≤ 400 : fenêtre ajustée (≤ 6e−6) par des familles
  différentes de la vraie ; r = 1000 : non convergé. Solutions multiples : coefficients libres → résidu 1e−15 dans la fenêtre, hors fenêtre 0,43 / 0,67 /
  4,8 contre 0,41 pour la paire seule (r = 20 / 100 / 250) ; hauteurs ON (déplacement RMS 0,04 / 0,15) → 1e−14 dans la fenêtre, 0,50 / 1,03 hors
  (`IDENTIFIABILITY_FROM_TOTAL_UNKNOWN_OTHERS = FAIL / CONDITIONAL`).
- **Hypothèses supplémentaires nécessaires à l'injectivité depuis le signal total** (identifiées, aucune ne contraint β) : (1) famille complète connue
  hors du membre cherché — unicité spectrale, compilée (`recovers_member`, `no_intruder`) mais portant sur la somme de TOUS les zéros ; (2) horizon
  infini (ou nombre d'écarts indépendants > nombre d'inconnues ; toute fenêtre finie est sous-déterminée pour la famille infinie) ; (3) coefficients
  / multiplicités fixés ; (4) séparation des hauteurs (une paire miroir à même hauteur n'est identifiée que comme groupe) ; (5) ordre de sommation
  (convergence conditionnelle) ; (6) résidu au-delà des zéros connus (4700 publiés puis l'infini) connu ou borné — avec les données réelles les
  « autres » ne sont jamais toutes connues ; (7) pour l'optimisation locale, un départ dans le bassin (paysage non convexe).
- **Interprétation** : la rigidité des contributions IDENTIFIE `(β, T)` ; β = 1/4 est identifié exactement comme β = 1/2 ; aucune contrainte sur β
  n'en sort.
- **Limites** : moindres carrés locaux ; r ≤ 1000 ; signal total synthétique (300 zéros, sans la queue réelle).
- **Conséquence Lean** : rien à ajouter ; `recovers_member` est l'énoncé exact de (1)+(2) ; les énoncés de fenêtre finie (`insertTwo_*`, sections 22)
  restent des identités de défaut, pas des contraintes radiales.

![E269 injectivité](figures_E268_E288/E269_fig_injectivite.png)
![E269 jacobien et total](figures_E268_E288/E269_fig_jacobien_et_total.png)

## E270 — contacts et contributions (zéros 1–20, 1000 écarts)

- **Hypothèse** : les contacts de phase `C_k` ne sont ni les zéros de la densité ni les croisements de `li` ; la relation signe / phase / contribution
  est exacte au niveau de la densité et seulement approchée au niveau de l'écart.
- **Formules** : `dC/dx = D(x)` ; `x_k = exp((π/2 + kπ)/T)` ; `log(C_k/x_k) = (arctan(T/β) − π/2)/T = −arctan(β/T)/T` (Lean `extremum_contact_offset`,
  `x_k` = extrema de `b(x) = −2Re Ei(ρ log x)`) ; croisements `X_k` : racines de `b` ; approximation du point milieu `C ≈ −2 g m^{−1/2} cos(T log m)/log m`
  (sans facteur `1/ρ`) ; enveloppe `|C_{ρ,n}| ≤ 2∫_a^b t^{β−1}/log t dt`, soit `|C|√p log p/g ≤ 2` (ON).
- **Protocole** : contacts par écart, phases aux bornes, signe contre `−cos(T log m)` (tous écarts / écarts résolus), erreur relative du point milieu
  (deux variantes, avec et sans `1/ρ`), amplitude normalisée (avec et sans `|ρ|`), racines `X_k` par brentq sur 40 000 points, trois familles
  `x_k / C_k / X_k` tabulées (`families` dans `e270_metrics.json`).
- **Résultat** : égalité intégrale / Ei 6,7e−14 ; `x_k` β-indépendants (2e−15) ; identité `log(C_k/x_k) = −arctan(β/T)/T` à 3e−15 ; les trois familles
  sont deux à deux disjointes pour les 20 zéros (séparation log minimale `x_k–C_k` = arctan(β/T)/T ≈ 8e−5 à T_20, `x_k–X_k` 2e−2, `C_k–X_k` 2e−2) →
  `THREE_POINT_FAMILIES_DISTINCT = PASS`, `CONTACT_NE_LI_CROSSING = TRUE` (`log(X_k/C_k)` médian = π/(2T) à 1 % près : le croisement de `li`
  tombe à mi-chemin entre deux contacts, près de `x_k`, pas sur le contact) ; signe : `sign C = sign(−cos(T log m))` sur 100 % des écarts résolus
  (≥ 99,9 %), 47,9 % seulement si l'on ajoute `arg ρ` à la phase (la phase correcte du canal J est `T log m` sans `arg ρ`) ; point milieu : erreur
  relative médiane ≤ 7e−4 sur les écarts résolus, loi `(T g/p)²/24` ; la variante avec `1/ρ` est fausse (erreur ≈ 1 : ce facteur appartient au
  canal ψ brut) ; enveloppe : `max |C|/enveloppe = 0,999995`, `max |C|√p log p/g = 1,9998 ≤ 2` ; la normalisation avec `|ρ|` atteint 154 (non bornée) ;
  contacts par zéro dans [2, 7927] : 37 (T_1) … 203 (T_20), écarts à deux contacts : 4 … 23.
- **Interprétation** : identités exactes démontrables : densité et son signe, zéros `x_k`, décalage `−arctan(β/T)/T` des contacts, enveloppe ;
  approchées : relation de signe au milieu (ordre 1 en `T g/p`, exacte hors des écarts contenant un `x_k`), point milieu (ordre 2), `X_k ≈ x_k` à
  `O(1/(T log x))`.
- **Limites** : zéros 1–20, p ≤ 7927.
- **Conséquence Lean** : `CONTACT_CONTRIBUTION_EXACT_RELATION` = `dC/dx = D`, `sign D = −sign cos(T log x)`, `x_k` β-indépendants,
  `log(C_k/x_k) = −arctan(β/T)/T` (déjà `extremum_contact_offset`), enveloppe — toutes compilables sans nouveauté conceptuelle ; les contacts de phase
  ne portent aucune information de comptage.

![E270 contacts](figures_E268_E288/E270_fig_contacts_contributions.png)
![E270 décalages](figures_E268_E288/E270_fig_decalages.png)

## E271–E288 — campagne

| Exp. | Hypothèse / mesure | Résultat (données `e271_e288_output.md`) | Verdict |
|---|---|---|---|
| E271 | convergence en N par bandes | médiane |E| : [2,100) 0,149 → 0,0008 ; [100,1000) 0,39 → 0,009 ; [1000,8000) 0,47 → 0,061 (N = 1 → 5000) ; pente −0,44 ; monotone | PASS |
| E272 | précision | scipy = mpmath 30 déc. à 3,8e−14 (max, 500 cellules), mp30 = mp50 à 0 ; aucune quadrature | PASS |
| E273 | bornes / demi-sauts / puissances | entre premiers consécutifs les conventions milieu / gauche / droite donnent le même ΔJ0 (aucune puissance sur une borne) ; 45 écarts contiennent 49 puissances ; sans elles le résidu y passe de 0,097 à 0,386 | PASS |
| E274 | ∂_β C exact, croissance, séparation | `∂_β C_J = canal ψ brut` (1,5e−9), `|∂_β C|/|C| ≈ log m` (écart 0,000) ; densité : `∂_β D = log x·D` (mêmes `x_k`), `∂_T D` déplace `x_k` (7e−11, 2e−10) | PASS |
| E274bis | sensibilité radiale (complément de l'auteur) | forme fermée `∂C/∂β = −2∫_a^b x^{β−1}cos(T log x)dx = −2Re[(b^ρ − a^ρ)/ρ]` = différence finie (pas 1e−5 : 1,5e−9 abs, 2,9e−8 rel hors annulations ; pas 1e−6 : 9,7e−10 / 3,0e−7 ; quadrature mpmath 2,5e−13) ; annulations oscillatoires (`|∂C/∂β| < 1e−3·max du zéro`) : 1209 / 300 000 cellules = **0,0040** (0–13 par zéro) ; `|∂C/∂β|/|C|` médian 8,19 = médiane de log m (8,18) ; tabulation `e274bis_dC_dbeta_300x1000.csv.gz`, `e274bis_resume.csv` ; inversion à deux points `β = 1 + log|(D(b)log b/cos(T log b))/(D(a)log a/cos(T log a))|/log(b/a)` : exacte à 3,6e−15 pour β = 1/2, 0,25, 0,4 (20 zéros, 100 inversions chacune) ; sous bruit relatif ε sur D : médiane |β̂−β| ≈ ε·√2/log(b/a) (1e−6 : 8,8e−6 / 9,3e−7 / 2,6e−7 pour log(b/a) = 0,1 / 1 / 4 ; 1e−4 : 1,0e−3 / 1e−4 / 2e−5 ; 1e−2 : 0,09 / 0,01 / 2,5e−3), identique pour les trois β | `RADIAL_DERIVATIVE_CLOSED_FORM = PASS` ; `TWO_POINT_BETA_INVERSION = PASS` |
| E275 | ∂_T C vs ∂_β C | `‖∂_T C‖/‖∂_β C‖` médian 1,004 (même enveloppe, quadrature de phase, non ≈ T) ; angle 90,0° (86–94°) : colonnes quasi orthogonales sur 1000 écarts | PASS |
| E276 | paire / 2·ON vs cosh(d log m) | écart relatif médian 9e−8 … 8e−6 (d = 0,05 … 0,4 ; T_1, T_10, T_100 ; écarts résolus) ; exact pour la densité | PASS |
| E277 | Tours ON consécutives | corrélation médiane +0,009 (max 0,93 pour 298/299, non résolus) ; rapport RMS J 1,004 (enveloppe indépendante de |ρ|) ; ψ brut / (|ρ_{j+1}|/|ρ_j|) 0,994 ; ψ lissé / |ρ(ρ+1)| 0,993 | PASS |
| E278 | changements de signe ≈ T/π | suite brute : 0,66 (1–20) sous-échantillonne ; écarts résolus : **1,000** (1–20), 0,977 (1–300) : un changement par `x_k` | PASS |
| E279 | compensation à deux Tours | fraction des couples opposés qui se compensent : 0,49 (N = 3) → 0,58 (10) → 0,55 (300) ≈ hasard à phases uniformes (0,59) | mesure |
| E280 | compensation collective | `|Σ|/Σ|C|` médian 0,338 (N = 3) → 0,051 (300) ; `Σ|C|` médian 5,5 contre `|Σ|` 0,23 et cible 0,45 | PASS |
| E281 | rang de la matrice 300 × 1000 | rang plein 300 (J : cond 30 ; ψ lissé : cond 970) ; |cos| max 0,72 (zéros 1–100), 0,934 pour 298/299 (seuls les petits p non résolus les portent) | PASS |
| E282 | inversion 20 zéros (r = 10) | 20/20 exacts (0,0) ; bruit 1e−4 : erreur max 3,1e−5 | PASS |
| E283 | classifieur « > enveloppe ON » | **0 faux positif / 300** (max |C|/env 0,999995, identité) ; paires (comparées au double ON de même comptage) : d ≥ 0,1 détectées à p_max = 1000 et 7000 sur 6/6 hauteurs ; d ≤ 0,05 : 0/6 à p_max = 100, 4/6 à 1000, 6/6 à 7000 ; T_100, T_300 jamais sous p_max = 100 | FP = 0 ; zone aveugle décrite |
| E284 | contre-modèles | (i) `W_δ` (δ = 0,1 ; 0,25), canal ψ lissé, poids `Λ(n)(n^δ+n^{−δ})`, fond `x^{1±δ}/((1±δ)(2±δ))` + résidus s = −1 + triviaux : erreur relative médiane 0,092 (N = 300) → **0,0025** (N = 5000), identique à ζ (0,091 → 0,0025) ; (ii) `1/4 + iT_10` : λ = 1,000101 dans la fenêtre, contacts = ligne × λ (2e−15), pas inchangé ; défaut non nul = 7 % du résidu de troncature à 300 zéros | `WITNESS_WORLD_LOCAL_LAW_HOLDS = TRUE` |
| E285 | positivité / comptage | ΔJ0 ≥ 1 partout (= 1 sur 955, > 1 sur 45) ; S_300 : 638 > 0 / 362 < 0 ; corr(S, cible) 0,725 ; corr(S, n) +0,002 ; aucune lecture de N(T) | PASS |
| E286 | 20 écarts les plus larges | part médiane de la Tour dominante 0,057 (max 0,089) ; zéro 1 dominant sur 10/20 ; `|Σ|/Σ|C|` 0,000 … 0,181 : compensation collective, aucune Tour ne porte un écart | mesure |
| E287 | contacts et premiers | 245 226 contacts ; fraction à < 0,5 d'un premier 0,2632 contre hasard 0,2643 ; distance médiane 1,10 = 1,10 | PASS (aucun lien) |
| E288 | stabilité par fenêtre | N = 10 : fraction compensante 0,575–0,608 sur [53, 7000) (hasard 0,59) ; [2,53) : 0,40 ; N = 300 : 0,31 → 0,58 avec p (effet de résolution) ; `|Σ|/Σ|C|` (300) : 0,03–0,08 | PASS à N = 10 ; dérive documentée |

Figures : `E271_fig_convergence`, `E274_E275_fig_sensibilites`, `E274bis_fig_sensibilite_radiale`, `E278_fig_signes`, `E280_E288_fig_compensation`, `E281_fig_singulier`, `E283_fig_detection`.

![E271](figures_E268_E288/E271_fig_convergence.png)
![E274/E275](figures_E268_E288/E274_E275_fig_sensibilites.png)
![E274bis](figures_E268_E288/E274bis_fig_sensibilite_radiale.png)

**Ce qui dépend de β et ce qui n'en dépend pas (E274bis (3)).** Objet INDÉPENDANT de β : uniquement les points de changement de signe de la densité,
`x_k = exp((π/2 + kπ)/T)` (donc le signe de `D` entre deux `x_k`). Objets DÉPENDANTS de β : la valeur de la densité (facteur `x^{β−1}`), la contribution
intégrée `C(a, b)`, l'enveloppe `2∫x^{β−1}/log x`, les contacts de phase `C_k` (décalés de `−arctan(β/T)/T` par rapport aux `x_k`), les croisements
`X_k` de `li` (à l'ordre suivant), la sensibilité `∂C/∂β` elle-même. La formule d'inversion à deux points retrouve β quelle que soit sa valeur :
identifier n'est pas contraindre.
![E278](figures_E268_E288/E278_fig_signes.png)
![E280/E288](figures_E268_E288/E280_E288_fig_compensation.png)
![E281](figures_E268_E288/E281_fig_singulier.png)
![E283](figures_E268_E288/E283_fig_detection.png)

Limites communes : fenêtre p ≤ 7927 ; régime non résolu (`T·g/p ≥ 0,5`) traité séparément ; 300 zéros pour le signal total ; aucune borne uniforme.
Conséquence Lean commune : aucune contrainte radiale nouvelle ; toutes les identités (densité, enveloppe, séparation amplitude / fréquence, loi par
écart dans `W_δ`) valent pour toute position radiale avec les poids du monde considéré.

## Tableau final des verdicts

| Clé | Verdict |
|---|---|
| EXACT_INTEGRAL_EQUALS_EI | PASS (6,7e−14, 22 cellules) |
| HYPERBOLIC_FACTOR_IDENTITY | PASS (6,3e−14, canal J ; identité nue FAUSSE pour le canal ψ lissé, vraie avec les coefficients propres) |
| DENSITY_SIGN_CHANGES_BETA_INDEPENDENT | PASS (2e−15 ; 2058 racines communes à ρ−, ρ+, ρ0 : 1,2e−14) |
| THREE_POINT_FAMILIES_DISTINCT | PASS (x_k, C_k, X_k deux à deux disjoints ; log(C_k/x_k) = −arctan(β/T)/T à 3e−15 ; log(X_k/C_k) ≈ π/(2T)) |
| RADIAL_DERIVATIVE_CLOSED_FORM | PASS (300 × 1000, écart abs ≤ 1,5e−9 aux pas 1e−5 et 1e−6 ; quadrature 2,5e−13) |
| RADIAL_DERIVATIVE_CANCELLATION_FRACTION | 0,0040 (1209 cellules sur 300 000 sous 1e−3·max du zéro) |
| TWO_POINT_BETA_INVERSION | PASS pour β = 1/2, 0,25, 0,4 (≤ 3,6e−15 ; bruit ε → erreur ≈ ε√2/log(b/a)) |
| ONLY_SIGN_CHANGES_BETA_INDEPENDENT | TRUE (x_k = exp((π/2+kπ)/T) ; densité, contribution, enveloppe, C_k, X_k dépendent de β) |
| OFF_LOCAL_MODIFICATION_NONZERO | TRUE (100 % des écarts dès d = 0,01) |
| OFF_REPLACEMENT_BREAKS_RECONSTRUCTION | TRUE sous l'hypothèse « autres contributions inchangées » (défaut 2,7e−4 … 1,5 × résidu de troncature 300) |
| OFF_MATHEMATICAL_CONTRADICTION | NONE |
| JACOBIAN_RANK_TWO_MIN_GAPS | 2 |
| IDENTIFIABILITY_ISOLATED | PASS |
| IDENTIFIABILITY_FROM_TOTAL_UNKNOWN_OTHERS | FAIL / CONDITIONAL (hypothèses 1–7 ci-dessus) |
| OFF_AS_IDENTIFIABLE_AS_ON | TRUE (β = 0,25 et 0,40 retrouvés à 2e−15 comme β = 0,5) |
| CONTACT_CONTRIBUTION_EXACT_RELATION | dC/dx = D(x) = −2x^{β−1}cos(T log x)/log x ; sign D = −sign cos(T log x) ; zéros x_k β-indépendants ; log(C_k/x_k) = −arctan(β/T)/T ; enveloppe |C|√p log p/g ≤ 2 (ON) ; approché : signe au milieu, point milieu O((Tg/p)²) |
| CONTACT_NE_LI_CROSSING | TRUE |
| WITNESS_WORLD_LOCAL_LAW_HOLDS | TRUE (W_δ, erreur relative médiane 0,0025 à N = 5000, identique à ζ) |
| FALSE_POSITIVE_RATE_ON | 0 / 300 |
| BLIND_ZONE | d ≤ 0,05 sous p_max = 100 (toutes hauteurs) ; d ≤ 0,05 à p_max = 1000 pour T_100, T_300 ; toute paire à T_100, T_300 sous p_max = 100 (filtre sinc) |
| COUNTERMODEL_FOUND | W_δ (loi locale tenue hors ligne avec ses poids) ; remplacement 1/4 + iT_10 (contrats géométriques satisfaits, défaut 7 % du résidu de troncature) |

Langage : observation ≠ preuve ; aucune impossibilité, aucune contradiction, aucune démonstration de RH n'est revendiquée.
