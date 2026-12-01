# E336 : matrice locale/globale des écarts premiers

**Question centrale.** Quelles contraintes nouvelles apparaissent lorsque les mêmes modes, sans réajustement, doivent reproduire exactement chaque écart et chaque transition de la grammaire, tout en conservant la résultante collective ?

**Cadre.**
- Expérience Python seulement : aucun fichier Lean, aucun commit.
- E334 et E335 sont en lecture seule. Les outils numériques d'E334 (crible, J₀, F, fenêtres, transformée de Taylor) sont importés sans modification.
- Exécution : `python3 run_all.py`, 285 s ; journal complet dans `results/run_all.log`.

**Deux jeux de modes seulement.**

| Jeu | Origine | Paramètres |
|---|---|---|
| E334 | 106 modes reconstruits depuis les seuls premiers (`recovered.npz`) | β = ½ + d̂, T = τ̂, amplitude m̂, phase ψ̂ |
| **référence** | 5000 hauteurs publiées (Odlyzko) | β = ½ |

- Les hauteurs de référence servent à la validation et à la classification a priori de P3 (déclarée comme telle).
- Aucun zéro n'est fabriqué, déplacé, inséré ou remplacé. Aucun β ≠ ½ n'est injecté.

**Critères.**
- `results/criteres_predeclares.json` a été écrit avant toute exécution (SHA-256 `a4832355…`, contrôlé par `validate.py` : contrôle V0).
- Tout critère absent de ce fichier est marqué « a posteriori ». Les échecs sont conservés.

**Contributions brutes, sans normalisation.**
- b_j(x) = −2 Re[m e^{iψ} Ei(ρ_j log x)], en branche Ei(ρ log x) (jamais li(x^ρ)).
- d_{j,n} = b_j(p_{n+1}) − b_j(p_n) = −2∫_{p_n}^{p_{n+1}} x^{β−1}cos(T log x)/log x dx.
- Canal J :
  - J₀ est pris au demi-saut, avec les poids w(n) = Λ(n)/log n ;
  - F = li − log 2 + ∫_x^∞ dt/(t(t²−1)log t) ;
  - D_n = Δ(J₀ − F) sur [p_n, p_{n+1}].

## Tableau des contrôles (24 : 21 PASS, 3 FAIL)

| id | statut | critère | résumé |
|---|---|---|---|
| P1a | PASS | prédéclaré | identité distributionnelle, référence N = 5000 : erreur ≤ 3·10⁻¹² (4 fonctions test) |
| P1b | PASS | prédéclaré | convergence en N : 10⁻⁵ (N = 10) → 10⁻¹² (N = 1000) |
| P1c | PASS | prédéclaré | les 5 falsifications (signe, jacobiens, facteur 2, e^{+u/2} d'un seul côté) sont détectées |
| P1d | PASS | prédéclaré | 106 modes E334 contre référence N = 106 : même erreur (4·10⁻⁹ contre 4·10⁻⁹) |
| P2a | PASS | prédéclaré | intégrale brute = différence de Ei : écart 7·10⁻¹⁵ (80 cas) |
| P2b | PASS | prédéclaré | Ei de scipy contre mpmath (30 chiffres) : écart 2·10⁻¹⁵ |
| P2c | PASS | prédéclaré | additivité sur 1→2, 2→2, 2→4, 4→2 : ≤ 3·10⁻¹⁶ |
| P2d | PASS | prédéclaré | max \|R_{n,5000}\| sur I1–I5 = 1,38·10⁻³ |
| P2e | PASS | prédéclaré | max \|R\| : 0,151 (N = 1) → 0,060 (10) → 0,018 (100) → 1,9·10⁻³ (1000) → 1,4·10⁻³ (5000) |
| P2f | PASS | prédéclaré | le saut w(p) = 1 est entièrement dans le complément pour tout N fini |
| P2g | PASS | prédéclaré | S de E334 contre S de la référence à N = 106 : 4,3·10⁻⁶ |
| P3a | PASS | prédéclaré | fréquences identifiables retrouvées à FWHM/10 : 18/18 |
| **P3b** | **FAIL** | prédéclaré | groupes fusionnés avec moins de pics que de membres : 10/13 (77 % < 80 %) |
| P3c | PASS | prédéclaré | **critère vide** : aucune fréquence τ ≤ 60 sous la FWHM |
| P3d | PASS | prédéclaré | pics parasites : 1/61 |
| P4a | PASS | prédéclaré | un mode à paramètres fixes vérifie l'additivité : 2·10⁻¹⁶ (télescopage) |
| P4b | PASS | prédéclaré | rang des contraintes de transition au-delà du télescopage : 0 |
| **P4c** | **FAIL** | prédéclaré | conjoint ≤ 2 × indépendant : 0,26–0,30 contre 0,06–0,11 |
| **P4d** | **FAIL** | prédéclaré | prédiction k → k+1 : 1,12–1,53 contre 0,06–0,11 |
| P4e | PASS | prédéclaré | étendue de T entre fenêtres, modes identifiables : ≤ 4,2·10⁻³ |
| P4f | PASS | **a posteriori** | résidu de bande : identifiables 1,8·10⁻⁴ en prédiction, fusionnés 0,98 |
| P6a | PASS | prédéclaré | audit E334 présent et complet |
| V0, V1 | PASS | validation | empreinte des critères ; appariement E334 → référence (106 hauteurs distinctes) |

La liste exacte figure dans `results/journal.md` et `results/checks_all.json`.

Correction numérique déclarée :
- Au premier passage de P4, les T n'étaient pas bornés : deux modes de bord sont partis vers T ≈ 10⁵. Ce passage est conservé dans `results/P4_run1_T_non_borne.log` et `P4_run1_parameter_dispersion_T_non_borne.csv`.
- Depuis, chaque T reste à ± FWHM de sa détection, en P3 comme en P4. Les critères n'ont pas été modifiés.
- Verdicts du premier passage : P4c et P4d étaient déjà en ÉCHEC et P4e déjà en PASS.

## P1 : identité distributionnelle, signes et facteurs

On pose A = −(u e^{−u/2}/2)·DC, avec C = J₀ − F en u = log x. Pour φ lisse à support compact :

  ⟨A, φ⟩ = −½ Σ_n Λ(n) n^{−1/2} φ(log n) + ½ ∫ b(u) φ(u) du,  avec b(u) = e^{u/2} − e^{−u/2}/(e^{2u}−1)
         = Σ_{T>0} ∫ e^{(β−½)u} cos(Tu) φ(u) du.

**Signes et facteurs.**
- Les atomes portent le poids **positif** Λ(n)/√n, multiplié par le facteur **négatif** −½.
- Le fond, +½ b, vient de +(u e^{−u/2}/2)·F'(u). Son terme correctif e^{−u/2}/(e^{2u}−1) est la part des zéros triviaux.

**Jacobien.**
- Un atome δ_n en x devient δ_{log n} en u, sans jacobien : la masse est conservée.
- Une densité f(x)dx devient f(e^u)e^u du.

**Convention de sommation.**
- Un cosinus par paire conjuguée (ρ, ρ̄) : le facteur 2 de −2Re et le ½ de la normalisation se compensent.
- Les paires sont ordonnées par hauteur et tronquées à N.

**Erreur |⟨A, φ⟩ − Σ_{j≤N}| (identité ; `P1_identity_errors.csv`).**

| φ | ⟨A, φ⟩ | N = 1 | 10 | 100 | 1000 | 5000 | E334 (106) |
|---|---|---|---|---|---|---|---|
| bosse [0,5 ; 2,6] | +0,004903 | 1,7·10⁻³ | 1,2·10⁻⁵ | 3,4·10⁻⁹ | 1,8·10⁻¹³ | 2,5·10⁻¹³ | 3,9·10⁻⁹ |
| bosse [1,5 ; 4,5] | +0,000830 | 8,1·10⁻⁴ | 1,2·10⁻⁵ | 6,2·10⁻¹⁰ | 3,0·10⁻¹² | 3,0·10⁻¹² | 3,6·10⁻¹⁰ |
| bosse [3 ; 7] | −0,000074 | 5,1·10⁻⁵ | 7,3·10⁻⁶ | 1,2·10⁻¹¹ | 2,0·10⁻¹² | 2,3·10⁻¹² | 2,1·10⁻¹¹ |
| bosse modulée [1 ; 5] | −0,000035 | 7,0·10⁻⁴ | 1,5·10⁻⁶ | 1,1·10⁻¹² | 2,1·10⁻¹² | 2,1·10⁻¹² | 6,1·10⁻¹² |

Remarque : ⟨A, φ⟩ est une petite différence entre les atomes et le fond. Pour la bosse [3 ; 7], on a −5,848748 + 5,848674.

**Falsifications (`P1_falsifications.csv`).** Toutes sont détectées (P1c) :
- signe +½ sur les atomes : erreur jusqu'à 11,7 ;
- jacobien e^u appliqué aux atomes : 1,5·10³ ;
- fond sans jacobien : 5,8 ;
- conjugués comptés deux fois : 4,9·10⁻³ ;
- normalisation e^{+u/2} d'un seul côté : 9,9·10⁻².

Contrôle : la normalisation e^{+u/2} appliquée aux **deux** côtés reste une identité (4·10⁻¹²), puisqu'elle revient à remplacer φ par φe^u. La normalisation fixe seulement ce qu'on appelle l'amplitude 1.

## P2 : matrice d_{j,n}, résultante et complément sur I1–I5

Événements internes : 4 dans I2 (poids ½), 8 et 9 dans I4 (poids ⅓ et ½). La décomposition D_n = ½ + internes + ½ − ΔF est vérifiée à 10⁻¹³ (`P2_decomposition_Dn.csv`).

**Tableau D_n = S_{n,N} + R_{n,N}.** Ce sont des mesures (`P2_D_S_R_I1_I5.csv`). La colonne « \|S\|/Σ\|d\| » est le taux de compensation à N = 5000.

| fenêtre | D_n | R (N = 1) | R (3) | R (10) | R (100) | R (1000) | R (5000) | R (E334, 106) | \|S\|/Σ\|d\| |
|---|---|---|---|---|---|---|---|---|---|
| I1 [2, 3] | −0,018298 | +0,1143 | +0,0574 | −0,0599 | +0,0119 | −1,9·10⁻³ | +1,4·10⁻³ | +4,1·10⁻³ | 0,0017 |
| I2 [3, 5] | +0,058764 | −0,1207 | +0,0702 | +0,0330 | −0,0075 | −1,5·10⁻³ | +1,5·10⁻⁵ | +3,2·10⁻³ | 0,0064 |
| I3 [5, 7] | −0,116702 | +0,1508 | −0,1164 | −0,0309 | +0,0079 | +9,7·10⁻⁴ | −3,2·10⁻⁴ | −8,2·10⁻³ | 0,0137 |
| I4 [7, 11] | +0,002268 | −0,0119 | +0,0932 | +0,0288 | +0,0084 | +2,7·10⁻⁴ | +2,6·10⁻⁴ | +0,0161 | 0,0002 |
| I5 [11, 13] | +0,194939 | −0,1216 | −0,0669 | +0,0018 | −0,0183 | +1,9·10⁻³ | −1,6·10⁻⁴ | −0,0286 | 0,0227 |

Mesures :
- **Compensation.** À N = 5000, \|S\| ne vaut que 0,02 % à 2,3 % de Σ\|d\|. Environ la moitié des modes ont le signe opposé à D_n, sur chaque écart (0,497 à 0,502 ; `P2_signs_compensation.csv`).
- **Inversions de signe par mode.** Sur les 4 transitions de I1–I5, la plupart des 5000 colonnes changent de signe 2 ou 3 fois (1701 et 1953 colonnes). Seules 41 n'en changent jamais (`P2_sign_changes_per_mode.csv`).
- **Transitions 1→2, 2→2, 2→4, 4→2.** L'additivité est exacte pour D, chaque colonne, S_N et R_N (P2c). C'est une identité : chaque objet est une différence de valeurs aux premiers. Sur les 166 transitions avec p ≤ 1000 (`P2_transitions.csv`), le rapport médian \|R_union\|/(\|R_n\| + \|R_{n+1}\|) varie de 0,2 à 0,9 selon la classe, sans régularité exploitable.
- **Correction imposée par les sauts** (`P2_jump_complement.csv`).
  - Les colonnes b_j sont continues. Le saut w(p) = 1 de C en chaque premier est donc porté **entièrement** par le complément, pour tout N fini : R_N(p⁺) − R_N(p⁻) = 1 − O(N·ε) (P2f).
  - À ε fixé, le saut passe dans S_N quand N croît. À ε = 10⁻³p, S_N en porte 0,15 pour N = 100, 0,80 pour N = 1000 et 0,93 pour N = 5000 : c'est le phénomène de Gibbs.
  - Chaque premier partagé est réparti ½ / ½ entre ses deux écarts. Pour les écarts de premier à premier, D_n est indépendant de la convention : demi-saut ou continue à droite donnent un écart de 1,5·10⁻¹³, puisque w(p) = 1 aux deux bouts.

Figures :
- `figures/fig_P2_courbes_I1_I5.png` : courbes b_j, résultantes S_N contre C, complément ;
- `figures/fig_P2_matrice.png` : d_{j,n} signée pour j ≤ 200, et log₁₀\|d\| pour j ≤ 5000 sur les écarts p ≤ 1000.

## P3 : identifiabilité a priori, puis reconstruction locale

**Conditions par fenêtre logarithmique** (`P3_windows.csv`).
- Fenêtre gaussienne k = 5 : σ_u = L/10, FWHM_τ = 23,55/L ; Rayleigh 2π/L.
- On relève aussi le nombre et la densité d'événements, l'espacement Δu, la borne de repliement π/Δu des données par écart et le SNR attendu.
- Seuil τ_crit = 2π e^{2π/FWHM} : au-delà, l'espacement moyen des fréquences est inférieur à la FWHM.

| fenêtre x | L | FWHM | événements | π/Δu (écart max) | τ_crit | identif. / fus. / hors | pics | résidu | d̂ à la borne ±0,5 |
|---|---|---|---|---|---|---|---|---|---|
| 2–13 (I1–I5) | 1,87 | 12,58 | 9 | 6,2 | 10,4 | 0 / 13 / 0 | 3 | 0,185 | 3/3 |
| 2–100 | 3,91 | 6,02 | 35 | 6,2 | 17,8 | 1 / 12 / 0 | 7 | 0,145 | 5/7 |
| 10–10³ | 4,61 | 5,11 | 186 | 11,7 | 21,5 | 1 / 12 / 0 | 8 | 0,191 | 6/8 |
| 10²–10⁴ | 4,61 | 5,11 | 1245 | 26,9 | 21,5 | 1 / 12 / 0 | 6 | 0,297 | 3/6 |
| 10³–10⁵ | 4,61 | 5,11 | 9507 | 124 | 21,5 | 1 / 12 / 0 | 9 | 0,131 | 5/9 |
| 10⁴–10⁶ | 4,61 | 5,11 | 77454 | 1062 | 21,5 | 1 / 12 / 0 | 8 | 0,220 | 0/8 |
| 10⁵–10⁷ | 4,61 | 5,11 | 655434 | 5272 | 21,5 | 1 / 12 / 0 | 7 | 0,304 | 0/7 |
| 2–10⁷ | 15,42 | 1,53 | 665134 | 6,2 | 385 | 12 / 1 / 0 | 13 | 5,3·10⁻⁶ | 0/13 |

Mesures :
- La classification a priori (référence déclarée, `P3_classification.csv`) prédit correctement les fréquences identifiables : 18/18 sont retrouvées à FWHM/10 (P3a).
- Dans la fenêtre longue, les 13 fréquences sont retrouvées avec \|d̂\| ≤ 4·10⁻⁵, et le résidu tombe à 5·10⁻⁶.
- **À l'échelle I1–I5, aucune fréquence n'est identifiable localement** :
  - FWHM = 12,6 > τ_crit = 10,4 ;
  - il faudrait L ≥ 3,4, soit un rapport x_b/x_a ≥ 30, pour séparer seulement T₁ et T₂.
- Dans les fenêtres fusionnées, le d̂ ajusté atteint la borne ±0,5 pour 22 des 48 pics. **Une fausse partie radiale est un artefact de fusion.**
- P3b ÉCHOUE (77 % < 80 %) : la paire 21,02 / 25,01 (séparation 3,99 < FWHM 5,11) donne 2 pics dans 3 fenêtres.
  - Ces pics sont des maxima d'interférence de la transformée complexe, pas une résolution.
  - Voir `P3_fused_groups_aposteriori.csv`, avec le critère de séparation à 2σ ajouté a posteriori.
- **Repliement des données par écart** (`P3_aliasing_gap_data.csv`).
  - Pour 11 ≤ p ≤ 100, 100 % des écarts replient τ = 120 et 80 % replient τ = 60.
  - Dès p ≥ 10³, aucun écart ne replie τ ≤ 120.
  - C'est la cause de l'échec de la méthode C v1 d'E334.
- Les sous-fenêtres de Hann d'E334 C v2 ont une FWHM de 5,46 : 9 de ses 10 modes y sont fusionnés a priori.

## P4 : rigidité depuis les transitions

**Algèbre des transitions (identités).**
- Un mode à paramètres fixes vérifie automatiquement l'additivité des fenêtres (P4a : 2·10⁻¹⁶ sur 220 colonnes, unions de 2, 3, 5 et 10 écarts).
- Le rang des contraintes d'union au-delà des écarts élémentaires vaut **0** (P4b : 50 contre 50).
- La jacobienne des sommes par écart (9423 écarts × 56 paramètres de 14 modes) a le rang plein 56. Ajouter les lignes d'union ne change pas ce rang (conditionnement 62).
  - Les valeurs singulières normalisées forment deux groupes de 28 : ≈ 1, puis 0,03 à 0,15 (`P4_jacobian_singular_values.csv`). La moitié des combinaisons de paramètres est environ 10 fois moins contrainte par les écarts ; elle reste contrainte (mesure, non interprétée plus loin).
- Sur la figure P4, la prédiction k → k+1 suit |N_{k+1}| jusqu'à τ ≈ 45 (zone des modes identifiables ou faiblement fusionnés) et diverge au-delà.
- **Les transitions n'apportent aucune contrainte au-delà du télescopage.** Ce qui reste, ce sont les identités de ligne Σ_j d_{j,n} = D_n, c'est-à-dire les valeurs de C aux premiers.

**Ajustement indépendant contre conjoint** (fenêtres [10^k, 10^{k+3}], k = 1..4 ; FWHM 3,41 ; 14 modes détectés dans la fenêtre 1 ; `P4_*.csv`).

| fenêtre | indépendant | conjoint (paramètres communs) | prédiction depuis k − 1 |
|---|---|---|---|
| 10–10⁴ | 0,070 | 0,262 | — |
| 10²–10⁵ | 0,084 | 0,294 | 1,530 |
| 10³–10⁶ | 0,058 | 0,299 | 1,355 |
| 10⁴–10⁷ | 0,114 | 0,249 | 1,123 |

Mesures :
- **Modes identifiables** (14,13 ; 21,02 ; 25,01).
  - Les paramètres sont stables d'une fenêtre à l'autre : étendue de T ≤ 4,2·10⁻³, de d ≤ 2,9·10⁻³.
  - L'ajustement conjoint redonne T à 10⁻⁸ et d ≈ 10⁻⁷.
  - Résidu de bande : prédiction 1,8·10⁻⁴, conjoint 6,7·10⁻⁷ (P4f, a posteriori).
- **Modes fusionnés.**
  - Les paramètres « locaux » (d, m, ψ, et T jusqu'à ± FWHM) varient d'une fenêtre à l'autre.
  - La prédiction de bande échoue (0,98).
  - Les ajustements indépendants absorbent les groupes non résolus par des paramètres propres à chaque fenêtre ; leur faible résidu n'est pas intrinsèque.
  - D'où les ÉCHECS de P4c et P4d, conservés.
- **Prédiction des D_n** (`P4_Dn_prediction.csv`), rapport rms R / rms D :

  | Jeu de modes | 10³–10⁴ | 10⁴–10⁵ |
  |---|---|---|
  | 14 modes locaux ou conjoints | 0,99 à 1,05 | 0,99 à 1,05 |
  | 106 modes E334 | 0,898 | 0,990 |
  | référence, N = 1000 | 0,539 | 0,918 |
  | référence, N = 5000 | 0,184 | 0,711 |

## P6 : audit d'E334

Voir `AUDIT_E334_REQUALIFICATION.md`.
- C5 est reclassé PASS PARTIEL, a posteriori : la médiane passe, le maximum 0,093 vient de la fusion de C4.
- La méthode C v2 et C4–C6 sont a posteriori.
- J1 est un critère placé sous le plancher numérique.
- Cause de chacun des six échecs :
  - C1–C3 : repliement des données par écart, quantifié en P3 ;
  - C4 et C6 : résolution (FWHM des sous-fenêtres 5,46, 9 modes sur 10 fusionnés) ;
  - J1 : plancher numérique.
- La prédéclaration d'E334 n'est pas vérifiable depuis git (un seul commit).

## Identité, mesure, non conclu

- **Identités** : P1 (formule explicite contre une fonction test lisse), P2a, P2c, P2f, P4a, P4b. Leur exactitude numérique n'est pas une découverte.
- **Mesures** (finies) :
  - complément par écart en fonction de N ;
  - compensation et signes ;
  - identifiabilité par fenêtre ;
  - stabilité inter-fenêtres des modes identifiables ;
  - échec de la rigidité pour les modes fusionnés.
- **Non conclu** :
  - aucune conclusion sur RH ;
  - une valeur d̂ ≈ 0 pour un mode identifiable est une mesure finie, pas une preuve ;
  - aucune contrainte sur β n'est tirée des transitions : elles n'en contiennent aucune au-delà du télescopage.

## Réponse mesurée à la question centrale

1. **Transitions.** Elles n'imposent aucune contrainte nouvelle : l'additivité est automatique pour des modes à paramètres fixes, et le surcroît de rang est nul.
2. **Sauts.** Le saut en chaque premier est porté en totalité par le complément, pour tout N fini, car les colonnes sont continues. La seule « correction » imposée est la répartition ½ / ½, qui découle de la convergence au demi-saut.
3. **Écarts individuels.** Les reproduire exige beaucoup de modes : sur I1–I5, \|R\| ≤ 1,4·10⁻³ à N = 5000. Sur [10⁴, 10⁵], 5000 modes de référence laissent encore 71 % du RMS.
4. **Contrainte effective : l'invariance inter-fenêtres des paramètres intrinsèques.** Elle est satisfaite par les modes identifiables à 4·10⁻³ près sur T. Elle est violée par les « modes » locaux qui fusionnent plusieurs fréquences. C'est une contrainte d'**identifiabilité**, qui distingue un vrai mode d'une fusion (les fusions produisent des d̂ aux bornes). Ce n'est pas une contrainte nouvelle sur β.
5. **Résultante collective.** Elle est conservée partout : l'identité P1 tient à 10⁻¹².

## Fichiers

- Scripts : `common_e336.py`, `matrix.py` (P1, P2), `local_reconstruction.py` (P3), `rigidity.py` (P4), `validate.py` (V0, V1, P6a, journal), `run_all.py`.
- `results/` :
  - `criteres_predeclares.json`, `journal.md`, `run_all.log` ;
  - `checks_*.json` ;
  - `P1_*.csv`, `P2_*.csv`, `P3_*.csv`, `P4_*.csv`, `V_E334_vs_reference.csv` ;
  - résumés `*_summary.json` ;
  - premier passage de P4 conservé : `P4_run1_*`.
- `figures/` : `fig_P2_courbes_I1_I5.png`, `fig_P2_matrice.png`, `fig_P3_identifiabilite.png`, `fig_P4_rigidite.png`.
- `AUDIT_E334_REQUALIFICATION.md`.
