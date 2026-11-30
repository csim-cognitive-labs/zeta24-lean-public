# E335 : ancre arithmétique du premier zéro, trois premières arrivées, rupture hypothétique

Entrée du producteur : les nombres premiers et leurs puissances, crible jusqu'à X = 1e8 (5 761 455 premiers, 5 762 859 atomes).
Sorties du producteur : fréquences, exposants β, phases, coefficients modaux, contacts, contributions par écart.
Les hauteurs publiées (Odlyzko), le certificat E176 et l'intervalle E185 ne servent qu'en validation, dans un script séparé exécuté après.

Aucun fichier Lean n'est modifié, aucun commit n'est fait. E334, E185, E239 et E41 ne sont pas modifiés.
Les outils de E334 sont copiés dans `common_e335.py` ; E334 elle-même n'est pas importée.

Exécution : `python3 run_all.py` (≈ 6 min 30 s : reconstruction 353 s, validation et partie hypothétique 36 s).
Bibliothèques : numpy, scipy, mpmath (piégé), matplotlib Agg.

**Bilan : 49 PASS, 5 FAIL** sur 54 contrôles (`results/journal.md`). Les cinq échecs sont conservés et expliqués plus bas (B2, X6, X7, V3, R2).
Une précision numérique n'est jamais une preuve. E335 ne remplace ni le certificat E185 ni les démonstrations Lean. Aucune conclusion n'est tirée sur RH.

## Protocole

### Critères prédéclarés

`results/criteres_predeclares.json` a été écrit avant toute exécution du producteur. Seul un test unitaire de deux fonctions auxiliaires avait tourné.

Deux extensions demandées par l'auteur ont été ajoutées au même fichier, elles aussi avant la première exécution :
- `extension_trois_arrivees` ;
- `conservation_integrale_rupture`.

L'empreinte SHA-256 du fichier final est enregistrée dans `criteres_predeclares.sha256`. Elle est vérifiée au début (P0) et à la fin (P1) de l'exécution.

Une première exécution a été interrompue avant la partie B, pour cause de lenteur. La base brute a ensuite été vectorisée, sans changer ni les formules ni les critères.

### Non-circularité

| Contrôle | Résultat |
|---|---|
| NC1 | `common_e335.py`, `reconstruct_anchor.py` et `reconstruct_regime.py` ne contiennent aucune des chaînes suivantes : `odlyzko`, `zetazero`, `zeta`, `ζ`, `siegel`, `14.134`, `21.022`, `25.010`, `e176`, `e185`. PASS. |
| NC2 | Neuf fonctions mpmath sont piégées : `zeta`, `zetazero`, `siegelz`, `siegeltheta`, `grampoint`, `riemannr`, `primezeta`, `altzeta`, `secondzeta`. Aucune n'est appelée. PASS. |
| NC3 | Un crochet d'audit journalise les fichiers ouverts. Aucun fichier de `data/`, aucun fichier de critères, aucun fichier d'une autre expérience n'est ouvert pendant la reconstruction (757 ouvertures, toutes des bibliothèques). PASS. |
| NC4 | Empreintes SHA-256 : premiers `a7eead53…`, atomes `e1ab0be9…`, sources (voir `non_circularity.json`). PASS. |

## A. Reconstruction du premier mode depuis les premiers

### Méthode

La méthode est celle de E334-A :
- transformée fenêtrée des atomes Λ(n)/√n en u = log n ;
- fond analytique soustrait, normalisation −u e^{−u/2}/2 (le mode devient e^{(β−1/2)u}cos(Tu)) ;
- fenêtre gaussienne tronquée à ±5s sur [0,5 ; log X], grille τ ∈ [5, 66] au pas 0,01 ;
- ajustement conjoint de pics gaussiens exacts (T, d, log m, ψ) ;
- premier mode = composante de plus basse fréquence au-dessus de 8, sans aucune fenêtre centrée sur une valeur cible.

### Résultats (X = 1e8)

| Grandeur | Valeur | Incertitude |
|---|---|---|
| T̂₁ | 14,134725141735 | 2,1·10⁻⁷ : étendue sur 10 variantes (X = 1e6…1e8 ; k = 4, 5, 6 ; ua = 0,5, 1, 2 ; Hann à transformée exacte). Sans Hann ni k = 4 : 10⁻¹⁰ |
| m̂₁ (coefficient normalisé, multiplicité lue) | 1,0000000007 | |
| ψ̂₁ (phase du coefficient normalisé) | −2,6·10⁻¹² | |
| Amplitude intrinsèque brute 1/\|ρ̂₁\| (canal R(u), X = 1e7) | \|ρ̂₁\| = 14,143562 | |
| Phase brute θ̂₁ = arg ρ̂₁ | 1,535437636 (X = 1e7) ; 1,535437741 (X = 1e6) | |
| Résidu relatif local de l'amas | 1,8·10⁻⁷ | |

Données brutes : `A_transform_X1e8_raw.csv`, `A_first_mode_variants.csv`, `A_beta_multiwindow.csv`, `A_beta_iterations.csv`.

### Cinq estimateurs de β₁

| Estimateur | Canal | β̂₁ | Erreur |
|---|---|---|---|
| (i-a) pente de phase en τ du pic gaussien | normalisé (garde e^{(β−1/2)u}) | 0,4999999999 | étendue 2,4·10⁻⁷ |
| (i-b) pente d'amplitude sur 8 fenêtres successives (s = 0,6) | normalisé | 0,5000000000 | erreur type 1,6·10⁻⁹ |
| (ii-a) pente d'amplitude du champ **brut** dC = dJ₀ − dF, modèle −e^{βu}e^{iTu}/u, itéré jusqu'à pente nulle | **brut, aucune normalisation** (lit β lui-même, pas β − 1/2) | 0,4999999989 | 2,6·10⁻⁹ ; coefficient brut \|a\| = 1,00000002 |
| (ii-b) même estimateur sur la seule mesure discrète Σ D_n δ_{milieu de l'écart} | **brut, corrections D_n seules** | 0,49996 | 1,7·10⁻⁵ (biais de discrétisation au milieu de l'écart) |
| (iii) inversion β = T cot θ̂ | phase brute | 0,499994 (X = 1e7) ; 0,499992 (X = 1e6) | |

Les estimateurs normalisés gardent le facteur e^{(β−1/2)u} : aucune normalisation n'est aveugle à β. Les estimateurs bruts n'appliquent aucune normalisation.

### Lecture

| Identité | Mesure | Non conclu |
|---|---|---|
| Contre une fenêtre gaussienne, la formule explicite fait de la transformée une somme exacte de pics. Le niveau de 10⁻¹⁰ mesure la cohérence entre les premiers et cette identité (voir E334). | Les cinq estimateurs donnent β̂₁ = 1/2, de 10⁻¹⁰ (normalisé) à 4·10⁻⁵ (D_n seules). | Aucune preuve : X est fini et la reconstruction est numérique. |

## B. Convergence en X, cinq sources

Horizons : X = 10², 3·10², 10³, …, 10⁸ (`B_convergence.csv`, `fig_B_convergence.png`).

### Critère d'identifiabilité (prédéclaré)

À chaque X :
- (a) au moins deux composantes au-dessus de 8 ;
- (b) deux maxima locaux distincts de |N|, séparés par un creux inférieur à 0,9 × la plus petite des deux hauteurs ;
- (c) hauteur du premier pic supérieure à 3 × RMS du résidu de l'ajustement.

L'horizon est le plus petit X tel que (a), (b) et (c) tiennent pour tout X' ≥ X, avec |T(X') − T(1e8)| < 0,05 et |β(X') − β(1e8)| < 0,05.

### Résultats

| Source | Horizon | T̂₁ − T̂₁(5) à 1e8 | β̂₁ à 1e8 | Ce que la source ajoute réellement |
|---|---|---|---|---|
| (5) premiers et puissances, fond analytique soustrait | **300** (T̂₁ = 14,1377 ; à 1e3 : 14,13565 ; à 1e4 : erreur 10⁻⁸) | 0 | 0,5000000 | Signal complet : référence. |
| (2) premiers et puissances, sans fond | 300 | 7,8·10⁻⁹ | 0,5000000 | Le fond ne compte qu'aux petits X et au niveau de 10⁻⁸ : sa transformée à τ ≈ 14 est quasi nulle. |
| (3) corrections D_n par écart (canal J, J₀ au demi-saut, F = li − log 2 + ∫…), placées au milieu de l'écart en u | 3·10⁴ | −1,3·10⁻³ | 0,4984 | Même information, dégradée par la discrétisation d'un écart en un point (les grands écarts en u aux petits p). |
| (1) premiers seuls, sans puissances | **10⁶ (FAIL B2)** | **+3,3·10⁻²** | **0,485** | **Biais** dû à l'omission des puissances. Les atomes p² manquants portent un terme lisse en √x et des modes de θ(√x) aux fréquences T/2 (12,5, 15,2, …), amortis en e^{−u/4}. Ils déplacent le pic de 0,03 et l'exposant de 0,015. Les puissances sont donc nécessaires, pas facultatives. |
| (4a) rangs seuls : atomes en li⁻¹(n) | aucune fréquence | | | Hauteur/RMS au maximum le plus proche de T̂₁ : 0,004 à 1e8 (maximum 2,2 à 1e6). Rien. |
| (4b) classes mod 6 des écarts aux positions li⁻¹(n) | aucune fréquence | | | Hauteur/RMS 0,59 à 1e8. Rien. |

B4 PASS : la grammaire seule (suite des classes, sans les tailles exactes de position) ne fait apparaître aucune fréquence du spectre de référence.

## C. Fenêtres I1–I5

### Définitions

- D_n = ΔJ₀ − ΔF est exact, les événements internes compris.
- d₁,ₙ = b₁(p_{n+1}) − b₁(p_n), avec b₁ = −2 Re Ei(ρ̂₁ log x) et ρ̂₁ = β̂₁ + iT̂₁ **reconstruits**.
- La branche Ei(ρ log x) est vérifiée contre l'intégrale −2∫x^{β−1}cos(T log x)/log x dx à 6·10⁻¹⁶ près (C2).

`C_windows_reconstructed.csv`, `C_transitions_reconstructed.csv`, `fig_C_windows_I1_I5.png`.

### D_n = d₁,ₙ + R_{n,1}

| Fenêtre | Écart | Événements internes | D_n | d₁,ₙ (reconstruit) | R_{n,1} | R après 5000 hauteurs publiées (validation) |
|---|---|---|---|---|---|---|
| I1 [2,3] | 1 | – | −0,01830 | −0,13259 | +0,11429 | +0,00138 |
| I2 [3,5] | 2 | 4 | +0,05876 | +0,17945 | −0,12069 | +0,00001 |
| I3 [5,7] | 2 | – | −0,11670 | −0,26745 | +0,15075 | −0,00032 |
| I4 [7,11] | 4 | 8, 9 | +0,00227 | +0,01421 | −0,01195 | +0,00026 |
| I5 [11,13] | 2 | – | +0,19494 | +0,31653 | −0,12159 | −0,00016 |

### Transitions

| Transition | ΔD | Δd₁ | ΔR₁ | Signes (D, d₁, R) |
|---|---|---|---|---|
| 1→2 (I1→I2) | +0,0771 | +0,3120 | −0,2350 | +, +, − |
| 2→2 (I2→I3) | −0,1755 | −0,4469 | +0,2714 | −, −, + |
| 2→4 (I3→I4) | +0,1190 | +0,2817 | −0,1627 | +, +, − |
| 4→2 (I4→I5) | +0,1927 | +0,3023 | −0,1096 | +, +, − |

### Lecture

- d₁,ₙ dépasse D_n en valeur absolue sur chaque fenêtre (rapport 1,6 à 7,2).
- R_{n,1} est du même ordre que D_n et de signe opposé à d₁ dans chaque transition. Le premier mode ne reconstruit aucun écart.
- La reconstruction d'un écart est collective. RMS de R sur les 30 premiers écarts :

| N | 1 | 2 | 3 | 100 | 5000 |
|---|---|---|---|---|---|
| RMS | 0,347 | 0,309 | 0,275 | 0,045 | 0,0024 |

- Validation : d₁,ₙ reconstruit et publié s'accordent à 6·10⁻¹¹ (V7).

## D. Contacts depuis la phase mesurée

C_k = exp((θ̂₁ + kπ)/T̂₁), k = 0…5, avec θ̂₁ mesuré sur le mode brut x^ρ/ρ par la transformée de R(u) = e^{−u/2}(ψ − x + ½log(1 − x⁻²)) (méthode de E334-D).

On obtient C₀ = 1,11475, C₁ = 1,39221, C₂ = 1,73872, … (`D_contacts.csv`, `fig_D_contacts.png`).

### Identités (D1, D2)

- T = π/log(C_{k+1}/C_k) restitue T̂₁ à 10⁻¹⁴.
- β = T cot(T log C_k) restitue T̂₁ cot θ̂₁ à 2·10⁻¹³.
- Le mode reconstruit touche son enveloppe ±1 aux contacts.

### Classement honnête

- **Restitution, aucune information nouvelle.** Les contacts sont des fonctions de (T̂₁, θ̂₁) déjà ajustés, et leur inversion rend ce qu'on a mis.
- **Information indépendante.** θ̂₁ est un nombre mesuré séparément : c'est le coefficient complexe du canal brut R(u), estimé à fréquence et exposant fixés par la partie A. Il donne donc un troisième estimateur de β, (iii) = 0,499994. C'est une seconde lecture des mêmes paramètres (arg ρ), pas une contrainte nouvelle.

## E. Comparaison avec E185 et Lean

| Item | E185 (certificat externe Arb, historique) | Lean (démontré) | E335 (mesuré) | Ce que E335 ne peut pas certifier |
|---|---|---|---|---|
| Existence | Changement de signe de Z sur [14,1 ; 14,2] ; T₁ ∈ [14,13472514173469 ± 5,52·10⁻¹⁵] | `zeta_box_certificate_fifteen`, `upperCountWithMultiplicity_fifteen` : N(15) = 1 | Composante à 14,134725141735. Écart à E185 : 2,4·10⁻¹³ (V1, V2 PASS). Hors de l'intervalle strict, à 44 rayons (V3 FAIL, attendu). | L'existence : une transformée finie n'est pas un certificat. |
| Unicité jusqu'à 15 | N(14) = 0, N(15) = 1 (Turing, Backlund) | N(15) = 1 | Aucune composante dans ]8, T̂₁[ ni dans ]T̂₁, T̂₂[ (V5) | Non : une absence de pic au-dessus d'un seuil n'est pas un comptage. |
| Simplicité | Total avec multiplicité = 1 | N(15) = 1 avec multiplicité | m̂₁ = 1,0000000007 | Non : une paire serrée sous la résolution σ_τ ≈ 0,56 imiterait un pic de poids 2, et m̂ est une mesure. |
| Ligne critique | Signe de Z + comptage | `anchor_canonical_one` | β̂₁ = 1/2 : 10⁻¹⁰ (i), 10⁻⁹ (ii-a), 6·10⁻⁶ (iii) | Non : mesure finie. |
| Aucun zéro plus bas | N(14) = 0 | Comptage + `canonicalZero_one_bottom` | Aucune composante entre 8 et T̂₁ | Non, et rien sous τ = 8 n'est examiné. |

**Verdict E185.** E335 retrouve indépendamment, depuis les seuls premiers, la valeur certifiée par E185 (écart 2,4·10⁻¹³). Il ne la certifie pas. Le certificat reste E185 (externe) et, dans le dépôt, les théorèmes Lean cités.

## F. Audit des expériences antérieures (premier mode, résultats non modifiés)

| Expérience | Reconstruction depuis les premiers | Restitution ou circularité |
|---|---|---|
| E41 (`research/prime_zero_inverse_certification_20260825`) | Aucune | Partie A : rang du premier puis `mp.zetazero` (solveur ; circulaire pour une reconstruction ; le rang interne vaut l'ordinal). Partie B : inversion algébrique de deux contacts issus de traces calculées depuis des hauteurs connues (restitution). Partie C : montre seulement qu'un premier et un indice de cellule laissent un intervalle de hauteurs. |
| E185 | Aucune (ce n'est pas son objet) | Certificat par évaluation de la fonction analytique en intervalles. Non circulaire pour ce qu'il certifie (comptage, signe, intervalle) ; il ne lit aucun premier. |
| E239 | Aucune | Hauteurs obtenues par `findroot` sur Ξ (évaluation analytique) ; ensuite contributions et parts par fenêtre. Mesure de restitution ; les comptages sont cités de Lean. |
| E334 (premier mode) | **Oui** : τ̂₁ = 14,1347251417 et d̂₁ depuis les premiers, contrôles I1–I4 | Partie D (contacts, inversion) : restitution, déclarée comme telle par E334. |

E335 reprend le moteur de E334 (copié) dans une exécution indépendante. Il ajoute :
- les estimateurs bruts (ii-a), (ii-b) ;
- la convergence par source ;
- les fenêtres I1–I5 ;
- l'extension à trois arrivées et la partie hypothétique.

## Extension 1 : trois arrivées certifiées et régime initial

### Mêmes estimateurs pour j = 1, 2, 3 et pour l'arrivée suivante (j = 4)

| j | T̂_j | u_T | β̂ (i-a) | β̂ (i-b) | β̂ (ii-a) brut | β̂ (ii-b) D_n | β̂ (iii) | m̂_j | Écart à E176 / publié (validation) |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 14,134725141735 | 2·10⁻⁷ | 0,4999999999 | 0,5000000000 | 0,4999999989 | 0,49996 | 0,499994 | 1,0000000007 | +2,4·10⁻¹³ |
| 2 | 21,022039625742 | 6·10⁻⁷ | 0,5000000005 | 0,50000004 | 0,50000005 | 0,49992 | 0,500012 | 0,99999999 | −1,3·10⁻⁸ |
| 3 | 25,010857591668 | 8·10⁻⁷ | 0,5000000004 | 0,5000002 | 0,4999999 | 0,50004 | 0,499997 | 0,99999999 | +1,2·10⁻⁸ |
| 4 (suivante) | 30,424876127 | 3·10⁻⁵ | 0,50000001 | 0,4999990 | 0,500010 | 0,50008 | 0,499992 | 0,9999999 | +1,3·10⁻⁹ (W3) |

Les phases brutes θ̂_j et les |ρ̂_j| sont dans `reconstruction_summary.json`.

Les contributions locales d_{j,n} sur les 30 premiers écarts, avec R après N = 1, 2, 3, 4 et 13 modes reconstruits, sont dans `R_gaps30_reconstructed.csv`. La référence publiée (N = 1, 2, 3, 100, 5000) est dans `R_gaps30_published.csv`.

d_{j,n} reconstruit et publié s'accordent à 1,7·10⁻⁸ (W5). On a |R_n| ≤ 0,0062 après 5000 hauteurs publiées sur les 30 écarts (W4).

### Régime initial

| Propriété | Certifié par comptage (Lean / E176) | Identité analytique | Estimation numérique (E335) |
|---|---|---|---|
| Z1, Z2, Z3 existent et sont les seuls jusqu'à 28 | N(15) = 1, N(22) = 2, N(28) = 3 (`upperCountWithMultiplicity_fifteen/_twentytwo/_twentyeight`) ; E176 (coupures 14/17/23/28) | – | Trois composantes, aucune autre entre 8 et 28 (W2) |
| d₁ = d₂ = d₃ = 0 | `first_three_zeros_control` : les trois premiers membres sont ON | Un membre ON coïncide avec son miroir | \|d_j\| ≤ 5·10⁻¹⁰ (i-a), ≤ 1,3·10⁻⁷ (ii-a) (X3, X4) |
| T1 < T2 < T3 | E176 : boules disjointes | – | 14,1347 < 21,0220 < 25,0109 |
| Simplicité | Comptage avec multiplicité | – | m̂_j = 1 à 10⁻⁸ |

**Point 5.** L'absence de tout zéro OFF supplémentaire dans la région ≤ 28 est portée par le **comptage** démontré dans Lean (N(28) = 3, ensemble des trois membres ON), et non par la transformée. W2 n'en est qu'une mesure concordante.

### Propriétés communes aux trois arrivées (mesurées)

- coefficient modal m̂ = 1 ;
- phase normalisée ψ̂ ≈ 0 ;
- exposant nul ;
- coefficient brut |a| = 1 ;
- θ̂_j = arg ρ_j.

Sur la ligne, ces propriétés sont toutes des **identités** de la formule explicite pour des membres simples ON. Elles ne disent rien de la transmission.

### Arrivée suivante et recherche d'une contrainte de conservation (sans la supposer)

**X5 (PASS).** La 4e composante, de paramètres inconnus du producteur, est lue avec d₄ = 1,4·10⁻⁸ (i-a) et 1,0·10⁻⁵ (ii-a). C'est une mesure. La conservation y est observée, non déduite.

**X6 (FAIL) : transitions grammaticales.** On restreint l'estimateur brut aux seules D_n d'une classe (g_{n−1} mod 6, g_n mod 6), sur tout l'horizon 1e8 :

| Classe | 0→4 | 2→4 | 4→0 | 0→0 | 2→0 | 4→2 | 0→2 |
|---|---|---|---|---|---|---|---|
| β̂₁ | 0,498 | 0,474 | 0,551 | 0,605 | 0,619 | 0,641 | 0,685 |
| Erreur type | 0,05 à 0,19 selon la classe |
| \|a₁\| | 0,70 | 0,83 | 0,28 | 0,19 | 0,13 | 0,13 | 0,06 |

- Les classes 2→2 et 4→4 n'existent pas au-delà de 3, 5, 7 : un nombre parmi p, p + g₁, p + g₁ + g₂ serait multiple de 3. C'est l'alternance compilée.
- Aucune classe ne porte β à elle seule : chacune est un sous-échantillon déformé du champ, pas une copie amincie.
- C'est la forme mesurée de `LocalGlobalGapMatrix.transitions_no_constraint_beyond_telescoping` : les transitions n'imposent rien au-delà du télescopage, pour toute position radiale. Le critère prédéclaré attendait un accord à 0,05 ; il échoue.

**X7 (FAIL) : matrice locale–globale, 30 premiers écarts.**
- La sensibilité |∂d₁,ₙ/∂β| = |−2[Re x^ρ/ρ]| dépasse le résidu R_{n,13} sur 93 % des écarts. Le critère prédéclaré, « sensibilité < résidu », était mal choisi ; il échoue.
- Mesure utile : un écart isolé, une fois connu le complément de 13 modes, fixe β₁ à ±0,17 près (médiane |R|/|S|).
- Avec le complément publié de 5000 hauteurs (validation, conditionnel), l'inversion par écart donne β₁ ∈ [0,488 ; 0,501], soit 1,9·10⁻³ en médiane.
- Ceci est de l'**identifiabilité conditionnelle** : β est lu si tout le reste est connu. Ce n'est pas une contrainte qui impose β depuis les premiers.

## Extension 2 : première rupture hypothétique et conservation intégrale

**Hypothétique, paramétrique.** Le quadruplet ρ, ρ̄, 1 − ρ̄, 1 − ρ a β = 1/2 ± d, T_off ∈ {29 ; 39}, m = 1. Ce n'est jamais un zéro, et aucune conclusion n'en est tirée sur la fonction de référence.

Cadre :
- famille de référence : 5000 hauteurs publiées ;
- horizon : 1228 écarts de premiers jusqu'à 10⁴, fenêtres de 12 écarts ;
- premiers, puissances et poids jamais modifiés ;
- aucun mode réajusté d'une fenêtre à l'autre.

Script : `hypothetical_rupture.py`. Sorties : `rupture_*.csv`, `fig_rupture_conservation.png`.

### Les sept vérifications simultanées

| Item | Identité analytique | Mesure expérimentale | Nouvelle contrainte de rigidité |
|---|---|---|---|
| 1. Positions des premiers et puissances | Inchangées par construction : seul le côté spectral est perturbé | – | – |
| 2. Poids exacts | Inchangés | – | – |
| 3. D_n sur chaque écart | Défaut q_n = contribution du quadruplet, jamais nul (H3) ; pair en d (H1, exact) ; écart à d = 0 d'ordre d² (H2 : rapport 4,007) | Sur I1–I5, RMS(q) ≈ 0,15 contre RMS(R₅₀₀₀) = 6,5·10⁻⁴, soit 230 fois plus, **dès d = 0,01** ; somme par fenêtre jamais nulle (R1) | – |
| 4. Courbe C(x) = J₀ − F | – | sup \|S₅₀₀₀ − C\| = 0,11 contre 1,65 avec le quadruplet ; accord de signe 99,7 % contre 83,0 % (R5) | – |
| 5. Trois arrivées ON certifiées | N(28) = 3 inchangé : la rupture est au-dessus de 28 (`first_rupture_profile` : toute arrivée basse est au-dessus de 28, N ≥ 5 à sa hauteur, déficit N − N₀ ≥ 2) | d_{j,n} des trois arrivées inchangés | – |
| 6. Rencontres collectives du champ (signe de C dans les écarts ouverts) | – | Détruites à 17 % par une insertion non compensée | – |
| 7. Contacts individuels et (β, T) | L'inversion restitue (1/2 ± 0,1 ; 29) à 4·10⁻¹³ ; contacts distincts de ceux de la ligne à la même hauteur ; aucune égalité imposée (R6) | – | – |

Contrôle complémentaire (R7). La transformée des premiers (X = 1e8) a un résidu de 10⁻⁷ près de 29 et de 39, alors qu'un membre hypothétique y produirait un pic de 0,91. Les premiers jusqu'à 1e8 ne montrent donc aucun mode à ces hauteurs. C'est une mesure : sous 28, le certificat est le comptage Lean.

### Point décisif

Le défaut mesuré en (a) est le **défaut d'insertion** de deux fréquences supplémentaires. Il ne dépend presque pas de d (correction d'ordre d²). Deux membres ON insérés à la même hauteur produiraient le même défaut, comme le démontre `insertTwo_not_reconstruct_onLine_pair`. Il exclut une insertion dans la famille authentique ; il ne teste pas la position radiale.

### Les quatre cas

| Cas | Identité | Mesure | Compatibilité |
|---|---|---|---|
| (a) non compensé | Défaut q_n ≠ 0 partout | Voir ci-dessus | Incompatible, finie et globale (insertion) |
| (b) compensé par K modes, amplitudes et phases complexes fixes sur tout l'horizon | – | K = 20, 10 fenêtres (120 équations, 40 inconnues) : résidu 0,16 dans les fenêtres, 0,13 hors, contre un défaut non compensé de 0,08. La compensation n'aboutit même pas dans les fenêtres (R2 FAIL : le critère « hors > 10 × dans » suppose un « dans » petit) | Ni finie ni globale à K = 20 |
| (c) compensation exacte sur un nombre fini de fenêtres | Si 2K ≥ nombre d'équations, le système est de rang plein | K = 100, 8 fenêtres : rang 96/96, résidu 8,6·10⁻¹⁶ (R3). Hors des fenêtres : 0,26, contre 0,08 non compensé (R4) ; 2,8 pour 16 fenêtres. Dès 192 équations (rang 176 < 192), le résidu remonte | **Compatibilité finie exacte possible, jamais transportée** : la compensation dégrade l'extérieur |
| (d) compensation exacte sur toutes les fenêtres et le champ entier | Exclue pour toute insertion ou remplacement dans la famille authentique, par l'unicité de représentation : `cpow_series_fibre_sum_zero`, `no_intruder`, `recovers_member`, `insertTwo_not_reconstruct`, `replacement_not_reconstruct` | Mesure de (c) hors fenêtres : la croissance du résidu hors fenêtres est la forme finie de cette unicité | Ces théorèmes **n'excluent pas** une famille authentique qui contiendrait déjà un membre OFF. Dans ce cas, il n'y a rien à insérer ni à compenser : la famille entière, OFF compris, reconstruit les mêmes premiers. |

**Compatibilité finie et compatibilité globale exacte sont distinctes.**
- La compatibilité finie est toujours atteignable avec assez de paramètres.
- La compatibilité globale exacte est fixée par l'unicité.
- Ni l'une ni l'autre ne dit si la famille authentique a un membre OFF.

### Théorème recherché : résultat

**Aucune propriété arithmétique indépendante n'est trouvée.** Toutes les colonnes « nouvelle contrainte de rigidité » sont vides.

Ce que E335 établit :
- des identités : télescopage, parité en d, branche Ei, unicité d'insertion ;
- des mesures finies.

Aucune n'utilise l'absence universelle d'OFF, et aucune n'interdit la première rupture.

### Forme exacte de ce qui manque

Une borne, démontrée depuis les seuls événements premiers exacts (positions et poids Λ), de la part collective du reste au-delà de l'arrivée.

Cette borne doit avoir un exposant strictement inférieur à 1/2 + d, où 1 − β_l = 1/2 + d est la partie réelle du miroir de l'arrivée basse. On peut l'écrire de façon équivalente comme une loi pondérée bornée |Σ r_n p_n^{−α}| ≤ B avec α < 1 − β_l.

Cette propriété a la force d'un demi-plan sans zéro. Sa forme universelle est RH : `first_rupture_forbidden_iff` (interdire toute arrivée basse ⟺ RH).

### Conditions nécessaires pour interdire la première rupture

| Condition | Statut |
|---|---|
| Comptage à hauteur finie (N(15), N(22), N(28)) | Démontré (Lean) ; local, jusqu'à 28 seulement |
| Profil d'une arrivée basse : au-dessus de 28, N ≥ 5, déficit ≥ 2, enveloppe plus faible que la ligne | Démontré (`first_rupture_profile`) ; il décrit la rupture, il ne l'exclut pas |
| Unicité de représentation | Démontrée ; elle exclut l'insertion et le remplacement, pas un membre OFF authentique |
| Transitions grammaticales | Démontré : aucune contrainte au-delà du télescopage |
| Borne du reste d'exposant < 1 − β_l, ou loi au poids p^{−α} | Non démontrée ; force d'un demi-plan sans zéro, de RH sous forme universelle |

### Raccordement à `arrival_low_contradiction` (DemonstrationChain.lean:484)

Les hypothèses du théorème sont inchangées :
- ancre h₁ ;
- passage qui monte depuis un membre ON ;
- historique ON hHist ;
- arrivée basse hBelow : β_l < 1/2.

Le contexte contient déjà les formes fermantes `hResidualCloses`, `hWeightedCloses` et `hMirrorCloses`. Il manque l'antécédent de l'une d'elles. Une impossibilité démontrée de la forme ci-dessus fournirait directement cet antécédent, c'est-à-dire la ligne `hObligation : False`.

Rien de ce que mesure E335 ne la fournit : les mesures sont finies et le défaut d'insertion ne lit pas la position radiale.

## Échecs (conservés)

| Id | Contenu |
|---|---|
| B2 | Premiers seuls : horizon 10⁶, biais T de 3,3·10⁻², β = 0,485. Les puissances sont nécessaires. |
| X6 | Aucune classe de transition ne porte β seule (0,47 à 0,68). |
| X7 | Seuil prédéclaré mal choisi. Mesure : β est fixé localement à ±0,17 avec 13 modes, conditionnellement au complément. |
| V3 | Mesure hors de l'intervalle certifié E185 de 5,5·10⁻¹⁵, attendu : 2,4·10⁻¹³. |
| R2 | 20 modes ne compensent pas même dans les fenêtres. |

## Fichiers

- Code :
  - producteur, qui ne lit aucune donnée : `common_e335.py`, `reconstruct_anchor.py`, `reconstruct_regime.py` ;
  - validation : `validate_anchor.py` ;
  - partie hypothétique, après validation : `hypothetical_rupture.py` ;
  - orchestration : `run_all.py`.
- `results/` :
  - critères : `criteres_predeclares.json` et `.sha256` ;
  - journal et non-circularité : `journal.md`, `run_all.log`, `non_circularity.json` ;
  - synthèses : `reconstruction_summary.json`, `regime_summary.json`, `validation_summary.json`, `rupture_summary.json` ;
  - tables CSV : A_*, B_*, C_*, D_*, R_*, matrix_*, transitions_*, rupture_* ;
  - `checks_*.json`, `recovered_*.npz`.
- `figures/` :
  - `fig_B_convergence.png` (convergence) ;
  - `fig_C_windows_I1_I5.png` (I1–I5 avec D_n, d₁, R, et le complément à N = 1, 2, 3, 100, 5000) ;
  - `fig_D_contacts.png` (contacts) ;
  - `fig_rupture_conservation.png` (rupture hypothétique, cas a/b/c).
