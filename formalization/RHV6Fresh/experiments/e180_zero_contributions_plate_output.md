# E180 — Contributions des zéros et reconstruction du reste arithmétique

Script : `e180_zero_contributions_plate.py` ; durée totale 38.8 s (dont Ei complexe, 300 zéros × 800 points : 14.6 s) ; Python 3.12.3, numpy 2.4.2, mpmath 1.3.0, matplotlib 3.11.2.
Zéros : hauteurs publiées d'Odlyzko (300 premiers), β = 1/2, m_n = 1 ; aucun zéro synthétique. Grille : 800 points en u de log 2 à log 10⁴ (mpmath dps = 20) ; zoom : 500 points de log 2 à log 53.

## Contrôles

- grammaire g = 6m + a, a in {0,2,4}, états mod 6 : PASS — 1227 événements p >= 5 jusqu'à p <= 10000
- transitions cohérentes avec l'état d'arrivée : PASS — AB, BB -> arrivée en B ; BA, AA -> arrivée en A (résidu mod 6)
- alternance AB/BA des changements : PASS — 756 changements, alternance stricte
- fenêtres de 12 : plancher L >= log(1 + 3W/p_a) : PASS — 102 blocs [a, a+12), a = 2 + 12k, aucune sélection ; min(L - plancher) = 0.0051
- fenêtres de 12 : verrou |#AB - #BA| <= 1 : PASS — max |#AB - #BA| = 1
- fenêtres de 24 : plancher L >= log(1 + 3W/p_a) : PASS — 51 blocs [a, a+24), a = 2 + 24k, aucune sélection ; min(L - plancher) = 0.0118
- fenêtres de 24 : verrou |#AB - #BA| <= 1 : PASS — max |#AB - #BA| = 1
- fenêtres de 36 : plancher L >= log(1 + 3W/p_a) : PASS — 34 blocs [a, a+36), a = 2 + 36k, aucune sélection ; min(L - plancher) = 0.0201
- fenêtres de 36 : verrou |#AB - #BA| <= 1 : PASS — max |#AB - #BA| = 1
- Ei(rho u) = gamma + log z + sum z^k/(k k!) (branche principale, Im z > 0) : PASS — |diff| = 1.5e-25 en u = 1,3, T_1
- d/du Ei(rho u) = e^{rho u}/u : PASS — erreur relative max 4.9e-16 sur 4 zéros x 4 abscisses
- continuité de u -> Ei(rho_1 u) (Im(rho u) > 0 : coupure non franchie) : PASS — max |Delta Ei| / borne de la valeur moyenne = 0.979 sur 3000 points
- li(2) = 1,04516... : PASS — li(2) = 1.0451637801
- intégrale de queue positive, décroissante, petite : PASS — de 0.14001 (x = 2) à 5.16e-10 (x = 10^4)
- grille : aucun point x = puissance de premier sauf x = 2 : PASS — 1 point(s) (x = 2, demi-somme)
- observation : RMS(R_J - S_N) décroît de N = 1 à 300 : PASS — RMS N=1: 0.8015, N=3: 0.7298, N=15: 0.5776, N=100: 0.3217, N=300: 0.2217
- observation : RMS(R_J - S_300) < RMS(R_J) : PASS — 0.2217 contre 0.9196
- c_n = -2 Re(x^rho/rho)/sqrt(x) : PASS — écart max 1.6e-15
- |c_n| <= A_n : PASS — enveloppe respectée sur la grille, 15 zéros
- A_n = 2/|rho_n| constante (beta = 1/2) : PASS — enveloppe horizontale
- log C_{n,k+1} - log C_{n,k} = pi/T_n : PASS — 15 zéros, 1728 contacts dans l'horizon
- cos(T_n log C_{n,k} - phi_n) = (-1)^k à 1e-9 : PASS — écart max 0.0e+00
- |c_n| = A_n aux contacts : PASS — écart max 0.0e+00
- phi_n = arctan(2 T_n) = arg rho_n : PASS — beta = 1/2
- D_n = E_n + 2 I_n (16 premiers, 15 membres) : PASS — écart max 3.5e-18
- D_1 - D_n = (E_1 - E_n) - 2(I_n - I_1) : PASS — écart max 1.4e-17
- reproduction E178 (E_1, I_1, D_1 ; canal brut, 16 premiers) : PASS — E_1 = 0.13739 (réf. 0.13739), I_1 = -0.02605 (réf. -0.02605), D_1 = 0.08528 (réf. 0.08528) à 1e-4
- identités D = E + 2I sur 100/300 premiers : PASS — écart max 1.4e-15
- observation : premier gain maximal sur 16 premiers : PASS — rangs avec D_n > D_1 : aucun
- observation : I_n < I_1 aux rangs 3 et 4 (16 premiers) : PASS — rangs [3, 4]
- matrice d'interactions : diagonale = E_n : PASS — symétrique, diag = énergies propres

## Panneau 1 — canal J de comptage : R_J − S_N

R_J = J₀ − li + log 2 − ∫_x^∞ dt/(t(t²−1)log t) (identité de la formule explicite de Riemann réarrangée, sommation sur tous les zéros) ; S_N somme tronquée aux N premiers zéros avec li(x^ρ) = Ei(ρ log x) (branche principale, Im(ρu) > 0). Convention du milieu des sauts pour J₀.

RMS(R_J) sur la grille = 0.91958 ; max |R_J| = 4.57388

| N | max abs(R_J − S_N) | RMS | médiane abs |
|---|---|---|---|
| 1 | 3.48797 | 0.80151 | 0.31599 |
| 3 | 3.60601 | 0.72977 | 0.26427 |
| 15 | 2.91312 | 0.57760 | 0.17477 |
| 100 | 1.54137 | 0.32169 | 0.07091 |
| 300 | 1.18799 | 0.22168 | 0.03549 |

Sensibilité à la troncature (S_300 − S_100) : max abs = 1.21757, RMS = 0.25571.

Portée : identité démontrée (formule explicite, dérivée de Ei) ; la série converge conditionnellement, une somme tronquée est lissée aux sauts de J₀ ; les erreurs mesurées sont des OBSERVATIONS NUMÉRIQUES sur x ∈ [2, 10⁴], aucune borne uniforme n'en découle. 1a (π − li) n'est pas reconstruit.

## Panneau 3 — fenêtres (blocs consécutifs à partir du rang a = 2, p = 5)

Δθ_{n,r} = T_n L_r est une avance de PHASE (L_r = log(p_{r+1}/p_r)), pas une progression de hauteur.

Fenêtres de 12 : 102 blocs complets dans x ≤ 10⁴. Premiers blocs :

| a | p_a → p_b | L = log(p_b/p_a) | plancher log(1+3W/p_a) | AA | BB | #AB | #BA |
|---|---|---|---|---|---|---|---|
| 2 | 5 → 47 | 2.24071 | 2.10413 | 1 | 1 | 5 | 5 |
| 14 | 47 → 103 | 0.78458 | 0.56869 | 3 | 2 | 4 | 3 |
| 26 | 103 → 167 | 0.48326 | 0.29974 | 1 | 2 | 4 | 5 |
| 38 | 167 → 233 | 0.33304 | 0.19521 | 2 | 2 | 4 | 4 |
| 50 | 233 → 307 | 0.27581 | 0.14367 | 4 | 1 | 4 | 3 |

Fenêtres de 24 : 51 blocs complets dans x ≤ 10⁴. Premiers blocs :

| a | p_a → p_b | L = log(p_b/p_a) | plancher log(1+3W/p_a) | AA | BB | #AB | #BA |
|---|---|---|---|---|---|---|---|
| 2 | 5 → 103 | 3.02529 | 2.73437 | 4 | 3 | 9 | 8 |
| 26 | 103 → 233 | 0.81631 | 0.53006 | 3 | 4 | 8 | 9 |
| 50 | 233 → 379 | 0.48650 | 0.26927 | 5 | 4 | 8 | 7 |
| 74 | 379 → 523 | 0.32205 | 0.17393 | 5 | 1 | 9 | 9 |
| 98 | 523 → 677 | 0.25809 | 0.12898 | 6 | 7 | 5 | 6 |

Fenêtres de 36 : 34 blocs complets dans x ≤ 10⁴. Premiers blocs :

| a | p_a → p_b | L = log(p_b/p_a) | plancher log(1+3W/p_a) | AA | BB | #AB | #BA |
|---|---|---|---|---|---|---|---|
| 2 | 5 → 167 | 3.50856 | 3.11795 | 5 | 5 | 13 | 13 |
| 38 | 167 → 379 | 0.81954 | 0.49878 | 7 | 6 | 12 | 11 |
| 74 | 379 → 607 | 0.47099 | 0.25073 | 9 | 5 | 11 | 11 |
| 110 | 607 → 853 | 0.34023 | 0.16375 | 4 | 6 | 13 | 13 |
| 146 | 853 → 1093 | 0.24792 | 0.11921 | 5 | 5 | 13 | 13 |

## Panneau 4 — canal BRUT normalisé, support fixé (16 premiers 2..53, 15 membres)

Conventions E178 : r_n = R − Σ_{j≤n} c_j, E_n = ‖c_n‖², I_n = ⟨r_n, c_n⟩, D_n = ‖r_{n−1}‖² − ‖r_n‖² = E_n + 2I_n. Identité démontrée (algèbre) ; valeurs = calcul.

| n | T_n | E_n | I_n | D_n | E_1−E_n (énergie propre) | 2(I_1−I_n) (interactions) | D_1−D_n | part propre (E_1−E_n)/(D_1−D_n) |
|---|---|---|---|---|---|---|---|---|
| 1 | 14.1347 | 0.13739 | -0.02605 | 0.08528 | 0.00000 | 0.00000 | 0.00000 | — |
| 2 | 21.0220 | 0.05481 | -0.02560 | 0.00361 | 0.08258 | -0.00091 | 0.08167 | 1.011 |
| 3 | 25.0109 | 0.06363 | -0.03247 | -0.00132 | 0.07376 | 0.01284 | 0.08659 | 0.852 |
| 4 | 30.4249 | 0.04310 | -0.02962 | -0.01613 | 0.09428 | 0.00713 | 0.10141 | 0.930 |
| 5 | 32.9351 | 0.02720 | 0.00446 | 0.03613 | 0.11018 | -0.06103 | 0.04915 | 2.242 |
| 6 | 37.5862 | 0.02248 | -0.00906 | 0.00436 | 0.11490 | -0.03399 | 0.08092 | 1.420 |
| 7 | 40.9187 | 0.01532 | -0.00205 | 0.01122 | 0.12207 | -0.04801 | 0.07405 | 1.648 |
| 8 | 43.3271 | 0.01566 | -0.00886 | -0.00207 | 0.12173 | -0.03438 | 0.08734 | 1.394 |
| 9 | 48.0052 | 0.01621 | -0.00246 | 0.01128 | 0.12118 | -0.04718 | 0.07400 | 1.638 |
| 10 | 49.7738 | 0.01282 | -0.00556 | 0.00170 | 0.12457 | -0.04099 | 0.08358 | 1.490 |
| 11 | 52.9703 | 0.01072 | -0.00833 | -0.00593 | 0.12666 | -0.03546 | 0.09121 | 1.389 |
| 12 | 56.4462 | 0.00878 | -0.01095 | -0.01311 | 0.12860 | -0.03021 | 0.09839 | 1.307 |
| 13 | 59.3470 | 0.00920 | -0.00569 | -0.00218 | 0.12819 | -0.04073 | 0.08746 | 1.466 |
| 14 | 60.8318 | 0.00845 | -0.00031 | 0.00783 | 0.12893 | -0.05149 | 0.07745 | 1.665 |
| 15 | 65.1125 | 0.00584 | -0.00208 | 0.00167 | 0.13155 | -0.04794 | 0.08361 | 1.573 |

Décomposition D_1 − D_n = (E_1 − E_n) + 2(I_1 − I_n) : part « énergie propre » et part « interactions » ci-dessus (colonnes 6 et 7).

### Réponse à la question centrale, en chiffres (support 16 premiers, canal brut normalisé ; observation numérique)

- part médiane de E_1 − E_n dans D_1 − D_n (rangs n = 2..15) : 1.443 (rapport signé ; instable quand D_1 − D_n est petit) ;
- part médiane de |E_1 − E_n| / (|E_1 − E_n| + |2(I_1 − I_n)|) (rangs 2..15) : 0.765 ;
- E_n ≤ E_1 à tous les rangs 2..15 : True ; rangs avec I_n < I_1 : [3, 4] ; rangs avec D_n > D_1 : aucun.
- amplitudes : E_1 / E_n pour n = 2, 3, 15 : 2.51, 2.16, 23.54 (|ρ_n|² croissant ; E_n est une somme de c_n(x_i)², pas |ρ_n|⁻² seul).

Portée : « le premier raffine le plus » est observé (D_n ≤ D_1) ; l'avantage se décompose exactement en énergie propre (amplitude, phases d'échantillonnage sur le support) et interactions (corrélations de phase avec le reste) ; aucune dérivation de D_n ≤ D_1 n'est donnée, la prémisse reste une hypothèse explicite. RACCORD OUVERT : gain maximal ⟹ domination ponctuelle, NON DÉMONTRÉ.

### Contrôles 100 / 300 premiers (mêmes conventions, support = autant de premiers que de membres)

**100 premiers / 100 membres** : premier gain maximal (D_n ≤ D_1 ∀ n ≥ 2) : OUI ; rangs avec I_n < I_1 : 0 rangs [] ; rangs avec D_n > D_1 : aucun ; rangs avec E_n > E_1 : aucun.

| n | E_n | I_n | D_n | D_1−D_n |
|---|---|---|---|---|
| 1 | 0.97021 | -0.07974 | 0.81072 | 0.00000 |
| 2 | 0.46933 | -0.05198 | 0.36538 | 0.44535 |
| 3 | 0.33742 | -0.02982 | 0.27777 | 0.53296 |
| 4 | 0.23887 | -0.05753 | 0.12381 | 0.68691 |
| 5 | 0.17878 | -0.03211 | 0.11457 | 0.69616 |
| 6 | 0.13258 | 0.01146 | 0.15551 | 0.65522 |
| 7 | 0.11825 | 0.00764 | 0.13353 | 0.67720 |
| 8 | 0.10004 | -0.02786 | 0.04432 | 0.76641 |
| 9 | 0.09441 | -0.03176 | 0.03089 | 0.77984 |
| 10 | 0.07440 | -0.01603 | 0.04234 | 0.76839 |
| 20 | 0.03498 | 0.00572 | 0.04643 | 0.76429 |
| 50 | 0.00925 | -0.00365 | 0.00194 | 0.80879 |
| 100 | 0.00348 | -0.00068 | 0.00213 | 0.80860 |

**300 premiers / 300 membres** : premier gain maximal (D_n ≤ D_1 ∀ n ≥ 2) : OUI ; rangs avec I_n < I_1 : 299 rangs [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]… ; rangs avec D_n > D_1 : aucun ; rangs avec E_n > E_1 : aucun.

| n | E_n | I_n | D_n | D_1−D_n |
|---|---|---|---|---|
| 1 | 2.85782 | 0.36961 | 3.59704 | 0.00000 |
| 2 | 1.39925 | -0.13091 | 1.13744 | 2.45960 |
| 3 | 0.96629 | -0.07022 | 0.82586 | 2.77118 |
| 4 | 0.68294 | -0.04376 | 0.59542 | 3.00162 |
| 5 | 0.55334 | -0.14396 | 0.26543 | 3.33161 |
| 6 | 0.41048 | -0.00152 | 0.40744 | 3.18960 |
| 7 | 0.36260 | -0.11579 | 0.13102 | 3.46602 |
| 8 | 0.31674 | -0.11039 | 0.09596 | 3.50108 |
| 9 | 0.26997 | 0.10232 | 0.47460 | 3.12244 |
| 10 | 0.24148 | -0.04579 | 0.14989 | 3.44715 |
| 20 | 0.10133 | -0.01977 | 0.06179 | 3.53525 |
| 50 | 0.02779 | 0.00331 | 0.03440 | 3.56264 |
| 300 | 0.00191 | 0.00081 | 0.00353 | 3.59351 |

Rangs avec I_n < I_1 (récapitulatif) : 16 premiers : [3, 4] ; 100 : 0 rangs ; 300 : 299 rangs.

## Matrice d'interactions ⟨c_n, c_j⟩ (n, j ≤ 15) et phases relatives

Données complètes : `data/e180_interaction_matrix.csv`. Extrait (⟨c_n, c_j⟩, n, j ≤ 6) :

| | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| 1 | 0.1374 | 0.0071 | -0.0038 | -0.0032 | -0.0099 | -0.0030 |
| 2 | 0.0071 | 0.0548 | -0.0131 | -0.0007 | -0.0125 | 0.0035 |
| 3 | -0.0038 | -0.0131 | 0.0636 | -0.0146 | -0.0025 | 0.0022 |
| 4 | -0.0032 | -0.0007 | -0.0146 | 0.0431 | -0.0115 | -0.0043 |
| 5 | -0.0099 | -0.0125 | -0.0025 | -0.0115 | 0.0272 | -0.0024 |
| 6 | -0.0030 | 0.0035 | 0.0022 | -0.0043 | -0.0024 | 0.0225 |

## Réserve de canal

Panneau 1 (canal J de comptage : J₀, li, Ei) et panneau 4 (canal brut normalisé : ψ₀ − fond, c_n = −2 Re(x^ρ/ρ)/√x) sont deux canaux distincts. Les gains du canal brut n'expliquent pas les erreurs R_J − S_N du canal de comptage. Le terme brut x^ρ/ρ (panneaux 2b, 4) n'est pas le terme lissé ni li(x^ρ).

## Portée de chaque résultat

- IDENTITÉ DÉMONTRÉE : D = E + 2I ; D_1 − D_n = (E_1 − E_n) − 2(I_n − I_1) ; contacts log C_{n,k} = (φ + kπ)/T, W = π/T, cos(T log C − φ) = (−1)^k ; d/du Ei(ρu) = e^{ρu}/u ; R_J = −Σ_ρ li(x^ρ) (formule explicite).
- OBSERVATION NUMÉRIQUE : premier gain maximal sur les supports de 16/100/300 premiers ; erreurs R_J − S_N ; part médiane de l'énergie propre ; fenêtres 12/24/36 (plancher, verrou vérifiés sur tous les blocs jusqu'à 10⁴).
- RACCORD OUVERT : gain maximal ⟹ domination ponctuelle (non démontré) ; ancre ON non compilée ; domination ⟹ RH compilée. Ce fichier ne démontre pas RH.

## Fichiers

`e180_zero_contributions_plate_full.png`, `e180_zero_contributions_plate_zoom15.png`, `data/e180_truncated_sums.csv`, `data/e180_gains_support16.csv`, `data/e180_interaction_matrix.csv`, `data/e180_contacts_events.csv`.
