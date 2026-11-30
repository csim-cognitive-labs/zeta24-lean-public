# E333 — Architecture du champ de comptage : modes, contributions, contacts, résidus, limite spectrale, grammaire

Date : 2026-10-18. Exécution : `python3 e333_counting_field.py` (≈ 2 min). Aucun fichier Lean touché ; E330 et E332 non modifiés
(fonctions importées de `../E330_ThreeZeroResultant/resultant_common.py`).

Sorties : `E333_journal.txt` (contrôles PASS/FAIL), `E333_resultats.json`, CSV `E333_A_contributions.csv`, `E333_B_demi_periodes.csv`,
`E333_C_amplitudes.csv`, `E333_D_contacts_zero{1,2,3}.csv`, `E333_E_ecarts.csv`, `E333_G_contacts_zero1.csv`, `E333_H_grammaire.csv`,
figures `E333_A_contributions.png`, `E333_B_frequences.png`, `E333_C_amplitudes.png`, `E333_D_contacts.png`,
`E333_E_reste_resolution.png`, `E333_F_seuils.png`, `E333_H_grammaire.png`.

**Bilan : 51 PASS, 0 FAIL.**

## Règles

- Zéros publiés seulement (`β = 1/2`) : mpmath à 30 chiffres pour N ≤ 10, Odlyzko au-delà. Aucun zéro fabriqué, déplacé,
  remplacé ou inséré ; aucune configuration hors ligne.
- Le facteur `x^{β−1/2}` n'est jamais retiré : pour les zéros publiés il vaut 1 identiquement ; chaque table donne ses unités.
- Aucun écart n'est attribué à un zéro. `g_n` (longueur) et `D_n = Δ(J0 − F)` (correction de comptage) sont deux objets distincts.
- Six familles de points tenues séparées : C (contacts de Tour, `Im(x^ρ/ρ) = 0`), D (extrema de b et de c), Z (zéros de c),
  B (zéros de b), P (événements premiers, sauts de J0), S (pics de la densité collective). Un contact de Tour n'est pas un événement premier.

## Définitions

`ρ = β + iT`, `φ = arctan(T/β)`, `u = log x`.

| objet | formule | unités | enveloppe |
|---|---|---|---|
| mode unité | `U = e^{iTu}` | sans unité | 1 |
| mode pondéré | `W = e^{(β−1/2)u} e^{iTu}` | sans unité ; facteur = 1 pour β = 1/2 | 1 |
| contribution de comptage | `b = −2 Re Ei(ρ log x)` | comptage (canal J) | `2|Ei| ~ 2√x/(|ρ| log x)` |
| densité | `b' = −2x^{β−1} cos(Tu)/log x` | comptage par unité de x | `2x^{β−1}/log x` |
| contribution brute | `c = −2 Re(x^ρ/ρ)` | canal ψ | `2x^β/|ρ|` |
| | `c' = b'·log x` | ψ par unité de x | `2x^{β−1}` |

Branche : `Ei(z) = −E1(−z) + iπ` pour `Im z > 0` ; écart à scipy ≤ 1e−15 (A2).

## A — Un seul repère, x ∈ [2, 60]

Fond F, escalier J0, `F + b_j` (j = 1, 2, 3), `F + S_3`, `F + S_100`, `F + S_1000`.
- Identité vérifiée : `S_3 = b_1 + b_2 + b_3` (écart 0).
- Mesure : `max |b_j|` sur [2, 60] = 0,266 / 0,179 / 0,163 ; RMS de `F + S_N − J0` sur la grille = 0,263 (N=3), 0,105 (100), 0,042 (1000).
- Non conclu : une contribution isolée ne porte aucun saut ; la reconstruction de l'escalier est collective.

## B — Fréquences

- Période en u : `2π/T` (0,4445 ; 0,2989 ; 0,2512). Période locale en x : `2πx/T` (zéro 1 : 0,89 à x = 2 ; 444,5 à x = 1000).
- Identités : `D_{k+1}/D_k = e^{π/T}` (écart ≤ 1,3e−15) ; `(ΔD − πD/T)/ΔD = 1 − (π/T)/(e^{π/T} − 1)` constant
  (0,107 ; 0,073 ; 0,061, ≈ π/(2T)) : l'approximation linéaire `ΔD ≈ πD/T` a une erreur relative fixe, non nulle.
- Demi-périodes par écart `h_n = T log(p_{n+1}/p_n)/π`, x ≤ 1000 : zéro 1 moyenne 0,167 (96 % des écarts < 1), zéro 10 : 0,589 (87 %),
  zéro 100 : 2,80 (47 %), zéro 1000 : 16,8 (0 %). `h_n` est fonction de `g_n/p_n` seul (Spearman = 1, identité) ;
  corrélation avec `g_n` seul −0,106 (même valeur pour tout zéro : facteur T commun).
- Non conclu : `h_n` ne lit du zéro que sa hauteur ; il ne relie aucun écart à un zéro.

## C — Amplitudes, zéro 1

- Identités : `|U| = |W| = 1` ; `b'·log x = c'` et `b' = −2x^{β−1}cos(Tu)/log x` (différences centrées, 1e−11).
- Mesure : l'erreur de l'asymptotique `−2Re(x^ρ/(ρ log x))`, rapportée à son enveloppe, suit `1/(|ρ| log x)` (rapport max 1,000,
  médiane 0,70 par l'oscillation) ; `2|Ei|/(2x^β/(|ρ| log x))` = 22,7 à x = 2, 0,99945 à x = 1e12.
- Non conclu : aucune comparaison de niveaux d'amplitude sans unité commune ; aucune normalisation.

## D — Familles de contacts C, D, Z, B (zéros 1, 2, 3, x ∈ [2, 1000])

- Identités (≤ 1,4e−15) : `log(D_k/C_k) = arctan(β/T)/T` (2,50e−3 ; 1,13e−3 ; 7,99e−4) ; `log(Z_k/C_k) = π/(2T)`.
- B (zéros de b par Brent, encadrés par deux D_k) : 28 / 42 / 49 points. Décalage `u_B − u_Z` de +2,4e−4 à +5,5e−3,
  prédit par `−arg(1 + 1/(ρ log x))/T` à 0,1 % près (erreur max 6,7e−5 à l'ordre 1, 9e−6 à l'ordre 3).
- Inversion tangentielle `T = π/log(A_{k+1}/A_k)`, `β = T/tan(T log A_k)` :
  sur C restitue (β, T) (|Δβ| ≤ 3,5e−11) ; sur D donne T et « β » = 0 (tan infinie) ; sur Z donne « β » = −T²/β (−399,6 ; −883,9 ; −1251,1) ;
  sur B donne T à 1e−3 près et « β » sans signification (de −6e4 à 1,1e5). Seule la famille C est l'entrée de l'inversion.
- Distances des 168 premiers au point le plus proche de chaque famille (fraction de l'espacement π/T, dans [0, ½]) : moyennes 0,24–0,26,
  fractions sous ¼ d'espacement 0,45–0,55 ; témoin de même effectif à densité 1/log x (`li⁻¹`) : 0,25 et 0,47–0,53. Aucune attraction affirmée.
  « À moins d'un quart de période locale » vaut un demi-espacement : satisfait par tout point (fraction 1 par construction).

## E — Mêmes 167 écarts, `E_{n,N} = D_n − ΔS_N`

- RMS d'E332 reproduites exactement : 0,488 / 0,446 / 0,248 / 0,0654 / 0,0149 (N = 3, 10, 100, 1000, 5000).
- Par longueur, N = 5000 : g = 2 : 0,019 (n=35) ; 4 : 0,014 (40) ; 6 : 0,010 (44) ; ≥ 8 : 0,016 (47). N = 3 : 0,58 ; 0,33 ; 0,20 ; 0,68.
- Écarts contenant une puissance interne (n = 22) : RMS 0,0065 contre 0,0158 sans (N = 5000) ; 0,13 contre 0,26 (N = 100).
- Résolution `r = g_n T_N/(π p_n)` : écarts résolus 10 / 21 / 88 / 167 / 167 ; à N = 100, RMS 0,157 (résolus) contre 0,321 (non résolus) ;
  Spearman(|E|, r) = −0,21 ; −0,33 ; −0,59 ; −0,64 ; −0,61.
- Non conclu : mesures sur un horizon fini ; pas de loi de décroissance.

## F — Limite spectrale

- Théorie (noyau de Dirichlet, saut unité) : dépassement `Si(π)/π − 1/2 = 0,08949` ; largeur 10–90 % = `(2y/π)·pπ/T_N`, `Si(y) = 0,4π` ⟹ 0,8916.
- Mesure : valeur au saut (F + S_5000 − J0)(p) = −3,0e−4 (p = 11), +3,1e−3 (97), +9,7e−4 (997) ; dépassements 0,0895, 0,0898 (11), 0,0828, 0,0864 (97),
  0,0888 (997) ; largeur/(pπ/T_N) 0,867–0,891. Cas non isolés (6 résolutions ≥ écart voisin) non mesurés.
- Détecteur réimplémenté (grille uniforme en u, pas π/(20T_N), tolérance pπ/(2T_N), plage xπ/T_N < 1) :
  départ x0 = 2,0 : 20/21, 86/87, 167/168, seul 2 manqué (comme E332) ; départ x0 = 1,5 : 21/21, 87/87, 168/168. Le manque d'E332 est un effet de bord.
  Sensibilité au seuil (x0 = 1,5) : 0,4 → tous les premiers, plus des pics aux puissances (3 / 8 / 11, poids 1/2) ; 0,5 → 2 puissances à N = 5000 ;
  0,6–0,7 → premiers seuls ; 0,8 → 18/21 et 83/87 (N = 100, 1000), 168/168 (N = 5000). Aucun autre pic.

## G — Que sont les C_k du zéro 1 (28 contacts dans [2, 1000])

- `c(C_k)/(2C_k^β/|ρ|) = ±1` en alternance (écart 2e−16) : contact du terme brut avec son enveloppe.
- `|b_1'(C_k)| / (2C_k^{β−1}/log C_k) = β/|ρ| = 0,0354` : pas un extremum (les extrema sont D_k).
- `min |b_1(C_k)| = 0,19` : pas un zéro de b (ceux-ci sont B). Aucun C_k entier ; distance minimale à un premier 0,053 : pas un événement premier.
- `|S_5000 − (J0 − F)|` aux C_k : médiane 0,0027, max 0,41 (contact tombant dans la zone de transition d'un saut) ; N = 100 : médiane 0,031.

## H — Grammaire

- Identités par écart : `ΔJ0 = 1 + Σ 1/k` des puissances internes (9,5e−15) ; `ΔF = ∫ (1 − 1/(t(t²−1)))/log t dt` (1,6e−13) ; `D_n = ΔJ0 − ΔF`.
  Classe mod 6 = transition (t11, t55 ⟺ g ≡ 0 ; t15 ⟺ g ≡ 4 ; t51 ⟺ g ≡ 2).
- Mesures (premiers > 3, IC bootstrap 95 %) : moyenne de D par transition t11 −0,27 [−0,47 ; −0,09], t15 +0,03, t51 +0,12, t55 −0,09 ;
  par longueur : g = 2 : +0,59, 4 : +0,27, 6 : −0,02, 8 : −0,25, 10 : −0,58, 12 : −0,93, 14 : −1,04.
  RMS de E_5000 par transition : 0,0071 / 0,0153 / 0,0182 / 0,0115.
  `corr(D_n, 1 − g_n/log p_n) = 0,953` : conséquence de l'identité, pas une loi.
- Non conclu : les différences par transition suivent les longueurs qu'elles contiennent ; aucune causalité.

## Ce que E333 ne conclut pas

Toutes les identités ci-dessus valent pour toute famille de zéros et ne fixent aucune partie réelle. Les mesures portent sur x ≤ 1000
(et x ≤ 10¹² pour C) avec au plus 5000 zéros. Aucun énoncé sur la position des zéros n'en découle.
