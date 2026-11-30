# E077 — la Tour comme spirale logarithmique x^ρ/ρ ; critère « ordonnée 0 puis négative » (Odlyzko zeros1, 300 zéros publiés, β = 1/2)

Statut : VÉRIFICATION. Référence de score uniquement : k_ref = ⌊(T log p_{n+1} − φ)/π⌋ (= K_HIST 15/15). Aucun premier dans les candidats.

## A. Algèbre exacte de la spirale (sympy)

- S(u) = x^ρ/ρ avec u = log x : abscisse Re S = exp(beta*u)*cos(T*u - phi)/sqrt(T**2 + beta**2), ordonnée Im S = exp(beta*u)*sin(T*u - phi)/sqrt(T**2 + beta**2).
- Im S = 0 ⟺ sin(T u − φ) = 0 ⟺ u = (φ + kπ)/T ⟺ x = C_k. Vérification : Im S(u_k) = 0.
- d(Im S)/du en u_k = (-1)**k*T*exp(beta*(pi*k + phi)/T)/sqrt(T**2 + beta**2) = (−1)^k · T·C_k^β/|ρ| : la traversée est MONTANTE (0 puis positif) si k est pair, DESCENDANTE (0 puis négative) si k est impair, pour x croissant.
- Pour x décroissant, les rôles s'échangent (descendante ⟺ k pair). Pour le zéro conjugué ρ̄ (T < 0), les rôles s'échangent aussi.
- Sur l'anneau (C_k, C_{k+1}) : Im S = (x^β/|ρ|)·(−1)^k·sin(T u − φ − kπ) avec T u − φ − kπ ∈ (0, π) : signe (−1)^k constant.
- d(Re S)/du = (-T*sin(T*u - phi) + beta*cos(T*u - phi))*exp(beta*u)/sqrt(T**2 + beta**2) ; d(Re S)/dx = Re(x^(ρ−1)) = x^(β−1) cos(T log x) : extrema de l'abscisse à T log x = π/2 + jπ, indépendants de β et de φ (P3 exact).
- Re S aux mi-rayons M_k = exp((φ+π/2+kπ)/T) : 0 (P3 exact : la contribution de la paire à ψ s'annule exactement).
- Décalage log entre le rayon C_k et l'extremum suivant de Re S : (π/2 + kπ − φ − kπ)/T = (π/2 − φ)/T = atan(β/T)/T (P3 exact).
- Module |S| = x^β/|ρ| strictement croissant : la spirale est logarithmique (log|S| = β·u − log|ρ|, arg S = T·u − φ, donc log|S| = (β/T)·arg S + const).
- CONSÉQUENCE : l'ensemble des traversées descendantes est {C_k : k impair} (x croissant). Le critère « 0 puis négatif » est une condition de PARITÉ sur k, invariante par k ↦ k+2 ; il ne distingue aucune traversée descendante d'une autre.

## B. Contrôle numérique de A sur 300 zéros

- max |Im S|/|S| aux rayons testés : 5.83e-13 ; sens de traversée conforme à la parité : 1500/1500.

## C. Parité de l'indice d'entrée k_ref (critère de l'auteur = traversée descendante ⟺ k impair)

- 300 zéros : k_ref impair (rayon d'entrée = traversée descendante, x croissant) 138/300 ; pair (traversée montante) 162/300.
- 15 états historiques K_HIST : k impair pour les zéros [6, 7, 10, 15] (4/15) ; k pair pour [1, 2, 3, 4, 5, 8, 9, 11, 12, 13, 14] (11/15).
- Dernier rayon C⁺ = C_(k+1) : parité opposée ; descendante en C⁺ dans 162/300.
- Suite des parités de k_ref (n = 1..300) : 156 plages consécutives ; aucune loi de parité.
- La position de p_{n+1} dans sa cellule est uniforme (E075) ; la parité de k_ref est celle de ⌊(T log p_{n+1} − φ)/π⌋, fixée par p_{n+1} seul.

## D. Représentation par anneaux (un anneau = un tour complet de 2π de la spirale)

Anneau j := {x : T log x − φ ∈ [2πj, 2π(j+1))}. Chaque anneau contient exactement deux rayons : C_(2j) (traversée montante) puis C_(2j+1) (traversée descendante).
- Anneau d'entrée j_ref = ⌊k_ref/2⌋ : min 2, médiane 344, max 654.
- Rayon d'entrée dans son anneau : montante (C_(2j)) 162/300, descendante (C_(2j+1)) 138/300.
- Le critère de l'auteur, appliqué à l'anneau d'entrée, choisirait C_(2j+1) : correct dans exactement les cas k_ref impair ci-dessus ; l'anneau j lui-même n'est fixé par aucun critère de signe.

- Z1 : T = 14.135, k_ref = 4, anneau j_ref = 2, rayon d'entrée montant, C⁻ = 2.712, p_(n+1) = 3, |S(C⁻)| = 0.1164.
- Z15 : T = 65.113, k_ref = 81, anneau j_ref = 40, rayon d'entrée descendant, C⁻ = 51.016, p_(n+1) = 53, |S(C⁻)| = 0.1097.
- Z300 : T = 541.847, k_ref = 1309, anneau j_ref = 654, rayon d'entrée descendant, C⁻ = 1983.039, p_(n+1) = 1993, |S(C⁻)| = 0.0822.

## E. Sélections « traversée descendante » autour d'échelles intrinsèques (sans premier)

Pour chaque échelle x₀(z) sans premier, candidat = première traversée descendante après x₀ (k impair minimal avec C_k > x₀) ou dernière avant x₀ ; idem pour montante (k pair).
Colonnes : hits/300 (k_cand = k_ref), hits/15, k_cand − k_ref moyenne ± écart-type, quantiles 0/50/100.

| échelle et sélection | hits/300 | hits/15 | k_cand − k_ref | 0/50/100 % |
|---|---|---|---|---|
| x₀ = 1 (début de l'axe) — première après, traversée descendante | 0/300 | 0/15 | -679.4 ± 372.8 | -1308/-688/-3 |
| x₀ = 1 (début de l'axe) — dernière avant, traversée descendante | 0/300 | 0/15 | -681.4 ± 372.8 | -1310/-690/-5 |
| x₀ = 1 (début de l'axe) — première après, traversée montante | 0/300 | 0/15 | -680.4 ± 372.8 | -1309/-690/-4 |
| x₀ = 1 (début de l'axe) — dernière avant, traversée montante | 0/300 | 0/15 | -682.4 ± 372.8 | -1311/-692/-6 |
| x₀ = e — première après, traversée descendante | 0/300 | 0/15 | -581.3 ± 326.9 | -1136/-588/1 |
| x₀ = e — dernière avant, traversée descendante | 0/300 | 0/15 | -583.3 ± 326.9 | -1138/-590/-1 |
| x₀ = e — première après, traversée montante | 0/300 | 0/15 | -581.3 ± 326.9 | -1137/-588/2 |
| x₀ = e — dernière avant, traversée montante | 1/300 | 1/15 | -583.3 ± 326.9 | -1139/-590/0 |
| x₀ = 2π — première après, traversée descendante | 0/300 | 0/15 | -498.6 ± 288.4 | -992/-502/5 |
| x₀ = 2π — dernière avant, traversée descendante | 0/300 | 0/15 | -500.6 ± 288.4 | -994/-504/3 |
| x₀ = 2π — première après, traversée montante | 0/300 | 0/15 | -498.6 ± 288.4 | -991/-502/4 |
| x₀ = 2π — dernière avant, traversée montante | 2/300 | 2/15 | -500.6 ± 288.4 | -993/-504/2 |
| x₀ = T — première après, traversée descendante | 0/300 | 0/15 | -101.7 ± 69.3 | -223/-102/13 |
| x₀ = T — dernière avant, traversée descendante | 1/300 | 0/15 | -103.7 ± 69.3 | -225/-104/11 |
| x₀ = T — première après, traversée montante | 1/300 | 0/15 | -101.7 ± 69.3 | -223/-102/12 |
| x₀ = T — dernière avant, traversée montante | 2/300 | 0/15 | -103.7 ± 69.3 | -225/-104/10 |
| x₀ = |ρ| — première après, traversée descendante | 0/300 | 0/15 | -101.7 ± 69.3 | -223/-102/13 |
| x₀ = |ρ| — dernière avant, traversée descendante | 1/300 | 0/15 | -103.7 ± 69.3 | -225/-104/11 |
| x₀ = |ρ| — première après, traversée montante | 1/300 | 0/15 | -101.7 ± 69.3 | -223/-102/12 |
| x₀ = |ρ| — dernière avant, traversée montante | 2/300 | 0/15 | -103.7 ± 69.3 | -225/-104/10 |
| x₀ = T/2π — première après, traversée descendante | 0/300 | 0/15 | -283.0 ± 153.7 | -540/-288/1 |
| x₀ = T/2π — dernière avant, traversée descendante | 0/300 | 0/15 | -285.0 ± 153.7 | -542/-290/-1 |
| x₀ = T/2π — première après, traversée montante | 1/300 | 1/15 | -283.0 ± 153.7 | -539/-288/0 |
| x₀ = T/2π — dernière avant, traversée montante | 0/300 | 0/15 | -285.0 ± 153.7 | -541/-290/-2 |
| x₀ = T/π — première après, traversée descendante | 0/300 | 0/15 | -214.7 ± 121.9 | -420/-218/3 |
| x₀ = T/π — dernière avant, traversée descendante | 0/300 | 0/15 | -216.7 ± 121.9 | -422/-220/1 |
| x₀ = T/π — première après, traversée montante | 2/300 | 2/15 | -214.6 ± 121.9 | -421/-218/4 |
| x₀ = T/π — dernière avant, traversée montante | 0/300 | 0/15 | -216.6 ± 121.9 | -423/-220/2 |
| x₀ = T² — première après, traversée descendante | 0/300 | 0/15 | 476.6 ± 234.4 | 21/486/862 |
| x₀ = T² — dernière avant, traversée descendante | 0/300 | 0/15 | 474.6 ± 234.4 | 19/484/860 |
| x₀ = T² — première après, traversée montante | 0/300 | 0/15 | 476.6 ± 234.4 | 20/486/863 |
| x₀ = T² — dernière avant, traversée montante | 0/300 | 0/15 | 474.6 ± 234.4 | 18/484/861 |
| x₀ = |ρ|^{1/β} = |ρ|² (point où |S| = 1) — première après, traversée descendante | 0/300 | 0/15 | 476.6 ± 234.4 | 21/486/862 |
| x₀ = |ρ|^{1/β} = |ρ|² (point où |S| = 1) — dernière avant, traversée descendante | 0/300 | 0/15 | 474.6 ± 234.4 | 19/484/860 |
| x₀ = |ρ|^{1/β} = |ρ|² (point où |S| = 1) — première après, traversée montante | 0/300 | 0/15 | 476.6 ± 234.4 | 20/486/863 |
| x₀ = |ρ|^{1/β} = |ρ|² (point où |S| = 1) — dernière avant, traversée montante | 0/300 | 0/15 | 474.6 ± 234.4 | 18/484/861 |
| x₀ = |ρ|^{2/β} = |ρ|⁴ (|S| = |ρ|) — première après, traversée descendante | 0/300 | 0/15 | 1633.0 ± 841.5 | 45/1662/3034 |
| x₀ = |ρ|^{2/β} = |ρ|⁴ (|S| = |ρ|) — dernière avant, traversée descendante | 0/300 | 0/15 | 1631.0 ± 841.5 | 43/1660/3032 |
| x₀ = |ρ|^{2/β} = |ρ|⁴ (|S| = |ρ|) — première après, traversée montante | 0/300 | 0/15 | 1633.1 ± 841.6 | 44/1660/3035 |
| x₀ = |ρ|^{2/β} = |ρ|⁴ (|S| = |ρ|) — dernière avant, traversée montante | 0/300 | 0/15 | 1631.1 ± 841.6 | 42/1658/3033 |
| x₀ = exp(φ/T)·e^{2π/T} (fin du premier anneau) — première après, traversée descendante | 0/300 | 0/15 | -677.4 ± 372.8 | -1306/-686/-1 |
| x₀ = exp(φ/T)·e^{2π/T} (fin du premier anneau) — dernière avant, traversée descendante | 0/300 | 0/15 | -679.4 ± 372.8 | -1308/-688/-3 |
| x₀ = exp(φ/T)·e^{2π/T} (fin du premier anneau) — première après, traversée montante | 1/300 | 1/15 | -677.4 ± 372.8 | -1305/-686/0 |
| x₀ = exp(φ/T)·e^{2π/T} (fin du premier anneau) — dernière avant, traversée montante | 0/300 | 0/15 | -679.5 ± 372.7 | -1307/-688/-2 |
| x₀ = (T/2π)·log(T/2π) (échelle de résolution) — première après, traversée descendante | 0/300 | 0/15 | -146.3 ± 80.8 | -282/-150/1 |
| x₀ = (T/2π)·log(T/2π) (échelle de résolution) — dernière avant, traversée descendante | 0/300 | 0/15 | -148.3 ± 80.8 | -284/-152/-1 |
| x₀ = (T/2π)·log(T/2π) (échelle de résolution) — première après, traversée montante | 3/300 | 3/15 | -146.4 ± 80.7 | -282/-150/0 |
| x₀ = (T/2π)·log(T/2π) (échelle de résolution) — dernière avant, traversée montante | 0/300 | 0/15 | -148.4 ± 80.7 | -284/-152/-2 |
| x₀ = solution de x/log x = T/2π — première après, traversée descendante | 0/299 | 0/15 | -110.9 ± 65.2 | -223/-112/3 |
| x₀ = solution de x/log x = T/2π — dernière avant, traversée descendante | 2/299 | 2/15 | -112.9 ± 65.2 | -225/-114/1 |
| x₀ = solution de x/log x = T/2π — première après, traversée montante | 2/299 | 2/15 | -110.9 ± 65.2 | -223/-112/4 |
| x₀ = solution de x/log x = T/2π — dernière avant, traversée montante | 3/299 | 3/15 | -112.9 ± 65.2 | -225/-114/2 |

- Meilleure sélection : 3/300. Aucune n'atteint 15/15 ni 300/300.

## E2. Taille de la spirale au rayon d'entrée : |S(C⁻)| = C⁻^β/|ρ| (anneau où la spirale atteint une taille donnée)

- |S(C⁻)| sur 300 zéros : min 0.0821, médiane 0.0924, max 0.1164 ; sur les 15 historiques : min 0.0993, max 0.1164.
- Rapport |S(C⁺)|/|S(C⁻)| = exp(βπ/T) : min 1.00290, max 1.11754 (variation de taille sur une cellule, ≪ étalement de |S(C⁻)|).
- Sélection « premier rayon où |S| ≥ c », c constant optimisé sur les 300 zéros : meilleur c = 0.1074, hits 22/300.
- Une constante c fixe l'échelle x₀ = (c|ρ|)^{1/β}, fonction de T seul : l'étalement de |S(C⁻)| montre qu'aucune taille de spirale ne marque l'entrée.

## F. Courbe cumulée Σ_{j≤n} x^{ρ_j}/ρ_j : traversées descendantes de son ordonnée

Ordonnée cumulée Y_n(x) = Σ_{j≤n} (x^β/|ρ_j|)·sin(T_j log x − φ_j). On compte ses traversées descendantes dans la cellule d'entrée [C⁻, C⁺] de z_n et dans toutes les cellules de [2, 4000].
- Zéros testés (cellule d'entrée dans [2,4000]) : 300. Cellule d'entrée contenant ≥ 1 traversée descendante de Y_n : 37/300 ; nombre de traversées dans la cellule d'entrée : moyenne 0.12, min 0, max 1.
- Fraction des cellules de [2,4000] contenant ≥ 1 traversée descendante de Y_n : moyenne 0.113, min 0.066, max 0.485.
- La cellule d'entrée contient une traversée descendante de Y_n dans 0.123 des cas, contre 0.113 pour une cellule quelconque : taux du hasard, aucune isolation de la cellule d'entrée par le signe de la courbe cumulée.

## G. Constats
- La courbe de la Tour est exactement la spirale logarithmique S_z(x) = x^ρ/ρ (module x^β/|ρ|, argument T log x − φ) ; les conclusions P3 (rayons = points réels, annulation exacte de la paire aux mi-rayons, extrema de l'abscisse à T log x = π/2 + jπ, décalage atan(β/T)/T) sont exactes (sympy) et vérifiées numériquement.
- Le critère « ordonnée nulle puis négative » est exactement la condition « k impair » (x croissant). Il est satisfait à tous les rayons impairs de la spirale et n'en distingue aucun.
- Sur les états historiques, il est FAUX pour 11/15 zéros (rayon d'entrée à traversée montante) ; sur 300 zéros, faux pour 162/300.
- Aucune sélection de traversée descendante ou montante autour d'une échelle intrinsèque n'atteint 15/15 (meilleure 3/300).
- La taille de la spirale au rayon d'entrée |S(C⁻)| est confinée dans [0.082, 0.116] mais cette bande couvre jusqu'à 120 cellules ; la meilleure constante donne 22/300.
- Le chaînon manquant reste la position A(z) sur l'axe (E076) ; le signe de l'ordonnée de la spirale n'ajoute aucune condition géométrique qui fixe k.

STATUS = VERIFICATION
