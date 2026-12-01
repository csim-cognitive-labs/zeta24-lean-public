# E080 — l'origine canonique C_0 et l'événement d'arrêt du parcours (Odlyzko zeros1, 300 zéros publiés ; dixième correction)

## A. Vérification exacte des affirmations de l'auteur (300 zéros)

- Γ_z(C_k) = C_k^ρ/ρ réel à chaque rayon : max |Im Γ|/|Γ| sur tous les rayons k = −1 … k_ref+1 des 300 zéros (205034 rayons) : 1.0e-12.
- Alternance des côtés, k pair ⇒ Γ_z(C_k) > 0, k impair ⇒ Γ_z(C_k) < 0 : 205034/205034.
- C_{−1} = e^{(φ−π)/T} < 1 : 300/300 (max 0.997104) ; C_0 = e^{φ/T} > 1 : 300/300 (min 1.002901, max 1.114748) ; Z1 : C_{−1} = 0.892586, C_0 = 1.114748.
- C_k > 1 ⇔ k ≥ 0 sur k ∈ [−5, 5], 300 zéros : 300/300 → C_0 est le premier croisement de l'axe après 1 (raison exacte : 0 < φ < π/2 < π).
- Auto-similarité d'un demi-tour, Γ_z(x·e^{π/T}) = −e^{βπ/T}·Γ_z(x) : erreur relative max sur 1500 abscisses aléatoires : 5.8e-13 (exact : e^{ρπ/T} = e^{βπ/T}·e^{iπ}).

| zéro | T | C_0 (origine) | C⁻ = C_k | k = T(log C⁻ − log C_0)/π | côté de C⁻ | C⁺ = C_{k+1} | côté de C⁺ |
|---|---|---|---|---|---|---|---|
| Z1 | 14.134725 | 1.114748 | 2.711959 | 4.000000 | + | 3.386957 | − |
| Z2 | 21.022040 | 1.076366 | 4.797132 | 10.000000 | + | 5.570368 | − |
| Z3 | 25.010858 | 1.063968 | 6.175152 | 14.000000 | + | 7.001628 | − |
| Z4 | 30.424876 | 1.052416 | 10.203703 | 22.000000 | + | 11.313629 | − |
| Z5 | 32.935062 | 1.048366 | 12.519750 | 26.000000 | + | 13.772790 | − |
| Z6 | 37.586178 | 1.042308 | 16.439727 | 33.000000 | − | 17.872880 | + |
| Z7 | 40.918719 | 1.038824 | 17.793212 | 37.000000 | − | 19.213122 | + |
| Z8 | 43.327073 | 1.036643 | 21.787932 | 42.000000 | + | 23.426433 | − |
| Z9 | 48.005151 | 1.033038 | 27.238888 | 50.000000 | + | 29.081100 | − |
| Z10 | 49.773832 | 1.031854 | 29.270397 | 53.000000 | − | 31.177417 | + |
| Z11 | 52.970321 | 1.029915 | 36.161273 | 60.000000 | + | 38.370820 | − |
| Z12 | 56.446248 | 1.028058 | 40.487407 | 66.000000 | + | 42.804676 | − |
| Z13 | 59.347044 | 1.026676 | 41.755998 | 70.000000 | + | 44.025943 | − |
| Z14 | 60.831779 | 1.026020 | 46.868150 | 74.000000 | + | 49.352197 | − |
| Z15 | 65.112544 | 1.024297 | 51.016414 | 81.000000 | − | 53.538235 | + |

- Sur les 15 états publiés, k_hist est exactement le nombre de demi-tours depuis l'origine C_0 (15/15, entier à 10⁻¹²) ; Z1 : k = 4, C⁻ = C_4 = cinquième croisement, côté positif ; C⁺ = C_5, côté négatif.
- Parité de k sur les 300 zéros (côté de C⁻) : positif 162/300, négatif 138/300 (E077 : aucune loi de parité).

## B. Le parcours de Z1 depuis l'origine (T = 14.134725, φ = 1.535437)

| k | C_k | côté de Γ_z(C_k) | cellule [C_k, C_{k+1}) | premiers dans la cellule | π(C_{k+1}⁻) | rôle |
|---|---|---|---|---|---|---|
| -1 | 0.892586 | − | [0.8926, 1.1147) | — | 0 | sous 1 : hors domaine |
| 0 | 1.114748 | + | [1.1147, 1.3922) | — | 0 | ORIGINE (premier croisement après 1) |
| 1 | 1.392206 | − | [1.3922, 1.7387) | — | 0 | parcours |
| 2 | 1.738721 | + | [1.7387, 2.1715) | [2] | 1 | contient l'occurrence p_1 = 2 |
| 3 | 2.171483 | − | [2.1715, 2.7120) | — | 1 | parcours |
| 4 | 2.711959 | + | [2.7120, 3.3870) | [3] | 2 | ENTRÉE C⁻ (k_hist = 4) : cellule de p_min = p_2 = 3 |
| 5 | 3.386957 | − | [3.3870, 4.2300) | — | 2 | dernier rayon C⁺ |
| 6 | 4.229959 | + | [4.2300, 5.2828) | [5] | 3 | parcours |

- Le parcours passe l'origine (k = 0), trois croisements sans premier ou contenant l'occurrence 2 (k = 1, 2, 3), et s'arrête à k = 4 : la cellule [C_4, C_5) est celle qui contient p_min(Z1) = p_2 = 3. Dans les données, ce qui distingue C_4 → C_5 de C_0 → C_1 est le premier 3 (E075 : règle exacte 300/300, entrée interdite) ; l'événement sans premier équivalent est l'axe reconstruit par l'ensemble des zéros (E078, A_Z(Z1) ≈ 3 avec les zéros au-dessus de Z1).

## C. Événements d'arrêt NOUVEAUX dans l'architecture : la Tour du zéro précédent (histoire des Tours, sans premier)

Hypothèse testée : le parcours de z_n s'arrête au premier (ou dernier) croisement situé à une position fixée par la Tour de z_{n−1} (son origine, son entrée, son dernier rayon), ou par le nombre de demi-tours de z_{n−1}. Zéros n = 2 … 300 (299 cas) et états publiés n = 2 … 15 (14 cas). Réussite = k = k_ref.

| événement d'arrêt (depuis la Tour de z_{n−1}) | = k_ref (14 états publiés) | = k_ref (299 zéros) | écart k − k_ref : min / médian / max |
|---|---|---|---|
| R1 : premier k avec C_k(z_n) ≥ C⁺(z_{n−1}) | 4/14 | 89/299 | -3 / 1 / 2 |
| R2 : premier k avec C_k(z_n) ≥ C⁻(z_{n−1}) | 1/14 | 156/299 | -4 / 0 / 1 |
| R3 : dernier k avec C_k(z_n) ≤ C⁺(z_{n−1}) | 2/14 | 158/299 | -4 / 0 / 1 |
| R4 : dernier k avec C_k(z_n) ≤ C⁻(z_{n−1}) | 0/14 | 26/299 | -5 / -1 / 0 |
| R5 : premier k avec C_k(z_n) > C⁺(z_{n−1})·e^{π/T_{n−1}} (une cellule au-dessus) | 4/14 | 18/299 | -2 / 2 / 3 |
| R6 : même nombre de demi-tours, k = k(z_{n−1}) | 0/14 | 0/299 | -9 / -4 / -1 |
| R7 : demi-tours mis à l'échelle, k = round(k(z_{n−1})·T_n/T_{n−1}) | 0/14 | 87/299 | -5 / -1 / 1 |
| R8 : même log-parcours depuis l'origine, k = round(k(z_{n−1})·T_n/T_{n−1}) + 1 | 3/14 | 145/299 | -4 / 0 / 2 |
| R9 : premier k avec C_k(z_n) ≥ C_0(z_{n−1})·(C⁺(z_{n−1})/C_0(z_{n−1}))·e^{π/T_n} | 3/14 | 19/299 | -2 / 2 / 3 |

- Incrément de k d'un zéro au suivant, k(z_n) − k(z_{n−1}) : min 1, médiane 4, max 9 ; négatif (recul du nombre de demi-tours) : 0/299 ; nul : 0/299.
- Meilleur événement de la famille : R3 : dernier k avec C_k(z_n) ≤ C⁺(z_{n−1}) → 158/299. Aucun n'atteint 14/14 ni 299/299.
- Histoire complète des Tours inférieures (E078 §D, rappel, non relancé) : l'axe reconstruit avec les seuls zéros ≤ z fixe k_ref 192/300 (niveau n+1) et 256/300 (niveau centré) ; avec 5000 zéros (au-dessus de z) 299/300 et 15/15.

## D. Contrainte structurelle sur tout événement défini sur la courbe seule

- Par l'auto-similarité (A), un demi-tour envoie Γ_z sur −e^{βπ/T}·Γ_z : toute quantité construite sur la courbe seule (position, tangente, courbure, module, signe) à un croisement C_k se déduit de celle en C_0 par le facteur (−e^{βπ/T})^k. Un événement défini sur Γ_z seule distingue donc un croisement d'un autre uniquement par un SEUIL sur l'échelle (« premier croisement où la quantité dépasse c ») ou par la PARITÉ ; il est de la forme « premier croisement à ou après une abscisse x*(β,T) », éventuellement restreint à un côté.
- Pour arrêter le parcours au bon croisement, x* doit être dans la bande (C_{k_ref−1}, C_{k_ref}] : largeur log π/T (Z1 0.2223, Z300 0.0058), située sous p_{n+1} à moins de deux cellules : log p_{n+1} − log C_{k_ref} ∈ [0, π/T) (max mesuré 0.1254, borne π/T_1 = 0.2223). Toute abscisse x*(β,T) sans premier doit donc approcher p_{n+1} à moins de 2π/T en log ; E075 §1 (rayons-seuils T, T/2π, T/π, T log T, N, N log N, Cipolla, li⁻¹ : ≤ 4/300), E076 (11 664 trajectoires : ≤ 3/300 ; ajustements lisses à 12 paramètres : ≤ 144/300), E077 (52 sélections de traversée : ≤ 3/300 ; taille de spirale : 22/300).
- L'événement doit avancer d'un zéro au suivant : saut de x* en cellules de z_n, (log C_{k_ref}(z_n) − log C_{k_ref}(z_{n−1}))/(π/T_n) : min -0.7, médiane 0.8, max 4.9 ; il reflète le saut des premiers consécutifs p_{n+1} − p_n mesuré en cellules et la position uniforme du premier dans sa cellule (E075) ; il n'est jamais périodique.

## E. Relecture des familles antérieures dans l'architecture origine → rotation → alternance → arrêt (aucune relance)

| famille (expérience) | où elle place l'arrêt | statut dans l'architecture | résultat (zéros publiés) |
|---|---|---|---|
| rayons-seuils intrinsèques x(T) (E075 §1) | premier croisement après x(T) | événement de seuil sur la courbe seule (D) | ≤ 4/300 |
| θ de Riemann–Siegel, N_RvM(T), k = f(T) (E075 §1) | nombre de demi-tours imposé | seuil déguisé (k = seuil sur log x) | ≤ 1/300 |
| trajectoires géométriques depuis P_z, ≈ 40 traits de ψ_n tronquée (E076) | croisement marqué par une trajectoire | seuil / parité sur la courbe ou sur Σ_{j≤n} | ≤ 3/300, 2/300 |
| traversée « 0 puis négatif », sélections autour d'échelles, taille de spirale (E077) | croisement descendant / taille |Γ| ≥ c | parité (k impair) ou seuil | 11/15 faux ; ≤ 3/300 ; 22/300 |
| Tour du zéro précédent (E080 §C, nouveau) | croisement fixé par 𝒯_{z_{n−1}} | histoire des Tours, non périodique | ≤ 158/299 |
| axe reconstruit par les zéros ≤ z (E078 §D) | Π_Z(x) ≥ n(z)+1 avec les zéros inférieurs | histoire complète des Tours inférieures | 192/300 (256/300 centré) |
| axe reconstruit par les zéros ≤ 5000 (E078 §B) | Π_Z(x) ≥ n(z)+1 avec des zéros AU-DESSUS de z | non périodique, mais requiert des zéros au-dessus de z (hauteur non bornée) | 299/300, 15/15 (centré) |
| dernier rayon dont le comptage des premiers ≤ n(z) (E075 §1) | C_k ≤ p_{n+1} < C_{k+1} | utilise la suite des premiers : ENTRÉE INTERDITE (§10) | 300/300, 15/15 |

## F. Constats

1. Toutes les affirmations de l'auteur sont exactes sur les 300 zéros publiés : Γ_z(C_k) réel avec le côté (−1)^k, C_{−1} < 1 < C_0, C_0 premier croisement de l'axe après 1, auto-similarité d'un demi-tour, k_hist = nombre de demi-tours depuis C_0 (15/15), Z1 : k = 4, cinquième croisement, côté positif.
2. La Tour entière (origine, parcours, alternance) est déterminée par (β, T) ; rien n'est à produire pour les rayons. Ce qui manque est l'événement d'arrêt ε(z).
3. Sur la courbe seule, tout événement d'arrêt est un événement de seuil ou de parité (auto-similarité) ; la bande admissible pour le seuil est la cellule sous p_{n+1} ; aucun seuil sans premier testé (E075–E077) ne l'atteint, et l'événement doit avancer d'un zéro au suivant du saut des premiers consécutifs.
4. L'histoire des Tours (Tour du zéro précédent : ≤ 158/299 ; toutes les Tours inférieures : 192/300) ne fixe pas l'arrêt. Le seul événement non périodique sans premier qui fixe l'arrêt (299/300, 15/15) est l'axe reconstruit par l'ensemble des zéros, y compris ceux au-dessus de z (E078) ; il n'est pas une fonction de (β, T) du seul zéro z.
5. Aucune règle absolue (β, T) ↦ (C⁻, C⁺) sans premier n'est trouvée par ce cycle ; aucun maître n'est réfuté (résultats numériques = VÉRIFICATION de l'implémentation testée) ; aucune formule k = F(β, T) n'a été posée.

```text
AUTHOR_ASSERTIONS   = EXACT (300/300 : Γ réel aux rayons, alternance, C_{−1} < 1 < C_0, auto-similarité ; k_hist = demi-tours depuis C_0 15/15)
NEW_STOP_EVENTS     = Tour du zéro précédent, 9 règles : meilleure 158/299 ; 0 règle 14/14
STRUCTURAL          = événement sur la courbe seule ⇒ seuil ou parité ; bande = cellule sous p_{n+1} (largeur π/T)
ABSOLUTE_RULE       = NOT_FOUND (seul événement sans premier 299/300 : axe reconstruit par l'ensemble des zéros, zéros au-dessus de z requis, E078)
MASTERS_MODIFIED    = FALSE (par ce script ; la dixième correction est un commit séparé)
STATUS              = VERIFICATION
```
