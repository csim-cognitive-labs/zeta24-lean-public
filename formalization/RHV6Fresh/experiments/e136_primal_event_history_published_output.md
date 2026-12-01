# E136 — événement premier complet, histoire cumulative et préfixes spectraux (hauteurs publiées d'Odlyzko)

Date : 2026-09-30.

Contrôle numérique ; aucune clôture. RH_FOUND=FALSE.

Conventions : rangs 0-basés, p_0 = 2 ; le membre de rang k a Occ = p_k et p_min = p_{k+1} ; le raccord k→k+1 est au premier partagé M_k = p_{k+1} ; A(x) = x^β/√(β²+T²) ; R_k = A_{k+1}(M_k)/A_k(M_k).

## Panneau 1 — L'événement premier complet à chaque raccord

| grandeur | valeur mesurée |
|---|---|
| événements (n = 3 … 4998) | 4996 |
| (a) états p_n mod 6 hors {1,5} | 0 |
| (b) classes (g_in mod 6, g_out mod 6) hors {0,2,4} (entrantes + sortantes) | 0 |
| (c) violations classe ↔ transition, écart entrant (p_{n−1}→p_n) | 0 |
| (c) violations classe ↔ transition, écart sortant (p_n→p_{n+1}) | 0 |
| (d) écarts k = 2 … 4998 : classes non nulles retenues | 2978 |
| (d) deux classes non nulles consécutives égales | 0 |
| écarts entrants de classe 0 / 2 / 4 | 2018 / 1489 / 1489 |
| écarts sortants de classe 0 / 2 / 4 | 2019 / 1488 / 1489 |
| états p_n mod 6 = 1 / 5 | 2483 / 2513 |

(e) Tableau de contingence (classe entrante en ligne, classe sortante en colonne) :

| entrante \ sortante | 0 | 2 | 4 | total |
|---|---|---|---|---|
| 0 | 729 | 655 | 634 | 2018 |
| 2 | 634 | 0 | 855 | 1489 |
| 4 | 656 | 833 | 0 | 1489 |
| total | 2019 | 1488 | 1489 | 4996 |

Ligne factuelle : comptages sur les raccords de rang n = 3 … 4998, prédécesseur p_{n−1} > 3.

## Panneau 2 — Charge cumulée de l'histoire

Identité : Π_{k=0}^{n−1} R_k = (N_0/N_n)·(M_{n−1}^{β_n}/M_0^{β_0})·Π_{k=1}^{n−1}(M_{k−1}/M_k)^{β_k}, en logarithmes, n = dernier rang.

| monde | δ | membres | n | log Π R_k | log côté droit | écart absolu |
|---|---|---|---|---|---|---|
| A | — | 5000 | 4999 | -5.953718710865 | -5.953718710865 | 8.882e-16 |
| C | 0.05 | 10000 | 9999 | -5.358527776811 | -5.358527776811 | 1.599e-14 |
| C | 0.25 | 10000 | 9999 | -2.977639216001 | -2.977639216001 | 1.905e-13 |
| C | 0.45 | 10000 | 9999 | -0.596550654545 | -0.596550654545 | 1.750e-13 |
| D(0.25, 101) | 0.25 | 5000 | 4999 | -5.953690315309 | -5.953690315309 | 1.776e-15 |

Ligne factuelle : écart absolu entre les deux membres de l'identité (calculs en flottants double précision).

Charge de l'histoire : log C_n = Σ_{k=1}^{n−1} (β_k − 1/2)·log(M_{k−1}/M_k), M_{k−1} = p_k, M_k = p_{k+1}.

| monde | δ | log C final | min sommes partielles | max sommes partielles | facteur > 1 | facteur = 1 | facteur < 1 |
|---|---|---|---|---|---|---|---|
| A | — | -0.000000000 | -0.000000000 | -0.000000000 | 0 | 4998 | 0 |
| C | 0.05 | -0.037577506 | -0.043381076 | -0.008717669 | 4999 | 0 | 4999 |
| C | 0.25 | -0.187887532 | -0.216905378 | -0.043588347 | 4999 | 0 | 4999 |
| C | 0.45 | -0.338197558 | -0.390429680 | -0.078459024 | 4999 | 0 | 4999 |
| D(0.25, 101) | 0.25 | +0.000028396 | -0.000000000 | +0.002678597 | 1 | 4996 | 1 |

Ligne factuelle : k = 1 … n−1 ; « facteur » = (p_k/p_{k+1})^{β_k − 1/2}, comparé à 1 par le signe exact de l'exposant × log.

Fibres du monde C(δ) : paire de rangs (2j, 2j+1), M₁ = p_{2j}, M₂ = p_{2j+1}, M₃ = p_{2j+2}, contribution δ·log(M₂²/(M₁M₃)). Fibres complètes retenues : j = 1 … 4998 (les rangs 0, 1 et 9998, 9999 sont aux bords de la somme k = 1 … n−1).

| δ | fibres > 0 | fibres < 0 | fibres = 0 | Σ contributions des fibres | log C final | écart (log C − Σ fibres) | contribution de bord calculée (k=1 et k=n−1) | résidu |
|---|---|---|---|---|---|---|---|---|
| 0.05 | 2573 | 2425 | 0 | -0.012039090 | -0.037577506 | -2.554e-02 | -2.554e-02 | -1.492e-16 |
| 0.25 | 2573 | 2425 | 0 | -0.060195449 | -0.187887532 | -1.277e-01 | -1.277e-01 | -5.551e-17 |
| 0.45 | 2573 | 2425 | 0 | -0.108351809 | -0.338197558 | -2.298e-01 | -2.298e-01 | +1.943e-16 |

Ligne factuelle : le membre k = 1 est de β = 1/2+δ et le membre k = n−1 = 9998 de β = 1/2−δ ; le bord est calculé explicitement ci-dessus.

Monde D(0.25, 101) (paire aux rangs 101 = 1/2−0.25 et 102 = 1/2+0.25, M₁ = p_101, M₂ = p_102, M₃ = p_103) :

| log C final | δ·log(M₂²/(M₁M₃)) de sa fibre | différence | M₁, M₂, M₃ |
|---|---|---|---|
| +0.000028395556 | +0.000028395556 | +0.000e+00 | 557, 563, 569 |

Ligne factuelle : tous les autres membres du monde D ont β = 1/2 (facteur exactement 1).

## Panneau 3 — Préfixes spectraux et reconstruction du poids

Monde A, canal tronqué aux K premières hauteurs ; w_K(n) = ψ_K(n+½) − ψ_K(n−½), n = 2 … 200 ; « résolu » : |w_K(n) − Λ(n)| < ½·log 2 = 0.346574.

| K | entiers résolus / 199 | premiers ≤ 200 résolus / 46 | plus grand N (tous n ≤ N résolus ; 1 si n=2 non résolu) | erreur max n ≤ 50 | erreur max n ≤ 200 |
|---|---|---|---|---|---|
| 10 | 28 | 7 | 17 | 2.4623 | 4.3794 |
| 30 | 53 | 9 | 16 | 1.6539 | 4.5089 |
| 100 | 93 | 14 | 27 | 0.6621 | 3.3292 |
| 300 | 134 | 24 | 66 | 0.3434 | 1.9332 |
| 1000 | 175 | 33 | 101 | 0.1433 | 0.8216 |
| 3000 | 199 | 46 | 200 | 0.0633 | 0.3275 |
| 5000 | 199 | 46 | 200 | 0.0296 | 0.2314 |

Ligne factuelle : ψ_K sans aucune correction au-delà des K premières hauteurs ; erreur = |w_K(n) − Λ(n)|.

Monde D(0.25, 101) : membre bas de rang r = 101 (β = 0,25, T = 240.302318), membre haut de rang 102 (β = 0,75) ; M = p_{r+1} = p_102 = 563.

| grandeur | valeur |
|---|---|
| 2·A_bas(M) | 0.040541415 |
| 2·A_haut(M) | 0.961947161 |
| rapport 2·A_haut/2·A_bas | 23.727518311 |
| M^{2δ} | 23.727621035 |
| M^{2δ}·‖ρ_bas‖/‖ρ_haut‖ (transport exact) | 23.727518311 |
| Λ(M) = log M | 6.333279628 |
| w(M), 5000 hauteurs, paire retirée (4998 membres) | 6.175464805 |
| w(M), paire retirée + membre bas seul | 6.172053951 |
| w(M), paire retirée + les deux membres | 6.091135171 |
| w(M), monde A (référence, 5000 zéros en ligne) | 6.174889198 |

Ligne factuelle : « paire retirée » = monde A privé des membres de rangs 101 et 102 ; w(M) = ψ(M+½) − ψ(M−½).

## Panneau 4 — Monde témoin et poids exact

Vérification du cas δ = 0 (fonction e135 : ψ_zero_side(x,0) + ψ_zero_side(x,−0) contre 2·ψ(x), x demi-entiers 2,5 … 99,5) : erreur quadratique moyenne = 0.0317.

| δ | erreur abs. moyenne de w(p) vs log p·(p^δ+p^{−δ}) | erreur abs. moyenne de w(p) vs log p | premiers p ≤ 100 avec \|w(p) − log p\| < ½·log 2 (sur 25) |
|---|---|---|---|
| 0.0 | 0.05067 | 3.35100 | 0 |
| 0.05 | 0.05179 | 3.47116 | 0 |
| 0.25 | 0.08107 | 6.60600 | 0 |

Ligne factuelle : w(p) = ψ_δ(p+½) − ψ_δ(p−½) avec 5000 hauteurs, p premier ≤ 100 ; pour δ = 0 le monde C(0) a deux membres confondus en 1/2 (poids 2Λ).

## Lecture

1. **Événement complet** (panneau 1). Sur 4996 raccords, l'événement premier du premier partagé est légal dans toutes ses composantes : état, classes des deux écarts, transition, alternance du squelette. Ces composantes sont des fonctions du rang seul ; elles sont donc identiques dans les mondes A, C et D.
2. **Charge de l'histoire** (panneau 2). L'identité du transport cumulé est vérifiée à 2e-13 près. Dans le monde en ligne, les 4998 pas valent exactement 1. Dans le monde D, un pas amplifie, un pas atténue, et le bilan est la charge de la fibre. Dans le monde C, la moitié des pas amplifie, l'autre atténue, et le bilan mesuré est négatif pour les trois δ ; rien ne l'annule.
3. **Préfixes** (panneau 3). Un préfixe fini de hauteurs ne reconstruit pas un événement premier par membre : 10 hauteurs résolvent 7 premiers ≤ 200, 100 hauteurs en résolvent 14, 1000 en résolvent 33, il en faut 3000 pour les 46. Au premier partagé M = 563 du monde D, ajouter le seul membre bas déplace le poids reconstruit de 0,003 et ajouter la paire de 0,084, pour une erreur de troncature de 0,158 : le préfixe fini ne voit pas le membre. Le rapport des amplitudes des deux incréments de préfixe en M est le transport du raccord.
4. **Monde témoin** (panneau 4). Son canal reconstruit les poids log p·(p^δ + p^−δ) à 0,05–0,08 près ; aucun des 25 premiers ≤ 100 ne satisfait le critère de primalité reconstruit, y compris pour δ = 0 (monde ζ², zéros doublés en ligne). Le critère du poids exact écarte le monde témoin par le doublement du poids, pas par la position des zéros.

Aucune contradiction n'est dérivée. RH_FOUND=FALSE.

