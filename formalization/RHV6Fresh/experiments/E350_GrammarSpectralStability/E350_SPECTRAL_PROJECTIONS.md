# E350 — Axe A : extraction de (T, β) par projections, erreur de séparation, étude des horizons

Producteur : `e350_axisA_projections.py` (premiers seuls ; contrôle statique de non-circularité PASS). Validation a posteriori
(zéros publiés lus là seulement) : `e350_validator.py` → `data/e350_validation.md` (6 PASS, 0 FAIL, 29 MESURE).
Résultats : `data/e350_axisA_results.json`, `data/e350_decomposition.json`, figures `figures/e350_A_*.png`.

## A1. Estimateur (reproductible)

1. g(u) = R(e^u) e^{−u/2}, R exact, grille dense Δu = 10⁻³ sur [log 50, log p_{N+1}] (N = horizon en écarts).
2. Spectre |P_T(lo, hi)| pour T ∈ [10, 60] au pas 0,005 (fenêtre de Hann), pic global, raffinement parabolique (pas final 4·10⁻⁵).
3. β̂_trans = 1/2 + (1/H) log|P_T(U+H, L)|/|P_T(U, L)|, L = H = (hi − lo)/2 ; β̂_env = 1/2 + pente de log|P_T| (huit fenêtres).
4. Soustraction du mode (amplitude fixée par (T̂, β̂_env), aucune amplitude libre), itération (K = 8).

## A2. Horizons (estimateur principal : dense, Hann, x ≥ 50)

| écarts | u_max | modes identifiés (< 0,05 d'une hauteur publiée, validation) | T̂₁ | β̂₁ (env) | max |β̂_env − 1/2| sur les modes identifiés |
|---|---|---|---|---|---|
| 128 | 6,6 | 1/8 | 14,138 | 0,446 | — |
| 500 | 8,2 | 3/8 (rangs 1–3) | 14,139 | 0,496 | 0,038 |
| 1000 | 9,0 | 4/8 (rangs 1–4) | 14,136 | 0,4993 | 0,065 |
| 2000 | 9,8 | 8/8 (rangs 1–8) | 14,1348 | 0,4990 | 0,054 |
| 5000 | 10,8 | 8/8 | 14,1350 | 0,4996 | 0,025 |
| 10000 | 11,6 | 8/8 | 14,1347 | 0,4998 | 0,023 |
| 20000 | 12,3 | 8/8 | 14,1346 | 0,4996 | 0,016 |

À 20000 écarts : T̂ = 14,1346 ; 21,0216 ; 25,0106 ; 30,426 ; 32,938 ; 37,586 ; 40,913 ; 43,330 (hauteurs publiées à moins de
0,006), β̂_env = 0,4996 ; 0,5011 ; 0,4993 ; 0,5155 ; 0,4951 ; 0,4994 ; 0,5110 ; 0,4934. E349 ne retrouvait que cinq fréquences
et dégénérait ensuite ; E350 en retrouve huit à partir de 2000 écarts.

## A3. Variantes : ce qui a biaisé E349

| quadrature | fenêtre | borne basse | 5000 écarts : T̂₁, β̂₁, modes identifiés | 20000 écarts |
|---|---|---|---|---|
| dense | rect | log 2,5 | 14,089 ; 0,52 ; 1/5 | 14,111 ; 0,51 ; 2/5 |
| dense | rect | log 50 | 14,121 ; 0,495 ; 5/5 | 14,135 ; 0,5006 ; 5/5 |
| dense | Hann | log 2,5 | 14,186 ; 0,48 ; 2/5 | 14,166 ; 0,488 ; 4/5 |
| dense | Hann | log 50 | 14,135 ; 0,4996 ; 8/8 | 14,1346 ; 0,4996 ; 8/8 |
| dense | Tukey | log 50 | 14,139 ; 0,496 ; 5/5 | 14,133 ; 0,5004 ; 5/5 |
| événements premiers | rect | log 2,5 | 14,167 ; 0,33 ; 2/5 (parasites 24,93–24,95) | 14,166 ; 0,36 ; 2/5 |
| événements premiers | Hann | log 50 | 14,140 ; 0,513 ; 5/5 | 14,136 ; 0,507 ; 5/5 |

Trois causes de la dégénérescence d'E349 : quadrature aux seuls événements premiers (repliement : espacement 0,3–0,7 en u pour
x < 50 contre une période 0,44), fenêtre rectangulaire (fuite en 1/(LΔT), pics parasites près de 25), borne basse x = 2.

## A4. Décomposition et influence de chaque composante (validation, zéros publiés)

P_T₁ = cible + conj + autres (4999 zéros publiés, β = 1/2 de référence) + résidu, fenêtre de Hann, horizon 20000 :

| L | n | marge |β̂ − 1/2| (arith) | |conj|/|cible| | |autres|/|cible| | |résidu|/|cible| | influence sur β̂ : conj / autres / résidu |
|---|---|---|---|---|---|---|
| 0,222 (un demi-tour) | 36 | 1,95 | 0,50 | 0,54 | 0,000 | 0,0001 / 2,14 / 0,004 |
| 1,0 | 7 | 0,059 | 0,004 | 0,19 | 0,000 | 0,006 / 0,066 / 0,0002 |
| 1,778 (8 demi-tours) | 3 | 0,0011 | 0,000 | 0,005 | 0,000 | 0,0000 / 0,0001 / 0,0001 |
| 2,0 | 3 | 0,0024 | 0,000 | 0,012 | 0,000 | 0,0000 / 0,004 / 0,0001 |
| 4,2 (moitié de l'horizon) | 1 | 0,0007 | 0,000 | 0,001 | 0,001 | 0,0000 / 0,0004 / 0,0004 |

Lecture : l'erreur de β̂ est portée à plus de 95 % par les AUTRES fréquences (fuite spectrale), le conjugué ne compte qu'aux
fenêtres courtes avec fenêtre rectangulaire (0,11 à L = 1), le résidu (queue au-delà de 5000 zéros + numérique) est négligeable
(< 0,001 à toute longueur ≥ 1).

## A5. Lignes de base (marge contre K demi-tours, L = H)

| T̂ | K=1 | 2 | 4 | 8 | 16 | 32 |
|---|---|---|---|---|---|---|
| 14,135 | 2,07 | 1,09 | 0,054 | 0,0007 | — | — |
| 21,022 | 4,06 | 1,53 | 0,96 | 0,61 | 0,042 | — |
| 25,011 | 5,07 | 1,90 | 1,11 | 0,58 | 0,21 | — |
| 30,426 | 6,78 | 2,05 | 1,46 | 0,57 | 1,12 | 0,061 |

Pente log-log −3,9 (mode 1), −1,45, −1,09 : loi analytique de fuite (§5 de E350_MATHEMATICS), identique dans le témoin.

## A6. Fenêtres disjointes (mode 1, horizon 20000)

L = H = 1 : 0,542 ; 0,455 ; 0,417 ; 0,441 — L = H = 2 : 0,500 ; 0,498 — L = H = 3 : 0,498. Stable dès deux unités de u.

## A7. Témoin ζ(s−δ)ζ(s+δ), δ = 0,1

Modes (T̂, β̂_env) : (14,135, 0,566), (21,023, 0,568), (25,011, 0,567) : un seul signal lu par fréquence, à l'exposant
« moyen » de la paire (la paire 0,6/0,4 est lue comme 0,57 : l'enveloppe cosh(δu) est dominée par le membre haut sur cet
horizon) ; la méthode détecte le hors-ligne sans le résoudre en deux membres.

## A8. Modèle d'erreur et conditions d'une certification

* Modèle : |β̂ − β| ≤ (1/H) log((1+ε)/(1−ε)) (compilé), ε = (|autres| + |conj| + |résidu|)/|cible| sur chaque fenêtre.
* Empirique : ε mesuré ≤ 0,012 pour L ≥ 2 (horizon 20000) ⟹ |β̂ − β| ≤ 0,012 ; cohérent avec les marges observées.
* Certification : il faudrait une borne DÉMONTRÉE de ε, c'est-à-dire du complément sur la fenêtre, d'exposant < 1 ; la seule
  borne disponible est d'exposant 1 (`normalizedSignal_projection_le_exponent_one`) et ne donne aucune information sur β.
  La précision empirique (4·10⁻⁴ sur le mode 1) n'est pas une borne certifiée.
