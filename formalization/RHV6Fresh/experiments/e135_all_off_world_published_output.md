# E135 — expérience par l'absurde : un monde où tous les zéros sont hors ligne (hauteurs publiées d'Odlyzko, 5000 premières)

Mondes : A réel ; C tout OFF à hauteurs gardées (= monde de ζ(s−δ)ζ(s+δ)) ; B tout OFF à comptage gardé (hauteurs fusionnées deux à deux) ; D réel avec un seul quartet inséré entre deux zéros en ligne.

## 1. Rigidités d'indice : grammaire, p_min, compteurs, raccord

La grammaire (résidus mod 6, écarts, alternance 2/4, méta-patterns) est une fonction de la SUITE DES PREMIERS seule ; l'étiquetage membre j ↦ (p_{j−1}, p_j) ne lit ni β ni T. Elle est donc identique dans A, B, C, D : `Occ(z*) = p_min(z) < p_min(z*)` vaut à chaque passage dans les quatre mondes.

| monde | δ | membres n | hauteurs h | n − h | raccords V (R≤1 / total) | raccords H (R>1 / total) | raccords diagonaux (R≤1 / total) |
|---|---|---|---|---|---|---|---|
| A | — | 5000 | 5000 | 0 | 4999 / 4999 | 0 / 0 | 0 / 0 |
| C | 0.05 | 10000 | 5000 | 5000 | 0 / 0 | 5000 / 5000 | 4999 / 4999 |
| C | 0.25 | 10000 | 5000 | 5000 | 0 / 0 | 5000 / 5000 | 4999 / 4999 |
| C | 0.45 | 10000 | 5000 | 5000 | 0 / 0 | 5000 / 5000 | 4999 / 4999 |
| B | 0.05 | 5000 | 2500 | 2500 | 0 / 0 | 2500 / 2500 | 2499 / 2499 |
| B | 0.25 | 5000 | 2500 | 2500 | 0 / 0 | 2500 / 2500 | 2499 / 2499 |
| B | 0.45 | 5000 | 2500 | 2500 | 0 / 0 | 2500 / 2500 | 2499 / 2499 |
| D (k=100) | 0.05 | 5000 | 4999 | 1 | 4996 / 4996 | 1 / 1 | 2 / 2 |
| D (k=100) | 0.25 | 5000 | 4999 | 1 | 4996 / 4996 | 1 / 1 | 2 / 2 |
| D (k=100) | 0.45 | 5000 | 4999 | 1 | 4996 / 4996 | 1 / 1 | 2 / 2 |

Lecture : dans le monde tout-OFF, l'horloge des membres avance deux fois plus vite que celle des hauteurs (n − h = nombre de paires) ; chaque raccord horizontal est renversé (R > 1), chaque raccord diagonal (sortie d'une paire par 1/2+δ, entrée dans la suivante par 1/2−δ) est orienté (R ≤ 1) ; la grammaire des premiers ne voit aucune de ces différences.

## 2. Cohérence globale : règle de somme Σ 1/ρ et loi de comptage

Constante exacte Σ_ρ 1/ρ = 1 + γ/2 − ½·log 4π = 0.0230957 ; queue estimée au-delà de γ_5000 = 5447.862 (pour la densité réelle) : 0.0002269. Riemann–von Mangoldt : N(γ_5000) ≈ 4999.5.

| monde | δ | Σ tronquée | Σ + queue(densité du monde) | écart à la constante | membres jusqu'à γ_5000 | N(T) de Riemann–von Mangoldt |
|---|---|---|---|---|---|---|
| A | — | 0.0228689 | 0.0230957 | +0.0000000 | 5000 | 4999.5 |
| C | 0.05 | 0.0457372 | 0.0461909 | +0.0230952 | 10000 | 4999.5 |
| C | 0.25 | 0.0457239 | 0.0461776 | +0.0230819 | 10000 | 4999.5 |
| C | 0.45 | 0.0456928 | 0.0461465 | +0.0230508 | 10000 | 4999.5 |
| B | 0.05 | 0.0219704 | 0.0221972 | -0.0008985 | 5000 | 4999.5 |
| B | 0.25 | 0.0219654 | 0.0221923 | -0.0009034 | 5000 | 4999.5 |
| B | 0.45 | 0.0219539 | 0.0221808 | -0.0009149 | 5000 | 4999.5 |
| D (k=100) | 0.05 | 0.0228689 | 0.0230957 | +0.0000000 | 5000 | 4999.5 |
| D (k=100) | 0.25 | 0.0228689 | 0.0230957 | +0.0000000 | 5000 | 4999.5 |
| D (k=100) | 0.45 | 0.0228689 | 0.0230957 | +0.0000000 | 5000 | 4999.5 |

Lecture : C (hauteurs gardées) double la règle de somme et double le comptage : il viole deux identités globales inconditionnelles de ζ (valeur de ξ'/ξ en 0, formule de Riemann–von Mangoldt) — c'est un monde cohérent, mais celui d'une AUTRE fonction (degré 2). D (un quartet, comptage gardé) respecte les deux identités à la précision affichée : le déplacement d'une paire à hauteur γ change Σ de O(1/γ³). B garde le comptage mais s'écarte de la règle de somme d'environ 4 % (fusion des hauteurs basses).

## 3. Relation avec les premiers : ce que la somme des zéros reconstruit

Détecteur spectral (les fréquences seules, β ignoré) : S(n) = −Σ_k w_k·cos(γ_k·log n), fenêtre gaussienne w_k = exp(−(γ_k/Γ)²/2), Γ = γ_max/3. Dans A, S(n) pique aux puissances de premiers (poids Λ(n)/√n). AUC = probabilité qu'une puissance de premier ait un signal plus élevé qu'un entier qui n'en est pas une, sur 2 ≤ n ≤ 400 (1 = pics aux puissances de premiers, 0 = creux aux puissances de premiers, 0,5 = aucune lecture).

| monde | δ | AUC puissances de premiers (2..400) | AUC sur 2..20 | AUC sur 100..400 |
|---|---|---|---|---|
| A | — | 1.0000 | 1.0000 | 1.0000 |
| C | 0.25 | 1.0000 | 1.0000 | 1.0000 |
| B | 0.25 | 0.2060 | 0.9405 | 0.0846 |
| D (k=100) | 0.25 | 1.0000 | 1.0000 | 1.0000 |

Lecture : les positions des premiers sont portées par les HAUTEURS seules. C garde toutes les hauteurs : il relit exactement les mêmes premiers, la même grammaire. B fusionne les hauteurs pour garder le comptage : le signal aux puissances de premiers est déformé (pics devenus creux pour 100 ≤ n ≤ 400, car cos γ₁u + cos γ₂u = 2·cos γ̄u·cos(Δu/2) et B supprime le facteur cos(Δu/2)) ; la trace des premiers subsiste, leur formule explicite non (ci-dessous).

### Formule explicite complète : A reconstruit ψ, C reconstruit ψ_δ(x) = Σ_{n≤x} Λ(n)(n^δ + n^{−δ})

- A : erreur quadratique moyenne de ψ reconstruite sur x ∈ [2,5 ; 99,5] : 0.0158 (saut minimal log 2 = 0.6931).
- C, δ = 0.05 : erreur sur ψ_δ (poids Λ(n)(n^δ+n^−δ)) : 0.0324 ; erreur si l'on exige les poids exacts 2·Λ(n) : 1.7304.
- C, δ = 0.25 : erreur sur ψ_δ (poids Λ(n)(n^δ+n^−δ)) : 0.0520 ; erreur si l'on exige les poids exacts 2·Λ(n) : 46.5449.
- C, δ = 0.45 : erreur sur ψ_δ (poids Λ(n)(n^δ+n^−δ)) : 0.1137 ; erreur si l'on exige les poids exacts 2·Λ(n) : 177.9119.
- B, δ = 0.25 : erreur de la formule explicite de ζ (poids exacts Λ(n)) avec les zéros de ce monde : 4.2534.
- D (k=100), δ = 0.25 : erreur de la formule explicite de ζ (poids exacts Λ(n)) avec les zéros de ce monde : 0.2112.

Lecture : le monde C est arithmétiquement COHÉRENT : mêmes premiers, même grammaire, tous les zéros hors ligne, formule explicite exacte. L'amplification horizontale M^{2δ} du raccord y est payée par le rapport des poids M^{δ}/M^{−δ} du premier M. Ce que C ne respecte pas : le poids exact log p de chaque premier, l'unicité du pôle (pôles en 1±δ), la densité N(T).

## 4. Un seul OFF entre deux zéros sur la ligne (monde D) : quelle rigidité le refuse ?

Perturbation de ψ par le remplacement des zéros k, k+1 par la paire 1/2∓δ à la hauteur médiane : Δψ(x) = 2·Re[x^{ρ_k}/ρ_k + x^{ρ_{k+1}}/ρ_{k+1} − x^{ρ_−}/ρ_− − x^{ρ_+}/ρ_+]. La fonction en escalier ψ (sauts log p aux seules puissances de premiers) est détruite quand |Δψ| atteint ½·log 2.

| k | hauteur médiane | δ | max|Δψ| sur x ≤ 100 | max|Δψ| sur x ≤ 10⁴ | premier x (grille) où |Δψ| ≥ ½·log 2 |
|---|---|---|---|---|---|
| 1 | 17.578 | 0.05 | 4.5853 | 30.0173 | 2.1 |
| 1 | 17.578 | 0.25 | 6.1278 | 91.4428 | 2.1 |
| 1 | 17.578 | 0.45 | 11.0613 | 688.9638 | 2.1 |
| 101 | 238.663 | 0.05 | 0.2666 | 2.4546 | 2818.9 |
| 101 | 238.663 | 0.25 | 0.3854 | 9.0468 | 74.5 |
| 101 | 238.663 | 0.45 | 0.7679 | 53.3508 | 34.3 |
| 4001 | 4507.978 | 0.05 | 0.0049 | 0.1462 | 41045.3 |
| 4001 | 4507.978 | 0.25 | 0.0112 | 0.4947 | 6270.4 |
| 4001 | 4507.978 | 0.45 | 0.0315 | 2.8375 | 1108.1 |

Lecture : la perturbation d'un quartet est d'amplitude ~ 2·x^{1/2+δ}/γ. Elle n'est incompatible avec les premiers CONNUS que pour x ≳ (γ·log 2/4)^{1/(1/2+δ)} ; pour un quartet de hauteur γ supérieure aux hauteurs vérifiées, ce seuil sort du domaine où la position des premiers est connue. Aucune rigidité d'indice (grammaire, p_min, mod 6, raccord, quartet) ne le refuse : elles sont toutes satisfaites (§1). Les deux identités globales de comptage sont satisfaites (§2).

## 5. Où la grammaire des écarts rencontre δ : la charge radiale d'une fibre OFF

Traversée a → e → l → b d'une paire 1/2∓δ : trois raccords, aux premiers M₁ < M₂ < M₃. Identité (compilée, `fibre_transport_product_off`) : produit des trois transports = produit en ligne × (M₂²/(M₁·M₃))^δ. Contrôle numérique dans le monde D (rapport D/A du produit des trois transports) :

| k | δ | M₁, M₂, M₃ | écarts (avant, après) | rapport D/A mesuré | (M₂²/(M₁M₃))^δ | sens |
|---|---|---|---|---|---|---|
| 101 | 0.25 | 547, 557, 563 | (10, 6) | 1.001852226 | 1.001852226 | amplification |
| 102 | 0.25 | 557, 563, 569 | (6, 6) | 1.000028396 | 1.000028396 | amplification |
| 103 | 0.25 | 563, 569, 571 | (6, 2) | 1.001774580 | 1.001774580 | amplification |
| 104 | 0.25 | 569, 571, 577 | (2, 6) | 0.998265436 | 0.998265436 | atténuation |
| 4001 | 0.25 | 37831, 37847, 37853 | (16, 6) | 1.000066083 | 1.000066083 | amplification |

Signe de la charge selon la succession des deux écarts, sur les 5000 premiers triplets de premiers consécutifs à partir de 5 (M₂² − M₁M₃ = M₂·(g − g') + g·g') :

| succession (g avant, g' après) | triplets | amplification (M₁M₃ < M₂²) | atténuation |
|---|---|---|---|
| g > g' | 2363 | 2363 | 0 |
| g = g' | 243 | 243 | 0 |
| g < g' | 2394 | 0 | 2394 |
| (4, 2) | 155 | 155 | 0 |
| (2, 4) | 158 | 0 | 158 |
| (6, 2) | 140 | 140 | 0 |
| (2, 6) | 128 | 0 | 128 |
| (6, 4) | 178 | 178 | 0 |
| (4, 6) | 203 | 0 | 203 |
| (6, 6) | 184 | 184 | 0 |
| tous | 5000 | 2606 | 2394 |

Lecture : l'écart « 4 puis 2 » amplifie, « 2 puis 4 » atténue : l'alternance 2/4 décide le SIGNE du bilan énergétique d'une fibre hors ligne. La charge n'est jamais neutre hors ligne (trois premiers distincts ne sont jamais en progression géométrique : `fibre_charge_eq_one_iff`). Aucune loi compilée n'impose le signe ou la neutralité de ce bilan ; l'imposer neutre serait poser RH.

## Verdict

1. La grammaire (alternance 2/4, méta-patterns, p_min strictement croissant) est satisfaite à l'identique dans un monde où tous les zéros sont hors ligne. Elle ne lit que la suite des premiers ; « la grammaire avance ⟹ la hauteur avance », lue sur les premiers et l'indice seuls, est FAUSSE dans le monde C, qui a les mêmes premiers.
2. Ce monde tout-OFF à hauteurs gardées existe : c'est celui de ζ(s−δ)ζ(s+δ). Il est séparé du monde réel par trois faits constatés ici : poids exact log p de chaque premier, pôle unique en 1, comptage N(T) (membres par unité de hauteur).
3. Tout-OFF à comptage gardé (B) ne satisfait plus la formule explicite des vrais premiers : les hauteurs ne sont pas libres.
4. Un quartet isolé (D) satisfait toutes les rigidités d'indice et les identités globales de comptage ; il ne se heurte qu'à la taille de ψ(x) − x, en x^{1/2+δ}, que rien d'inconditionnel ne borne.
5. Lien grammaire × énergie × δ (exact) : la traversée d'une fibre OFF porte la charge (M₂²/(M₁M₃))^δ, de signe décidé par la succession des écarts (4 puis 2 : amplification ; 2 puis 4 : atténuation), neutre seulement en ligne.
6. Conséquence pour la piste : la loi sensible à β doit utiliser le POIDS EXACT des premiers ou la DENSITÉ des membres (ce que C viole), pas seulement leurs positions et la grammaire (que C respecte).

RH_FOUND = FALSE.
