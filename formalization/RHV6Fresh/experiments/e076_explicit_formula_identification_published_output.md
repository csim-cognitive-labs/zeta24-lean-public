# E076 / P3 — identification des rayons de la Tour avec la formule explicite (Odlyzko zeros1, 300 zéros publiés, β = 1/2)

Statut : VÉRIFICATION. Référence de score uniquement : k_ref = ⌊(T log p_{n+1} − φ)/π⌋ (= K_HIST 15/15).
Grille : log-uniforme sur [2, 4000], 24 points par cellule π/T_300.

## A. Identification analytique (vérifiée numériquement)

ρ = β + iT, |ρ| = √(β²+T²), arg ρ = atan(T/β) = φ(β,T) (β > 0).
x^ρ/ρ = x^β e^{iT log x} / (|ρ| e^{iφ}) = (x^β/|ρ|) · exp(i(T log x − φ)).  Donc arg(x^ρ/ρ) = T log x − φ.
x^ρ/ρ ∈ ℝ  ⟺  T log x − φ ≡ 0 (mod π)  ⟺  log x = (φ + kπ)/T  ⟺  x = C_k(β,T).  Les rayons sont exactement les x où x^ρ/ρ est réel.
Pour la paire (ρ, ρ̄) : x^ρ̄/ρ̄ = conj(x^ρ/ρ), donc la contribution de la paire à ψ(x) = x − Σ_ρ x^ρ/ρ − log 2π − ½log(1−x^{−2}) est
  −2 Re(x^ρ/ρ) = −2 x^β cos(T log x − φ)/|ρ|.
Au rayon C_k : cos(T log C_k − φ) = cos(kπ) = (−1)^k, la paire vaut (−1)^{k+1}·2 C_k^β/|ρ| (enveloppe, signe alterné).
Aux mi-rayons M_k = exp((φ + π/2 + kπ)/T) : cos = 0, la paire s'annule EXACTEMENT.
Extrema exacts de x^β cos(T log x − φ) : d/dx = x^{β−1}[β cos(·) − T sin(·)] = 0 ⟺ tan(T log x − φ) = β/T ⟺ T log x − φ = kπ + atan(β/T) = kπ + (π/2 − φ)
  ⟺ T log x = kπ + π/2 ⟺ x = exp((k + ½)π/T) = C_k · exp(atan(β/T)/T).  Décalage log = atan(β/T)/T ≈ β/T², soit atan(β/T)/π ≈ β/(πT) cellule.
  (De même d/dx[2Re(x^ρ/ρ)] = 2x^{β−1}cos(T log x) : la dérivée du terme s'annule exactement à T log x ≡ π/2 mod π.)
Largeur de la cellule [C_k, C_{k+1}] en log x : π/T = demi-période du terme du zéro (période 2π/T).  La cellule est une demi-période de l'oscillation propre du zéro,
  du sommet (−1)^k·enveloppe au sommet (−1)^{k+1}·enveloppe, passant par zéro au mi-rayon M_k.

- contrôle numérique sur 300 zéros × 4 rayons (k_ref, k_ref+1, 0, 7) : max |Im(x^ρ/ρ)|/|x^ρ/ρ| aux rayons = 1.01e-12 ;
  max |Re(x^ρ/ρ)|/|x^ρ/ρ| aux mi-rayons = 8.45e-13 ; dérivée relative de x^β cos(T log x − φ) au point prédit exp((k+½)π/T) = 1.81e-10.
- décalage extremum/rayon en fraction de cellule, atan(β/T)/π : Z1 0.01126, Z15 0.00244, Z300 0.00029.

Grille : 31465 points, dlog = 2.416e-04 ; matrice des termes (300, 31465) calculée en 0.4s.

## B. Caractéristiques testées

Colonnes : hits/N testés (k_cand = k_ref), hits/15 (états historiques), moyenne ± écart-type de k_cand − k_ref,
quantiles 0/25/50/75/100 de la distance en cellules (x_cand − p_{n+1})·T_n/(π p_{n+1}).

| caractéristique | hits/N | hits/15 | k_cand − k_ref | distance en cellules (0/25/50/75/100 %) | note |
|---|---|---|---|---|---|
| F1 θ=0.3: plus grand x où ψ_n croît de > θ·log x sur une cellule π/T_n | 0/300 | 0/15 | 136.4 ± 21.1 | 172.7 / 247.0 / 359.8 / 566.9 / 5364.5 |  |
| F1 θ=0.5: plus grand x où ψ_n croît de > θ·log x sur une cellule π/T_n | 0/300 | 0/15 | 136.4 ± 21.1 | 172.7 / 247.0 / 359.8 / 566.9 / 5364.5 |  |
| F1 θ=0.7: plus grand x où ψ_n croît de > θ·log x sur une cellule π/T_n | 0/300 | 0/15 | 136.4 ± 21.1 | 172.7 / 247.0 / 359.8 / 566.9 / 5364.5 |  |
| F1r θ=0.3: plus grand x où le résidu ψ_n − x − lisse croît de > θ·log x sur une cellule | 0/300 | 0/15 | 135.4 ± 20.9 | 168.7 / 242.9 / 355.1 / 562.5 / 5364.5 |  |
| F1r θ=0.5: plus grand x où le résidu ψ_n − x − lisse croît de > θ·log x sur une cellule | 0/300 | 0/15 | 135.3 ± 20.9 | 168.6 / 242.8 / 355.0 / 561.5 / 5364.5 |  |
| F1r θ=0.7: plus grand x où le résidu ψ_n − x − lisse croît de > θ·log x sur une cellule | 0/300 | 0/15 | 135.2 ± 21.0 | 168.4 / 242.6 / 354.7 / 560.4 / 5364.5 |  |
| F1f θ=0.3: premier x où ψ_n DÉCROÎT de > θ·log x sur une cellule (première faute de monotonie) | 0/277 | 0/6 | -187.8 ± 142.9 | -163.1 / -105.5 / -82.7 / -41.1 / 91.1 |  |
| F1f θ=0.5: premier x où ψ_n DÉCROÎT de > θ·log x sur une cellule (première faute de monotonie) | 0/28 | 0/0 | -93.9 ± 103.7 | -119.4 / -106.1 / -99.2 / 56.9 / 72.9 |  |
| F1f θ=0.7: premier x où ψ_n DÉCROÎT de > θ·log x sur une cellule (première faute de monotonie) | 0/0 | 0/0 | — | — | condition jamais satisfaite sur [2,4000]  |
| F1g: premier x où ψ_n décroît sur une cellule (première décroissance) | 0/299 | 0/14 | -614.0 ± 339.7 | -172.3 / -138.3 / -102.0 / -61.5 / -3.6 |  |
| F1h: plus grand x tel que < 10 % des cellules de [2,x] soient décroissantes pour ψ_n | 0/300 | 0/15 | -609.2 ± 346.0 | -172.3 / -138.1 / -101.6 / -61.1 / 5364.5 |  |
| F1' θ=0.5, dernier maximum local de l'accroissement sur une cellule | 0/300 | 0/15 | 134.6 ± 21.5 | 167.0 / 240.9 / 352.5 / 551.4 / 3230.5 |  |
| F2: x/log x = T_n/2π (échelle de résolution 2πx/T_n = écart moyen log x) | 2/299 | 2/14 | -112.4 ± 65.2 | -125.5 / -98.0 / -68.6 / -37.3 / 1.7 |  |
| F2': x/log x = T_n/π (demi-résolution : cellule π/T_n = écart moyen) | 2/300 | 0/15 | -30.3 ± 28.8 | -66.3 / -46.7 / -25.1 / -4.2 / 22.1 |  |
| F3 (contrôle E075): x/log x = n+1 | 0/300 | 0/15 | 17.8 ± 7.2 | -1.5 / 13.4 / 20.2 / 25.8 / 31.0 | contrôle, utilise n |
| F3 (contrôle E075): x = li⁻¹(n+1) | 1/300 | 1/15 | -6.5 ± 1.2 | -9.2 / -6.9 / -6.3 / -5.7 / -0.3 | contrôle, utilise n |
| F4a: pente 1 = amplitude cohérente des dérivées Σ_{j≤n} 2x^{−1/2} → x = 4n² | 0/300 | 0/15 | 467.0 ± 255.0 | 1.5 / 3574.0 / 10397.4 / 19488.7 / 30982.1 |  |
| F4b: pente 1 = amplitude rms des dérivées x^{−1/2}√(2n) → x = 2n | 0/300 | 0/15 | -107.2 ± 58.9 | -120.6 / -94.7 / -67.0 / -37.4 / -1.1 |  |
| F4c: amplitude cohérente x^{1/2}Σ2/|ρ_j| = log x (plus grand x) | 1/11 | 1/11 | 14.6 ± 16.4 | -10.9 / 4.0 / 41.8 / 266.4 / 4909.7 |  |
| F4d: amplitude rms x^{1/2}√(2Σ|ρ_j|⁻²) = log x (plus grand x) | 2/300 | 0/15 | 20.1 ± 54.4 | -72.3 / -24.0 / 40.0 / 149.2 / 12144.5 |  |
| F4e: enveloppe du seul terme n, 2x^{1/2}/|ρ_n| = log x (plus grand x) | 0/300 | 0/15 | 677.2 ± 272.1 | 4909.7 / 94045.8 / 108382.2 / 132565.7 / 194667.3 |  |
| F4f: enveloppe du terme n = 1 : x = |ρ_n|²/4 | 0/300 | 0/15 | 338.2 ± 170.7 | 70.5 / 1410.8 / 2873.3 / 4425.2 / 6179.6 |  |
| F6 (max, tol 1.0 cellule): plus grand x où un extremum du terme n coïncide avec un extremum de ψ_{n−1}−x | 0/299 | 0/14 | 135.7 ± 20.3 | 168.8 / 243.0 / 355.5 / 555.9 / 3412.9 |  |
| F6 (min, tol 1.0 cellule): plus grand x où un extremum du terme n coïncide avec un extremum de ψ_{n−1}−x | 0/299 | 0/14 | 135.4 ± 20.0 | 166.8 / 245.2 / 351.9 / 546.0 / 4247.6 |  |
| F6 (max, tol 0.25 cellule): plus grand x où un extremum du terme n coïncide avec un extremum de ψ_{n−1}−x | 0/298 | 0/13 | 127.4 ± 22.5 | 61.2 / 227.1 / 300.9 / 471.2 / 3079.3 |  |
| F6 (min, tol 0.25 cellule): plus grand x où un extremum du terme n coïncide avec un extremum de ψ_{n−1}−x | 0/299 | 0/14 | 126.5 ± 23.5 | 59.5 / 221.2 / 292.3 / 440.7 / 2937.9 |  |
| F6 (max, tol 0.1 cellule): plus grand x où un extremum du terme n coïncide avec un extremum de ψ_{n−1}−x | 0/298 | 0/13 | 108.1 ± 37.4 | -60.0 / 161.6 / 243.2 / 355.5 / 3079.3 |  |
| F6 (min, tol 0.1 cellule): plus grand x où un extremum du terme n coïncide avec un extremum de ψ_{n−1}−x | 0/299 | 0/14 | 109.1 ± 35.2 | -18.2 / 162.6 / 238.2 / 364.4 / 2245.4 |  |
| F7 ponctuel (first): x où |terme n| > |ψ_{n−1} − x − lisse| | 0/299 | 0/14 | -595.8 ± 330.2 | -172.3 / -138.2 / -101.9 / -61.4 / -4.0 |  |
| F7 ponctuel (last): x où |terme n| > |ψ_{n−1} − x − lisse| | 0/299 | 0/14 | 133.0 ± 19.7 | 142.5 / 246.3 / 328.8 / 499.9 / 5159.4 |  |
| F7 rms fenêtre 1 cellule(s) (first): rms(terme n) > rms(ψ_{n−1} − x − lisse) | 0/279 | 0/13 | -525.3 ± 325.6 | -172.3 / -134.6 / -96.8 / -57.1 / 778.3 |  |
| F7 rms fenêtre 1 cellule(s) (last): rms(terme n) > rms(ψ_{n−1} − x − lisse) | 0/279 | 0/13 | -368.8 ± 331.3 | -172.1 / -131.3 / -89.6 / -27.0 / 2907.9 |  |
| F7 rms fenêtre 5 cellule(s) (first): rms(terme n) > rms(ψ_{n−1} − x − lisse) | 0/0 | 0/0 | — | — | condition jamais satisfaite sur [2,4000]  |
| F7 rms fenêtre 5 cellule(s) (last): rms(terme n) > rms(ψ_{n−1} − x − lisse) | 0/0 | 0/0 | — | — | condition jamais satisfaite sur [2,4000]  |
| F8a: cellule de plus grand accroissement de ψ_n (marche maximale) | 0/300 | 0/15 | 132.8 ± 20.5 | 167.0 / 240.9 / 323.1 / 503.8 / 5364.5 |  |
| F8a': cellule de plus grand accroissement relatif de ψ_n (Δψ/log x) | 0/300 | 0/15 | 130.6 ± 20.5 | 167.0 / 240.9 / 317.4 / 440.4 / 5364.5 |  |
| F8b: dernier passage par zéro de ψ_n − x − lisse dans [2,4000] | 0/300 | 0/15 | 133.2 ± 20.2 | 172.2 / 246.7 / 328.8 / 503.8 / 5572.0 |  |
| F8c: plus grand x où ψ_n décroît sur une cellule (dernier « palier ») | 1/299 | 1/14 | 11.8 ± 30.0 | -52.2 / -7.6 / 7.1 / 41.9 / 121.4 |  |
| F8d: fenêtre 1 cellule(s) de cohérence maximale entre terme n et ψ_{n−1}−x−lisse | 2/299 | 0/14 | -183.3 ± 231.6 | -170.5 / -107.5 / -63.7 / -5.9 / 3184.2 |  |
| F8d': fenêtre 1 cellule(s) de cohérence minimale (anti-phase) entre terme n et ψ_{n−1}−x−lisse | 0/299 | 0/14 | -160.1 ± 199.0 | -166.0 / -104.9 / -62.6 / -16.3 / 4961.8 |  |
| F8d: fenêtre 3 cellule(s) de cohérence maximale entre terme n et ψ_{n−1}−x−lisse | 0/299 | 0/14 | -89.4 ± 113.3 | -143.8 / -94.6 / -52.1 / -3.5 / 693.5 |  |
| F8d': fenêtre 3 cellule(s) de cohérence minimale (anti-phase) entre terme n et ψ_{n−1}−x−lisse | 0/299 | 0/14 | -98.0 ± 108.1 | -142.6 / -97.9 / -58.9 / -16.7 / 2028.9 |  |
| F8e (trivial): x de |ψ_n − ψ_{n−1}| maximal sur [2,4000] | 0/300 | 0/15 | 136.5 ± 21.0 | 172.7 / 247.8 / 361.1 / 568.5 / 5346.2 | enveloppe ∝ √x : toujours près de 4000 |
| F8f: dernier x où |ψ_n − x − lisse| ≤ ½ log x | 0/300 | 0/15 | 136.1 ± 21.6 | 173.7 / 248.4 / 362.0 / 531.9 / 5768.1 |  |
| F8h: plus grand x où l'accroissement max de ψ_n sur 3 cellules atteint encore log x | 0/300 | 0/15 | 133.4 ± 21.1 | 166.9 / 238.9 / 346.7 / 537.0 / 3166.5 |  |

F5 (corrélation de ψ_n avec l'escalier des premiers) : NON exécutée comme producteur (utilise les premiers) ; non utilisée.

## C. Position de la cellule d'entrée par rapport à l'horizon de résolution de ψ_n

- x_res(n) := solution de x/log x = T_n/2π. Rapport p_{n+1}/x_res : min 0.82, médiane 3.04, max 3.67 ; p_{n+1} > x_res dans 294/299 cas.
- Z1 : T = 14.135, x_res = nan, p_2 = 3, cellule [2.712, 3.387]
- Z15 : T = 65.113, x_res = 37.6, p_16 = 53, cellule [51.016, 53.538]
- Z300 : T = 541.847, x_res = 543.1, p_301 = 1993, cellule [1983.039, 1994.569]

- accroissement de ψ_n (n zéros) sur la cellule [C⁻,C⁺] de la référence, rapporté au saut log p_{n+1} : médiane 1.438, ≥ 0.5 dans 295/300, ≥ 1 dans 234/300 ; la cellule contient parfois ≥ 2 premiers (168/300, E075).
- même accroissement avec les 300 zéros (ψ_300) : médiane 1.514, ≥ 0.5 dans 298/300.
- accroissement du seul terme principal x sur une cellule à p_{n+1} : π p_{n+1}/T_n ; rapport à log p_{n+1} : min 0.48, médiane 1.28, max 1.53
  (la cellule d'entrée de la référence est au x où πx/T_n ≈ log x ⇔ x/log x ≈ T_n/π, à comparer à F2' ci-dessus).

## C2. Rang de la cellule de référence parmi toutes les cellules de [2,4000] (statistiques locales de ψ_n, sans premier)

Pour chaque n, chaque cellule [C_k, C_{k+1}] ⊂ [2,4000] reçoit une statistique ; on lit le percentile de la cellule k_ref (0 = plus petite, 1 = plus grande).
Si la cellule d'entrée n'est distinguée par aucune statistique, les percentiles sont répartis uniformément.

| statistique | n testés | percentile de k_ref : moyenne | 0/25/50/75/100 % | k_ref = max | k_ref = min |
|---|---|---|---|---|---|
| Δψ_n sur la cellule | 300 | 0.775 | 0.11/0.70/0.82/0.88/0.99 | 0/300 | 0/300 |
| Δ(résidu) sur la cellule | 300 | 0.657 | 0.02/0.31/0.80/0.93/1.00 | 1/300 | 0/300 |
| Δψ_n/log x | 300 | 0.771 | 0.17/0.69/0.82/0.89/0.99 | 0/300 | 0/300 |
| |résidu| à C⁻ | 300 | 0.684 | 0.01/0.53/0.77/0.88/1.00 | 0/300 | 0/300 |
| cohérence terme n · résidu_{n−1} sur la cellule | 300 | 0.486 | 0.01/0.11/0.34/0.89/0.99 | 1/300 | 1/300 |
| |Δψ_n − log C⁻| (proximité d'un saut unité) | 300 | 0.491 | 0.01/0.18/0.46/0.77/1.00 | 5/300 | 0/300 |

## D. Constats
- Identification analytique : les rayons C_k sont exactement les x où x^ρ/ρ est réel ; la cellule est une demi-période du terme du zéro ; annulation exacte aux mi-rayons ; extrema à atan(β/T)/π ≈ β/(πT) cellule des rayons (vérifié à 1e-12 sur 300 zéros).
- Meilleure caractéristique sans premier : « F2: x/log x = T_n/2π (échelle de résolution 2πx/T_n = écart moyen log x) » avec 2/300 et 2/15.
- Aucune caractéristique sans premier n'atteint 15/15 ni 300/300 : VRAI
- Les contrôles F3 (utilisant n) reproduisent le résultat E075 (quelques hits, écart de plusieurs cellules).

STATUS = VERIFICATION
