# E324 — amplitude imposée au zéro k par les écarts premiers (non-compensation), lue sans calibration

Exécution : `python3 e324_imposed_amplitude.py` (≈ 90 s ; plage des premiers `10³ ≤ p ≤ 10⁶`, 78 329 écarts ; variable `E324_X` pour l'horizon).
Sorties : `results.json`, `e324_output.md`, `e324_run.log`, `e324_imposed_vs_exact.png`, `e324_beta_read.png`, `e324_amplitude_halfturns.png`.

## Objet mesuré
La contribution PROPRE du vrai zéro k (paire conjuguée comptée une fois) au reste lissé des premiers
`R(x) = Σ_{n<x} Λ(n)(1 − n/x) − fond` (définition de `smoothedRemainder`, poids exacts), sur chaque écart premier `[p_n, p_{n+1}]`.
Ce n'est pas une rencontre collective ni un signal du canal de comptage `J` (non formalisé).

## Construction
- Série imposée : `I_k(n) = ΔR(n) − Σ_{j≠k} Δc_j(n)`, `c_j(x) = −2 Re(x^{ρ_j}/(ρ_j(ρ_j+1)))`, j sur les 5000 zéros publiés (`data/odlyzko_zeros1_first5000.txt`, multiplicité 1), incrément = différence aux bornes de l'écart.
- `R` exact en `longdouble` ; fond `x/2 − ζ'/ζ(0) + ζ'/ζ(−1)/x +` zéros triviaux (n'intervient pas dans les incréments).
- Aucun zéro fabriqué, remplacé ou inséré ; aucune normalisation par √x ; aucune calibration sur un contrôle ON dans la lecture de β.
- Lecture sur `I_k` seule : base `x^{1/2+iT_k}` (choix de base, fréquence = hauteur publiée `T_k`), amplitude complexe libre, moindres carrés pondérés (poids déclarés `√x/g`, g = taille de l'écart).
  (a) exposant global libre (projection variable, grille puis parabole), incertitude par jackknife sur 5 blocs de log x ;
  (b) amplitude `|α_w|` par demi-tours (fenêtres de largeur π/T_k en log x, tuilage sans référence de phase), pente de `ln|α_w|` contre `log x` (OLS), rapport d'amplitudes entre demi-tours consécutifs comparé à `e^{(β−1/2)π/T}`.
- Témoin : `ζ(s−δ)ζ(s+δ)`, δ = 0,1, poids `Λ(n)(n^δ+n^{−δ})`, pôles en `1 ± δ`, zéros `1/2 ± δ + iT_j` ; même procédure. Il n'est qu'un filtre : il doit lire sa propre pente (la paire lue par la même procédure sur le modèle exact : 0,0768), jamais un énoncé sur zêta.

## Résultats (9 PASS, 0 FAIL, 89 s)
- E0 formule explicite : `R(p) − Σ_{5000} c_j(p)` rms 1,5e−3 pour rms(R) = 6,3 (ζ) ; témoin 6,2e−3 pour 25,5.
- M1 non-compensation : au niveau (cumul des écarts) `c_k` imposé contre `c_k` exact du vrai zéro, résidu relatif 2,9e−4 (k=1) à 8,8e−3 (k=20), médiane 4e−3. Par écart, le résidu relatif est de 0,115 (k=1) à 0,63 (k=20) : c'est la queue au-delà de T = 5448, amplifiée par sa fréquence dans un incrément ; corrélation par écart 0,85–0,99 (mesure, seuil non fixé a priori).
- M2 exposants lus sur `I_k` seule : `β̂_k` global entre 0,4997 et 0,5003, par demi-tours entre 0,4990 et 0,5003 ; incertitudes 5e−5 à 7e−4 (jackknife) ou 6e−5 à 5e−4 (OLS demi-tours), écart normalisé maximal 0,67 ; aucune lecture en dessous de 1/2 − 0,001 ; les plus bas : k=15, 16 par demi-tours (0,4993 et 0,4990, à 1,6 et 2,3 incertitudes).
- M3 rapport d'amplitudes aux demi-tours consécutifs : médiane entre 0,9993 et 1,0006 pour k = 1..20 (prédit pour β = 1/2 : 1) ; pente `ln(rapport)/(π/T)` compatible avec 0 (z max 0,14) mais peu résolue aux k élevés (peu de fenêtres : sem jusqu'à 0,03) ; la lecture fine est le `β̂` global.
- Biais de méthode (entrée = `Δc_k` exact du vrai zéro, non soustrait) : 0,50000 aux rangs 1, 2, 5, 10, 20.
- Témoin δ = 0,1 : pente lue 0,0768 ± 0,0007 au rang 1 = pente de la paire exacte (0,0768) ; 0,0768 à 0,0810 pour k = 1..20 ; ζ au plus 0,0003 ; rapport médian témoin 1,003–1,017 (> 1 : besoin croissant).

| k | T_k | résidu niveau | β̂ global ± err | β̂ demi-tours ± err | rapport médian | témoin β̂ (pente) |
|---|-----|------|------|------|------|------|
| 1 | 14,135 | 2,9e−4 | 0,50005 ± 0,00010 | 0,50003 ± 0,00006 | 1,0000 | 0,5768 |
| 2 | 21,022 | 6,6e−4 | 0,49993 ± 0,00005 | 0,50002 ± 0,00010 | 1,0000 | 0,5774 |
| 5 | 32,935 | 1,6e−3 | 0,50004 ± 0,00010 | 0,50014 ± 0,00019 | 1,0002 | 0,5791 |
| 10 | 49,774 | 3,7e−3 | 0,50000 ± 0,00045 | 0,50022 ± 0,00034 | 1,0002 | 0,5800 |
| 15 | 65,113 | 6,3e−3 | 0,49998 ± 0,00071 | 0,49927 ± 0,00045 | 0,9997 | 0,5796 |
| 20 | 77,145 | 8,8e−3 | 0,50008 ± 0,00021 | 0,50027 ± 0,00051 | 0,9998 | 0,5810 |

(table complète : `results.json`.)

## Limites
- Mesure finie (x ≤ 10⁶, 78 329 écarts, 5000 zéros) ; ni dérivation ni preuve. Les exclusions lues sont de type « β ≥ 1/2 − quelques 10⁻⁴ à cet horizon », jamais une position arbitrairement proche d'un demi.
- Circularité partielle assumée : la série imposée soustrait les contributions des AUTRES zéros publiés (j ≠ k, avec β_j = 1/2 publié) ; M1 vérifie donc la formule explicite et la queue, pas une indépendance par rapport à ces zéros. La lecture de β_k n'utilise ni β_k publié ni calibration, mais son entrée dépend des hauteurs et du statut des autres zéros.
- La fréquence est la hauteur publiée `T_k` (un balayage de T n'a pas été fait) ; la lecture de β suppose donc la fréquence connue.
- Poids de moindres carrés déclarés (`√x/g`), choix de méthode ; fenêtres de largeur π/T non réglées.
- Le témoin lit la pente d'une paire (`δ⟨tanh δu⟩` sur la plage), pas l'asymptote δ : l'asymptote n'est atteinte que pour `u ≫ 1/δ`.
- Canal lissé seulement ; le canal de comptage `J` n'est pas formalisé. Aucun comptage N(T) n'intervient. Aucun Lean modifié.
