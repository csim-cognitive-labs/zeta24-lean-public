# E308 — Reconstruction arithmétique depuis les seuls premiers

## E307

E307, cité par le prompt (`T = 14,1284`, `β = 0,5038`), n'existe pas dans le dépôt (aucun fichier, aucun commit). E308 refait
l'inversion avec un protocole déclaré (`e308_prime_only_inversion.py`, en-tête P1–P6).

## Entrées

Crible jusqu'à 10⁸ (5 761 455 premiers, 5 762 859 puissances) ; `ψ`, `π`, `li`, écarts `p_{n+1} − p_n`, résidus `ψ(p) − p` aux
événements premiers et leurs variations (`e308_prime_events.csv`, 200 000 événements). Aucune hauteur de zéro n'entre dans la
détection ni dans l'ajustement ; `mpmath.zetazero` sert au contrôle après estimation.

## Détection (P3)

Spectre `|Σ Λ(n) n^{−σ} w(log n/log X) e^{−iT log n} − pôle|`, fenêtre de Hann, `σ ∈ {0,3 ; 0,5 ; 0,7 ; 0,9}` ; pic retenu s'il
l'est pour les quatre `σ` (le choix d'un poids ne décide pas de la détection). Résultat (X = 1e5, 1e6, 1e7, T ∈ [5, 60]) :
14,13 ; 21,02 ; 25,01 ; 30,42 ; 32,94 ; 37,59 ; 40,92 ; 43,33 ; 48,01 ; 49,77 ; 52,97 ; 56,45 ; 59,35 — les 13 premières
hauteurs à la résolution 0,01 près, sans faux pic. Figure : `e308_fig1_prime_spectrum.png`.

## Ajustements A / B / C (P4–P6)

Canal `g(u) = ψ(e^u) − e^u + log 2π + ½ log(1 − e^{−2u})`, modes `c_j e^{(β_j + iT_j)u}` + conjugués, amplitudes complexes libres
(le coefficient `−1/ρ` n'est pas imposé). A : `(β_j, T_j)` libres ; B : `β` commun libre ; C : `β = 1/2`. Départs `β ∈ {0,25 ; 0,75}`,
jamais 1/2.

### E308 (pondération `e^{−u}`, ajustement sur `[10, X/10]`)

Défaut déclaré : la pondération par l'échelle de Chebyshev concentre l'ajustement sur les petites abscisses ; les estimations ne
varient presque pas avec l'horizon (K = 1 : `β₁ = 0,445–0,446` de 1e5 à 1e8, `T₁ = 14,146`). Ce biais est un effet de troncature
(les zéros non ajustés pèsent le plus aux petites abscisses), pas une mesure de `β₁`. `e308_fits.csv`, `e308_fig2_ABC_horizons.png`.

### E308b (amendement déclaré : pondérations `x^{−θ}`, fenêtres `[X/1000, X/10]`, prédiction `[X/10, X]`)

54 ajustements (X = 1e6, 1e7, 1e8 ; θ = 1/2, 3/4, 1 ; K = 6, 13 ; A, B, C). `e308b_fits.csv`, `e308b_results.json`,
`e308_fig3_beta_by_mode_weighting.png`.

| Mesure | Valeur |
|---|---|
| `β₁` (A), sur les 18 ajustements | 0,488 – 0,528, écart-type d'ajustement 0,005 – 0,008 |
| `|T₁ − 14,1347|` | ≤ 0,024 |
| exposant commun (B) | 0,478 – 0,522 |
| modes élevés de A (K = 13) | instables, `β` de 0 à 1 (troncature : modes non ajustés au-delà de T = 60) |
| gain hors échantillon, C − B | −0,007 à +0,005 |
| gain hors échantillon, C − A | −0,06 à +0,26 (A sur-ajuste à K = 13) |
| gain hors échantillon vs modèle nul | 0,11 à 0,38 |
| erreur relative du coefficient du mode 1 (C) vs `−1/ρ₁` | 0,010 – 0,28 |

### Erreurs

Les écarts `β₁ − 1/2` (jusqu'à 0,028) dépassent l'écart-type d'ajustement : l'erreur dominante est systématique (troncature à 6 ou
13 modes, pondération, fenêtre), non statistique. Aucune barre d'erreur certifiée n'est obtenue : la queue des zéros non ajustés
n'est pas bornée dans ce protocole.
