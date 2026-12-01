# E079 — les deux points de départ de la Tour (k = 0, 1) et leur lien exact avec (β, T) (Odlyzko zeros1, 300 zéros publiés)

## A. Tableau de l'auteur pour Z1 (T = 14.134725141735), depuis k = 0

| k | C_k | C_{k+1} |
|---|---|---|
| 0 | 1.114748 | 1.392206 |
| 1 | 1.392206 | 1.738721 |
| 2 | 1.738721 | 2.171483 |
| 3 | 2.171483 | 2.711959 |
| 4 | 2.711959 | 3.386957 |
| 5 | 3.386957 | 4.229959 |
| 6 | 4.229959 | 5.282783 |

- écart maximal aux 14 valeurs de l'auteur : 4.7e-07 (exact à l'arrondi 10⁻⁶).

## B. Points de départ (C_0, C_1) des 300 zéros publiés

| n | T | φ | C_0 = e^{φ/T} | C_1 = e^{(φ+π)/T} | C_1/C_0 = e^{π/T} | T log C_0 = φ |
|---|---|---|---|---|---|---|
| 1 | 14.134725 | 1.535437 | 1.114748 | 1.392206 | 1.248897 | 1.535437 |
| 2 | 21.022040 | 1.547016 | 1.076366 | 1.249862 | 1.161187 | 1.547016 |
| 3 | 25.010858 | 1.550808 | 1.063968 | 1.206368 | 1.133839 | 1.550808 |
| 4 | 30.424876 | 1.554364 | 1.052416 | 1.166895 | 1.108777 | 1.554364 |
| 5 | 32.935062 | 1.555616 | 1.048366 | 1.153292 | 1.100085 | 1.555616 |
| 6 | 37.586178 | 1.557494 | 1.042308 | 1.133173 | 1.087176 | 1.557494 |
| 7 | 40.918719 | 1.558578 | 1.038824 | 1.121723 | 1.079801 | 1.558578 |
| 8 | 43.327073 | 1.559257 | 1.036643 | 1.114601 | 1.075202 | 1.559257 |
| 9 | 48.005151 | 1.560381 | 1.033038 | 1.102905 | 1.067632 | 1.560381 |
| 10 | 49.773832 | 1.560751 | 1.031854 | 1.099081 | 1.065152 | 1.560751 |
| 11 | 52.970321 | 1.561357 | 1.029915 | 1.092845 | 1.061103 | 1.561357 |
| 12 | 56.446248 | 1.561939 | 1.028058 | 1.086898 | 1.057234 | 1.561939 |
| 13 | 59.347044 | 1.562372 | 1.026676 | 1.082488 | 1.054362 | 1.562372 |
| 14 | 60.831779 | 1.562577 | 1.026020 | 1.080399 | 1.053001 | 1.562577 |
| 15 | 65.112544 | 1.563117 | 1.024297 | 1.074929 | 1.049432 | 1.563117 |
| 50 | 143.111846 | 1.567303 | 1.011012 | 1.033451 | 1.022195 | 1.567303 |
| 100 | 236.524230 | 1.568682 | 1.006654 | 1.020114 | 1.013371 | 1.568682 |
| 200 | 396.381854 | 1.569535 | 1.003968 | 1.011956 | 1.007957 | 1.569535 |
| 300 | 541.847437 | 1.569874 | 1.002901 | 1.008733 | 1.005815 | 1.569874 |

- C_0 ∈ [1.002901, 1.114748] : le point de départ est toujours dans (1, e^{π/(2T)}) car φ ∈ (π/2 − β/T, π/2) ; C_0 → 1 quand T → ∞ (C_0 = 1 + π/(2T) + O(1/T²) : écart max 3.6e-03).
- C_1 ∈ [1.008733, 1.392206] ; C_1/C_0 = e^{π/T} exactement (écart max 2.2e-16).

## C. Lien exact avec (β, T) depuis les deux points de départ

- T = π / log(C_1/C_0) : écart max |T_rec − T| = 2.2e-11 sur 300 zéros.
- β = T / tan(T log C_0) : écart max |β_rec − 1/2| = 5.3e-11 sur 300 zéros.
- Ce sont les inversions compilées `recovers_T` et `recovers_beta` (Tower/ProperTower.lean) appliquées à la paire `analyticPairAt z 0` ; elles valent pour toute paire (C_k, C_{k+1}) (périodicité de la tangente) : la paire k = 0 n'a pas de privilège dans l'inversion.

## D. Les deux points de départ des deux Tours d'un couple hors ligne (algèbre seule, aucun point hors ligne évalué)

- z = (β, T), z* = (1−β, T) : C_0(z) = e^{atan(T/β)/T}, C_0(z*) = e^{atan(T/(1−β))/T} ; C_0(z)/C_0(z*) = exp((φ − φ*)/T) avec φ − φ* = atan(T(1−2β)/(β(1−β)+T²)) (E076 P4). Sur la ligne, φ = φ* et les deux points de départ coïncident ; hors ligne ils diffèrent d'un facteur 1 + O((1−2β)/T³).
- Le pas d'un rayon au suivant, e^{π/T}, est le même pour les deux Tours (même T).

## E. Constats

1. Les deux points de départ sont déterminés exactement par (β, T) : C_0 = e^{φ/T}, C_1 = C_0·e^{π/T}, φ = atan(T/β). Tableau de l'auteur pour Z1 : exact.
2. Réciproquement (β, T) se lit exactement sur (C_0, C_1) : T = π/log(C_1/C_0), β = T/tan(T log C_0) (10⁻¹² sur 300 zéros ; théorèmes compilés).
3. La paire (C_0, C_1) est, dans le Lean actuel, `analyticPairAt z 0` : un contrôle analytique de formule, non un contact de la Tour (maîtres, sixième correction ; commit f8a880b4 « branche principale k = 0 appelée état propre » enregistré comme erreur de représentation). Le texte des maîtres et la formulation de l'auteur (« k = 0 donne le point de départ de la Tour ») diffèrent sur le statut de cette paire ; rien n'est modifié ici, la décision est celle de l'auteur.
4. L'entrée est C⁻ = C_0·e^{kπ/T} : k demi-tours après le point de départ (E075). Les points de départ fixent l'échelle et le pas, pas k.

```text
START_POINTS       = (C_0, C_1) = (e^{φ/T}, e^{(φ+π)/T}), φ = atan(T/β) ; Z1 : (1.114748, 1.392206) ; tableau de l'auteur exact
LINK_TO_BETA_T     = T = π/log(C_1/C_0), β = T/tan(T log C_0) : exact (10⁻¹²), compilé (recovers_T, recovers_beta)
LEAN_STATUS        = analyticPairAt z 0 (contrôle analytique) ; statut « point de départ de la Tour » non inscrit aux maîtres
MASTERS_MODIFIED   = FALSE
STATUS             = VERIFICATION
```
