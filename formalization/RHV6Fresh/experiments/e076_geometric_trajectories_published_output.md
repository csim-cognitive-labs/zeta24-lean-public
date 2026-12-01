# E076 / P2 — trajectoires géométriques Γ_{β,T} : recherche de la position d'intersection A(β,T) (Odlyzko zeros1, 300 zéros publiés, β = 1/2)

Statut : VÉRIFICATION. Référence : k_ref = ⌊(T log p_{n+1} − φ)/π⌋ (E075), = K_HIST sur les 15 états historiques.

## 0. Contrôles
- k_ref = K_HIST sur les 15 historiques : 15/15
- contrôle A = p_{n+1} : floor((T log A − φ)/π) = k_ref : 300/300 (par construction)
- contrôle A = p_{n+1} avec k_after = floor + 1 : 0/300 (décalé de +1 partout, comme attendu)
- contrôle A = 1 : floor((T·0 − φ)/π) = [-1] sur les 300 (φ ∈ (π/2 − 1/(2T), π/2) ⇒ floor(−φ/π) = −1) ; k_after(1) = [0] ; hits k_ref : 0/300 (aucun, k_ref ≥ 4)

## 1. Énumération des trajectoires

- rayons de départ r₀ : 18 (dont |1−ρ̄| ≡ |ρ| à β = 1/2 : dégénéré, même valeur) ; angles θ₀ : 9 (dont un doublon π/2−φ) ; sens : 2 ; périodes : 2 ; cibles : 3 ; contacts : A_after / A_before ; conventions δ ∈ {−1,0,+1}
- rayons de départ non définis (valeur ≤ 0) : {'(T/2π) log(T/2πe) [RvM main term]': 1} zéros (comptés comme échecs)
- définitions évaluées : 11664 ; chacune scorée sur 300 zéros (k_ref) et sur les 15 historiques (K_HIST)
- meilleur score sur 300 : 3/300 ; meilleur score sur 15 : 3/15
- définitions atteignant ≥ 15/15 : 0 ; atteignant 300/300 : 0

### 1.a Table des 25 meilleures combinaisons

| rang | définition | hits/300 | hits/15 | mean(k_cand − k_ref) | std | max|diff| |
|---|---|---|---|---|---|---|
| 1 | r0=T/π ; θ0=π/2−φ ; sens −T ; mod π (demi-tour) ; cible direction de phase φ ; A_before ; δ=-1 | 3/300 | 3/15 | -217.65 | 121.85 | 423 |
| 2 | r0=T/π ; θ0=π/2−φ ; sens −T ; mod 2π (tour complet) ; cible direction de phase φ ; A_before ; δ=-1 | 3/300 | 3/15 | -217.65 | 121.85 | 423 |
| 3 | r0=T/π ; θ0=2φ ; sens +T ; mod π (demi-tour) ; cible axe imaginaire π/2 ; A_before ; δ=-1 | 3/300 | 3/15 | -217.65 | 121.85 | 423 |
| 4 | r0=T/π ; θ0=2φ ; sens +T ; mod 2π (tour complet) ; cible axe imaginaire π/2 ; A_before ; δ=-1 | 3/300 | 3/15 | -217.65 | 121.85 | 423 |
| 5 | r0=T/π ; θ0=arg ρ depuis l'axe imaginaire = π/2−φ (doublon de π/2−φ) ; sens −T ; mod π (demi-tour) ; cible direction de phase φ ; A_before ; δ=-1 | 3/300 | 3/15 | -217.65 | 121.85 | 423 |
| 6 | r0=T/π ; θ0=arg ρ depuis l'axe imaginaire = π/2−φ (doublon de π/2−φ) ; sens −T ; mod 2π (tour complet) ; cible direction de phase φ ; A_before ; δ=-1 | 3/300 | 3/15 | -217.65 | 121.85 | 423 |
| 7 | r0=T/π ; θ0=0 ; sens +T ; mod π (demi-tour) ; cible direction de phase φ ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 8 | r0=T/π ; θ0=0 ; sens −T ; mod π (demi-tour) ; cible direction de phase φ ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 9 | r0=T/π ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible direction de phase φ ; A_before ; δ=+0 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 10 | r0=T/π ; θ0=0 ; sens −T ; mod 2π (tour complet) ; cible direction de phase φ ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 11 | r0=T/π ; θ0=0 ; sens +T ; mod π (demi-tour) ; cible axe imaginaire π/2 ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 12 | r0=T/π ; θ0=0 ; sens −T ; mod π (demi-tour) ; cible axe imaginaire π/2 ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 13 | r0=T/π ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe imaginaire π/2 ; A_before ; δ=+0 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 14 | r0=T/π ; θ0=0 ; sens −T ; mod 2π (tour complet) ; cible axe imaginaire π/2 ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 15 | r0=T/π ; θ0=φ ; sens +T ; mod π (demi-tour) ; cible axe réel + ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 16 | r0=T/π ; θ0=φ ; sens −T ; mod π (demi-tour) ; cible axe réel + ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 17 | r0=T/π ; θ0=φ ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 18 | r0=T/π ; θ0=φ ; sens −T ; mod 2π (tour complet) ; cible axe réel + ; A_before ; δ=+0 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 19 | r0=T/π ; θ0=−φ ; sens +T ; mod π (demi-tour) ; cible axe réel + ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 20 | r0=T/π ; θ0=−φ ; sens −T ; mod π (demi-tour) ; cible axe réel + ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 21 | r0=T/π ; θ0=−φ ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_before ; δ=+0 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 22 | r0=T/π ; θ0=−φ ; sens −T ; mod 2π (tour complet) ; cible axe réel + ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 23 | r0=T/π ; θ0=π/2−φ ; sens +T ; mod π (demi-tour) ; cible direction de phase φ ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 24 | r0=T/π ; θ0=π/2−φ ; sens +T ; mod 2π (tour complet) ; cible direction de phase φ ; A_before ; δ=+0 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |
| 25 | r0=T/π ; θ0=π/2−φ ; sens +T ; mod π (demi-tour) ; cible axe imaginaire π/2 ; A_before ; δ=-1 | 3/300 | 3/15 | -217.66 | 121.84 | 423 |

### 1.a' Classement dédoublonné : 371 vecteurs k distincts parmi les 11664 définitions (les 25 meilleures classes)

| rang | représentant de la classe | taille de la classe | hits/300 | hits/15 | zéros touchés (n) | mean | std | max|diff| |
|---|---|---|---|---|---|---|---|---|
| 1 | r0=T/π ; θ0=π/2−φ ; sens −T ; mod π (demi-tour) ; cible direction de phase φ ; A_before ; δ=-1 | 6 | 3/300 | 3/15 | [1, 2, 3] | -217.65 | 121.85 | 423 |
| 2 | r0=T/π ; θ0=0 ; sens +T ; mod π (demi-tour) ; cible direction de phase φ ; A_before ; δ=-1 | 54 | 3/300 | 3/15 | [1, 2, 3] | -217.66 | 121.84 | 423 |
| 3 | r0=T/π ; θ0=φ ; sens +T ; mod π (demi-tour) ; cible axe imaginaire π/2 ; A_before ; δ=-1 | 24 | 3/300 | 3/15 | [1, 2, 3] | -218.16 | 121.86 | 424 |
| 4 | r0=|ρ| e^{+φ/T} ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 | 10 | 3/300 | 0/15 | [25, 27, 28] | -99.70 | 69.29 | 221 |
| 5 | r0=|ρ| e^{+φ/T} ; θ0=π/2−φ ; sens −T ; mod 2π (tour complet) ; cible direction de phase φ ; A_after ; δ=+1 | 3 | 3/300 | 0/15 | [24, 25, 26] | -100.22 | 69.28 | 221 |
| 6 | r0=|ρ|=√(β²+T²) ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 | 42 | 3/300 | 0/15 | [24, 25, 26] | -100.22 | 69.28 | 221 |
| 7 | r0=|ρ| e^{−φ/T} ; θ0=φ ; sens +T ; mod π (demi-tour) ; cible axe imaginaire π/2 ; A_before ; δ=-1 | 20 | 3/300 | 0/15 | [16, 17, 18] | -105.70 | 69.29 | 227 |
| 8 | r0=|ρ|=√(β²+T²) ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible direction de phase φ ; A_before ; δ=-1 | 55 | 3/300 | 0/15 | [16, 17, 18] | -105.70 | 69.29 | 227 |
| 9 | r0=(T/2π) log(T/2π) [RvM] ; θ0=0 ; sens +T ; mod π (demi-tour) ; cible axe réel + ; A_after ; δ=+1 | 32 | 2/300 | 2/15 | [1, 2] | -145.86 | 80.74 | 281 |
| 10 | r0=(T/2π) log(T/2π) [RvM] ; θ0=0 ; sens +T ; mod π (demi-tour) ; cible direction de phase φ ; A_after ; δ=+1 | 60 | 2/300 | 2/15 | [2, 3] | -146.33 | 80.71 | 282 |
| 11 | r0=|ρ|=√(β²+T²) ; θ0=π/2−φ ; sens −T ; mod 2π (tour complet) ; cible direction de phase φ ; A_after ; δ=+1 | 6 | 2/300 | 0/15 | [24, 26] | -100.70 | 69.29 | 222 |
| 12 | r0=|ρ|=√(β²+T²) ; θ0=0 ; sens −T ; mod 2π (tour complet) ; cible direction de phase φ ; A_after ; δ=+1 | 81 | 2/300 | 0/15 | [24, 26] | -100.70 | 69.29 | 222 |
| 13 | r0=|ρ|=√(β²+T²) ; θ0=φ ; sens +T ; mod π (demi-tour) ; cible axe imaginaire π/2 ; A_after ; δ=+0 | 178 | 2/300 | 0/15 | [21, 22] | -103.22 | 69.28 | 224 |
| 14 | r0=|ρ|=√(β²+T²) ; θ0=0 ; sens +T ; mod π (demi-tour) ; cible axe réel + ; A_after ; δ=-1 | 272 | 2/300 | 0/15 | [21, 22] | -103.22 | 69.28 | 224 |
| 15 | r0=|ρ|=√(β²+T²) ; θ0=π/2−φ ; sens −T ; mod π (demi-tour) ; cible direction de phase φ ; A_before ; δ=-1 | 48 | 2/300 | 0/15 | [19, 20] | -104.70 | 69.29 | 226 |
| 16 | r0=|ρ|=√(β²+T²) ; θ0=0 ; sens +T ; mod π (demi-tour) ; cible direction de phase φ ; A_before ; δ=-1 | 220 | 2/300 | 0/15 | [19, 20] | -104.70 | 69.29 | 226 |
| 17 | r0=|ρ|=√(β²+T²) ; θ0=φ ; sens +T ; mod π (demi-tour) ; cible axe imaginaire π/2 ; A_before ; δ=-1 | 96 | 2/300 | 0/15 | [18, 20] | -105.22 | 69.28 | 226 |
| 18 | r0=|ρ|=√(β²+T²) ; θ0=−φ ; sens +T ; mod 2π (tour complet) ; cible direction de phase φ ; A_before ; δ=-1 | 51 | 2/300 | 0/15 | [18, 20] | -105.22 | 69.28 | 226 |
| 19 | r0=|ρ|=√(β²+T²) ; θ0=φ ; sens +T ; mod 2π (tour complet) ; cible axe imaginaire π/2 ; A_before ; δ=-1 | 23 | 2/300 | 0/15 | [16, 17] | -106.22 | 69.28 | 227 |
| 20 | r0=|ρ| e^{−φ/T} ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible direction de phase φ ; A_before ; δ=-1 | 10 | 2/300 | 0/15 | [16, 17] | -106.22 | 69.28 | 227 |
| 21 | r0=(T/2π) log(T/2π) [RvM] ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 | 10 | 1/300 | 1/15 | [4] | -144.86 | 80.74 | 280 |
| 22 | r0=(T/2π) log(T/2π) [RvM] ; θ0=0 ; sens −T ; mod 2π (tour complet) ; cible direction de phase φ ; A_after ; δ=+1 | 15 | 1/300 | 1/15 | [1] | -145.33 | 80.71 | 281 |
| 23 | r0=(T/2π) log(T/2π) [RvM] ; θ0=0 ; sens +T ; mod π (demi-tour) ; cible axe réel + ; A_after ; δ=+0 | 72 | 1/300 | 1/15 | [3] | -146.86 | 80.74 | 282 |
| 24 | r0=T/π ; θ0=π/2−φ ; sens −T ; mod 2π (tour complet) ; cible direction de phase φ ; A_after ; δ=+1 | 3 | 1/300 | 1/15 | [5] | -213.65 | 121.85 | 419 |
| 25 | r0=T/π ; θ0=0 ; sens −T ; mod 2π (tour complet) ; cible direction de phase φ ; A_after ; δ=+1 | 12 | 1/300 | 1/15 | [5] | -213.66 | 121.84 | 419 |

- distribution des hits/300 sur les classes : 3:8, 2:12, 1:49, 0:302

### 1.b Meilleur score par rayon de départ (toutes autres options libres)

| r₀ | meilleur hits/300 | hits/15 (même déf.) | définition |
|---|---|---|---|
| |ρ|=√(β²+T²) | 3/300 | 0/15 | r0=|ρ|=√(β²+T²) ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |
| T | 3/300 | 0/15 | r0=T ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |
| β | 0/300 | 0/15 | r0=β ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |
| 1 | 0/300 | 0/15 | r0=1 ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |
| e | 1/300 | 1/15 | r0=e ; θ0=φ ; sens −T ; mod π (demi-tour) ; cible axe imaginaire π/2 ; A_after ; δ=+0 |
| exp(φ) | 1/300 | 1/15 | r0=exp(φ) ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |
| exp(φ/T) [rayon k=0] | 0/300 | 0/15 | r0=exp(φ/T) [rayon k=0] ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |
| |ρ|² | 0/300 | 0/15 | r0=|ρ|² ; θ0=φ ; sens +T ; mod 2π (tour complet) ; cible axe imaginaire π/2 ; A_before ; δ=-1 |
| T/2π | 1/300 | 1/15 | r0=T/2π ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |
| T/π | 3/300 | 3/15 | r0=T/π ; θ0=π/2−φ ; sens −T ; mod π (demi-tour) ; cible direction de phase φ ; A_before ; δ=-1 |
| T log T | 0/300 | 0/15 | r0=T log T ; θ0=φ ; sens +T ; mod 2π (tour complet) ; cible axe imaginaire π/2 ; A_before ; δ=-1 |
| (T/2π) log(T/2π) [RvM] | 2/300 | 2/15 | r0=(T/2π) log(T/2π) [RvM] ; θ0=0 ; sens +T ; mod π (demi-tour) ; cible axe réel + ; A_after ; δ=+1 |
| (T/2π) log(T/2πe) [RvM main term] | 0/300 | 0/15 | r0=(T/2π) log(T/2πe) [RvM main term] ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |
| 2π/T | 0/300 | 0/15 | r0=2π/T ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |
| |ρ| e^{+φ/T} | 3/300 | 0/15 | r0=|ρ| e^{+φ/T} ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |
| |ρ| e^{−φ/T} | 3/300 | 0/15 | r0=|ρ| e^{−φ/T} ; θ0=φ ; sens +T ; mod π (demi-tour) ; cible axe imaginaire π/2 ; A_before ; δ=-1 |
| exp(T) | 0/300 | 0/15 | r0=exp(T) ; θ0=φ ; sens +T ; mod 2π (tour complet) ; cible axe imaginaire π/2 ; A_before ; δ=-1 |
| |1−ρ̄| (=|ρ| à β=1/2, dégénéré) | 3/300 | 0/15 | r0=|1−ρ̄| (=|ρ| à β=1/2, dégénéré) ; θ0=0 ; sens +T ; mod 2π (tour complet) ; cible axe réel + ; A_after ; δ=+1 |

### 1.c Contrôles re-testés d'E075 (rayon-seuil x, k = ⌊(T log x − φ)/π⌋, sans trajectoire) — doivent reproduire E075

| contrôle | hits/15 | hits/300 | E075 |
|---|---|---|---|
| x = T | 0/15 | 2/300 | 0/15, 2/300 |
| x = T/2π | 0/15 | 0/300 | 0/15, 0/300 |
| x = T/π | 0/15 | 0/300 | 0/15, 0/300 |
| x = T log T | 0/15 | 0/300 | 0/15, 0/300 |
| x = N_RvM(T) | 0/15 | 0/300 | 0/15, 0/300 |
| k = round(θ_RS/π) | 0/15 | 0/300 | 0/15, 0/300 |

### 1.d Structure de l'opérateur (mesuré)

- Pour toute trajectoire, log A = u₀ + w/T avec w ∈ (0, P] (A_after) ou (−P, 0] (A_before) ; donc (T log A − φ)/π = (T u₀ − φ)/π + w/π, w/π ∈ (0, 2] : le contact ne déplace la coordonnée que de 0 à 2 cellules par rapport au rayon de départ. Le score est gouverné par T·u₀ = T log r₀.

| r₀ | (T log r₀ − T log p_{n+1})/π en cellules : min / médiane / max |
|---|---|
| |ρ|=√(β²+T²) | -224.6 / -102.9 / +10.1 |
| T | -224.6 / -102.9 / +10.1 |
| β | -1429.9 / -761.1 / -8.1 |
| 1 | -1310.4 / -690.5 / -4.9 |
| e | -1137.9 / -588.6 / -0.4 |
| exp(φ) | -1039.6 / -530.7 / +2.0 |
| exp(φ/T) [rayon k=0] | -1309.9 / -690.0 / -4.5 |
| |ρ|² | +18.9 / +484.6 / +861.1 |
| T/2π | -541.6 / -290.1 / -1.3 |
| T/π | -422.1 / -219.5 / +1.9 |
| T log T | +11.4 / +75.6 / +94.2 |
| (T/2π) log(T/2π) [RvM] | -283.9 / -150.7 / -1.4 |
| (T/2π) log(T/2πe) [RvM main term] | -327.7 / -181.0 / -12.2 |
| 2π/T | -2079.1 / -1090.9 / -8.6 |
| |ρ| e^{+φ/T} | -224.1 / -102.4 / +10.6 |
| |ρ| e^{−φ/T} | -225.1 / -103.4 / +9.6 |
| exp(T) | +58.7 / +31906.2 / +92145.0 |
| |1−ρ̄| (=|ρ| à β=1/2, dégénéré) | -224.6 / -102.9 / +10.1 |

## 2. Bande admissible [u_k, u_{k+1}) de log A donnant k_ref (cellule contenant log p_{n+1})

- largeur π/T : Z1 0.2223, Z15 0.0482, Z100 0.0133, Z300 0.0058 ; en rayon relatif (C⁺/C⁻ − 1) : Z1 0.2489, Z300 0.0058
- position relative de log p_{n+1} dans la bande (0 = C⁻, 1 = C⁺) : moyenne 0.492, écart-type 0.292 (uniforme : 0.289), min 0.001, max 0.999
- histogramme 10 classes (attendu uniforme 30 ± 5.2 par classe) : [38, 20, 33, 27, 42, 24, 26, 28, 34, 28]
- χ² d'uniformité (9 ddl) : 13.40 (seuil 5 % : 16.92)

| covariable | Pearson(position, cov) | corrélation circulaire (position période 1 vs cov) | |r| seuil 5 % ≈ 0.113 (n=300) |
|---|---|---|---|
| T | -0.104 | circ–lin 0.089 | |
| φ | -0.087 | circ–lin 0.035 | |
| frac(T/2π) | +0.017 | circ–circ -0.040 | |
| frac(θ_RS(T)/π) | -0.000 | circ–circ +0.038 | |
| frac(N_RvM(T)) | -0.000 | circ–circ +0.038 | |
| frac(θ_RS/π + 1) [N lissé sans S(T)] | -0.000 | circ–circ +0.038 | |
| n (rang) | -0.100 | circ–lin 0.091 | |

- autocorrélation de la position (décalage 1 le long de n) : -0.017

## 3. Enfilage des 300 bandes par une fonction de T seule

- faisabilité monotone croissante (max courant des bords inférieurs < bord supérieur, T croissant) : violations 0/300 → FAISABLE (une fonction croissante par morceaux de T traverse les 300 bandes : log p_{n+1} est croissante en n, n croissante en T ; c'est le trivial)
- faisabilité monotone décroissante : violations 299/300 → INFAISABLE
- nombre maximal de bandes traversables par une suite croissante (programmation dynamique exacte) : 300/300
- recouvrement U_n − L_{n+1} entre bandes consécutives : min -0.3766, médiane +0.0018, max +0.0395 ; bandes consécutives disjointes (gap<0) : 115/299 ; bandes consécutives se recouvrant : 184/299

### 3.a Ajustements lisses par moindres carrés aux centres des bandes (d paramètres) — nombre de bandes traversées

| base | d | hits/300 (MC aux centres) | RMS résidu (largeurs de bande) | max résidu (largeurs) | faisabilité LP (toutes bandes) | hits/300 (max-marge LP) | marge min (largeurs) |
|---|---|---|---|---|---|---|---|
| polynôme en T | 2 | 3/300 | 32.87 | 88.91 | NON | 2/300 | -26.433 |
| polynôme en T | 3 | 6/300 | 16.24 | 52.99 | NON | 5/300 | -13.664 |
| polynôme en T | 5 | 20/300 | 5.21 | 20.40 | NON | 22/300 | -4.275 |
| polynôme en T | 8 | 99/300 | 1.13 | 3.95 | NON | 97/300 | -1.917 |
| polynôme en T | 12 | 140/300 | 0.78 | 2.56 | NON | 65/300 | -1.712 |
| polynôme en log T | 2 | 17/300 | 5.74 | 13.62 | NON | 23/300 | -5.024 |
| polynôme en log T | 3 | 120/300 | 0.91 | 2.75 | NON | 109/300 | -2.072 |
| polynôme en log T | 5 | 127/300 | 0.96 | 3.36 | NON | 110/300 | -2.066 |
| polynôme en log T | 8 | 138/300 | 0.82 | 2.93 | NON | 105/300 | -2.057 |
| polynôme en log T | 12 | 140/300 | 0.78 | 2.65 | NON | 88/300 | -1.952 |
| spline linéaire en T | 2 | 3/300 | 32.87 | 88.91 | NON | 2/300 | -26.433 |
| spline linéaire en T | 3 | 3/300 | 11.50 | 24.39 | NON | 9/300 | -14.870 |
| spline linéaire en T | 5 | 67/300 | 3.48 | 11.42 | NON | 26/300 | -7.293 |
| spline linéaire en T | 8 | 110/300 | 1.42 | 5.75 | NON | 36/300 | -3.400 |
| spline linéaire en T | 12 | 136/300 | 0.84 | 2.63 | NON | 74/300 | -1.715 |
| spline linéaire en log T | 2 | 17/300 | 5.74 | 13.62 | NON | 23/300 | -5.024 |
| spline linéaire en log T | 3 | 45/300 | 2.63 | 6.48 | NON | 30/300 | -3.409 |
| spline linéaire en log T | 5 | 117/300 | 0.96 | 3.10 | NON | 99/300 | -2.374 |
| spline linéaire en log T | 8 | 144/300 | 0.82 | 3.02 | NON | 86/300 | -2.096 |
| spline linéaire en log T | 12 | 136/300 | 0.82 | 2.79 | NON | 98/300 | -2.096 |

### 3.b Nombre minimal de paramètres pour qu'une spline linéaire en T traverse les 300 bandes (LP)

- spline linéaire en T : première valeur de d faisable = None (bornes explorées 2..300)
- polynôme de Tchebychev en T : première valeur de d faisable = 270 (2..300 ; conditionnement dégradé au-delà de d≈60, résultat indicatif)
- spline linéaire en log T : première valeur de d faisable = None

### 3.c Fonctions lisses naturelles de T seule (sans premier) : bandes traversées

| fonction | hits/300 | RMS écart au centre (largeurs) | max (largeurs) |
|---|---|---|---|
| log(n log n), n = N_RvM(T) (lissé) | 0/300 | 16.70 | 27.07 |
| log Cipolla(round(N_RvM(T))+1) | 3/300 | 5.16 | 11.78 |
| log Cipolla(n+1) (rang exact n, sans premier) | 4/300 | 4.69 | 13.85 |
| log p_{n+1} (contrôle, avec premier) | 300/300 | 0.29 | 0.50 |

## 4. Constats (mesurés)
- 11664 définitions de trajectoire évaluées (18 r₀ × 9 θ₀ × 2 sens × 2 périodes × 3 cibles × 2 contacts × 3 conventions δ) ; meilleur : 3/300 et 3/15 ; aucune n'atteint 15/15 ni 300/300.
- Toute trajectoire de ce type ne déplace la coordonnée que de 0 à 2 cellules à partir du rayon de départ r₀ (log A = log r₀ + w/T, 0 < w ≤ P) : la valeur de k est fixée par T log r₀ à ±2 près ; aucun r₀ de la liste n'est à ±2 cellules de p_{n+1} sur les 300 zéros (table 1.d).
- |1−ρ̄| = |ρ| à β = 1/2 sur tous les zéros publiés : le départ « miroir » est indiscernable du départ |ρ| ; rien n'est évalué à β ≠ 1/2.
- Bande admissible : largeur π/T décroissante de 0.2223 à 0.0058 ; position de log p_{n+1} dans la bande : moyenne 0.492, χ² d'uniformité 13.40 ; aucune covariable (T, φ, frac(T/2π), frac(θ_RS/π), frac(N_RvM)) ne dépasse le seuil de corrélation à 5 % (voir table §2).
- Enfilage monotone : faisable (trivial, DP exacte 300/300) ; les bandes consécutives sont disjointes dans 115/299 cas.
- Ajustements lisses (d = 2, 3, 5, 8, 12 paramètres, en T et en log T) : voir table §3.a ; les hits/300 restent limités par la largeur de bande π/T, plus petite que le résidu de tout ajustement à peu de paramètres.
- Contrôles : A = p_{n+1} → 300/300 ; A = 1 → k = −1 (floor) / 0 (k_after), 0/300 ; contrôles E075 reproduits à l'identique.

A_GEOMETRIC_PRIME_FREE_15_15 = NONE_FOUND (11664 définitions, meilleur 3/15)
A_GEOMETRIC_PRIME_FREE_300_300 = NONE_FOUND (meilleur 3/300)
STATUS = VERIFICATION (Odlyzko zeros1, 300 zéros publiés, β = 1/2)
