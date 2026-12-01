# E163 — canal antisymétrique d'une paire miroir et côté arithmétique

## 1. Trajectoire d'une Tour, ramenée à √x (T = T_1, u = log x ∈ [0, 6])

| membre | rayon(u=0)·|ρ| | rayon(u=6)·|ρ| | rapport | prédit e^{6d} | vitesse angulaire mesurée | T |
|---|---|---|---|---|---|---|
| ON 1/2 + iT_1 | 1.000000 | 1.000000 | 1.000000 | 1.000000 | 14.134725 | 14.134725 |
| OFF+ 0,6 + iT_1 | 1.000000 | 1.822119 | 1.822119 | 1.822119 | 14.134725 | 14.134725 |
| OFF− 0,4 + iT_1 | 1.000000 | 0.548812 | 0.548812 | 0.548812 | 14.134725 | 14.134725 |

Canal antisymétrique de la paire OFF (Tour+ − Tour−) : |A|·|ρ| à u = 0 : 1.4144e-02, à u = 6 : 1.2731 ; nul en ligne par construction ; change de signe par échange.

## 2. Expression originale − expression miroir, Σ_S H(σ) − Σ_S H(σ*), sur 5000 hauteurs (et conjuguées)

| poids H | monde | Σ H(σ) | |Σ H(σ) − Σ H(σ*)| | |Σ sgn(β−1/2)·H(σ)| (canal orienté) |
|---|---|---|---|---|
| 1/s | ζ | +2.286887e-02+0.0e+00i | 0.0e+00 | 0.0000e+00 |
| 1/s | W_0,1 | +4.573552e-02+0.0e+00i | 0.0e+00 | 9.1400e-03 |
| 1/s | W_0,4 | +4.570221e-02+0.0e+00i | 0.0e+00 | 3.6551e-02 |
| 1/(1−s) | ζ | +2.286887e-02+0.0e+00i | 0.0e+00 | 0.0000e+00 |
| 1/(1−s) | W_0,1 | +4.573552e-02+0.0e+00i | 0.0e+00 | 9.1400e-03 |
| 1/(1−s) | W_0,4 | +4.570221e-02+0.0e+00i | 0.0e+00 | 3.6551e-02 |
| x^{s−1/2}/s, x = 100,5 | ζ | +4.629511e-01+0.0e+00i | 0.0e+00 | 0.0000e+00 |
| x^{s−1/2}/s, x = 100,5 | W_0,1 | +1.024640e+00+0.0e+00i | 0.0e+00 | 4.3889e-01 |
| x^{s−1/2}/s, x = 100,5 | W_0,4 | +2.963349e+00+0.0e+00i | 0.0e+00 | 2.8151e+00 |
| x^{s−1/2}/(s(s+1)), x = 10⁴+0,5 | ζ | -1.063196e-03+0.0e+00i | 0.0e+00 | 0.0000e+00 |
| x^{s−1/2}/(s(s+1)), x = 10⁴+0,5 | W_0,1 | -3.502374e-03+0.0e+00i | 0.0e+00 | 2.8101e-03 |
| x^{s−1/2}/(s(s+1)), x = 10⁴+0,5 | W_0,4 | -7.297894e-02+0.0e+00i | 0.0e+00 | 7.2965e-02 |
| e^{(s−1/2)²/100}/s² | ζ | -1.413313e-03+0.0e+00i | 0.0e+00 | 0.0000e+00 |
| e^{(s−1/2)²/100}/s² | W_0,1 | -2.824179e-03+0.0e+00i | 0.0e+00 | 9.7964e-06 |
| e^{(s−1/2)²/100}/s² | W_0,4 | -2.787539e-03+0.0e+00i | 0.0e+00 | 3.8955e-05 |

Le canal orienté Σ sgn(β − 1/2)·H(σ) est un poids non holomorphe (signe de la profondeur) : aucune expression
du côté arithmétique de ζ ne le produit (compilé : un poids holomorphe impair par la réflexion est nul). Dans W_δ,
il a un correspondant arithmétique, parce que W_δ se factorise en deux produits d'Euler : membres + = zéros de
ζ(s−δ) (poids Λ(n)n^δ), membres − = zéros de ζ(s+δ) (poids Λ(n)n^{−δ}). Contrôle, H = x^{s−1/2}/s :

| δ | x | canal orienté, zéros (5000) | même canal, côté premier (deux produits d'Euler) | écart |
|---|---|---|---|---|
| 0.1 | 100.5 | +0.4389 | +0.4366 | 0.0023 |
| 0.1 | 10000.5 | -0.2968 | -0.3114 | 0.0146 |
| 0.4 | 100.5 | +2.8151 | +2.8002 | 0.0149 |
| 0.4 | 10000.5 | -5.5797 | -5.8545 | 0.2749 |

Écart = troncature à 5000 zéros (il croît comme x^δ, monde W_0,4 à x = 10⁴ : 5 %).

Dans W_δ le canal orienté est donc lu par l'arithmétique (deux histoires premières distinctes), et tous ses membres
sont hors ligne : disposer du canal ne force pas la fusion ; dans ζ, une seule histoire, aucun canal orienté, et
l'absence ne force pas la fusion non plus (compilé : toute paire hors ligne a un canal collectif nul).

## 3. Différence originale − boucle, côté premier, dans ζ (tous les membres en ligne)

Originale F(x) = (x − ψ(x))/√x ; boucle G(x) = √x·(Σ_{n≤x} Λ(n)/n − log x + γ). Côté zéros, F − G = Σ_ρ x^{ρ−1/2}
(1/ρ − 1/(1−ρ)) aux termes triviaux près ; poids sur un membre en ligne : −2iT/(1/4 + T²) ≠ 0.

| x | F premier | G premier | F − G premier | F − G zéros (5000) | écart |
|---|---|---|---|---|---|
| 30.5 | +0.3664 | -0.0448 | +0.4112 | +0.4075 | 0.0037 |
| 100.5 | +0.6439 | -0.4744 | +1.1182 | +1.1230 | 0.0048 |
| 1000.5 | +0.1207 | -0.0724 | +0.1931 | +0.1995 | 0.0064 |
| 10000.5 | -0.1290 | +0.1465 | -0.2754 | -0.2616 | 0.0138 |
| 99000.5 | -0.1585 | +0.1685 | -0.3270 | -0.3123 | 0.0147 |

La différence est non nulle dans un monde dont tous les membres sont en ligne : elle lit les membres en ligne avec le
poids 1/ρ − 1/(1−ρ). Elle n'isole pas le canal antisymétrique, qui y est identiquement nul.

## Verdict

- Le canal antisymétrique existe au niveau des Tours (nul en ligne, orienté hors ligne).
- Le côté arithmétique de ζ (une seule histoire première) n'en porte aucun : originale = miroir pour tout poids (défaut ≤ 1e−12, ζ et W_δ) ; la
  différence de deux expressions distinctes est un nouveau poids, non nul sur la ligne.
- L'absence d'observable n'annule pas l'objet (compilé) ; sa présence ne force rien non plus : W_δ porte le canal
  orienté côté premier et a tous ses membres hors ligne. Route close à son premier test logique.

Durée : 0.1 s. Toutes les assertions passent.
