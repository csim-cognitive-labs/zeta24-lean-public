# E153 — audit Landau, canal réel, Li → J/π

Premiers ≤ 1e+07, 300 hauteurs d'Odlyzko, δ = 0.1. Script : `e153_landau_audit_real_channel_li.py`.

Route compilée : Λ → reste lissé de ψ → θ → β → D. Li n'y figure pas ; il est lu séparément au panneau C.

## A. Canal réel : premiers seuls contre 300 couples conjugués (cosinus réels)

| monde | max\|A\|/x^{θ_w} | max\|A − Σ₃₀₀\|/x^{θ_w} | queue Σ_{n>300} 2a_n (borne) | rapport écart/queue |
|---|---|---|---|---|
| ζ | 2.2749e-02 | 4.145e-04 | 2.618e-03 | 0.16 |
| W_0.1 | 2.8711e-02 | 6.711e-04 | 5.237e-03 | 0.13 |

Le reste lissé, calculé avec les seuls premiers, coïncide avec la somme réelle des 300 couples à la queue près (rapport ≤ 1) : la forme réelle −2a·x^β·cos(T log x − φ) est le canal exact, dans les deux mondes.

## B. Audit Landau : ce que Λ ≥ 0 donne après soustraction du fond

* Positivité : (A + fond)/x = somme lissée/x ∈ [0.3376, 0.5000] ≥ 0 ; le plancher qu'elle donne est A ≥ −fond ≈ −x/2 (exposant 1, compilé : `smoothedRemainder_linear_growth`).
* Après soustraction : A change de signe 96 fois sur la grille ; min A/√x = -0.0227, max A/√x = +0.0187. Le reste n'a plus de signe : la positivité de Λ n'y passe pas.
* Écart réel au plancher : max|A|/x = 5.18e-03 à x ≥ 10³ : 4.18e-04 contre 1/2 pour le plancher.

Enveloppes par décade, A/x^{1/2} (côté haut, côté bas) :

| décade | ζ : sup | ζ : −inf | W : sup | W : −inf |
|---|---|---|---|---|
| 10^1–10^2 | 0.0167 | 0.0183 | 0.0355 | 0.0381 |
| 10^2–10^3 | 0.0183 | 0.0199 | 0.0418 | 0.0442 |
| 10^3–10^4 | 0.0180 | 0.0166 | 0.0481 | 0.0451 |
| 10^4–10^5 | 0.0166 | 0.0162 | 0.0537 | 0.0534 |
| 10^5–10^6 | 0.0175 | 0.0227 | 0.0713 | 0.0872 |
| 10^6–10^7 | 0.0187 | 0.0177 | 0.0924 | 0.0891 |

Exposant mesuré (pente des maxima par décade, 10²–10⁷) : ζ 0.5071 ; W_0.1 0.5860.

Balayage des mondes témoins : mêmes premiers, poids positifs ≥ 2Λ(n) (`shiftedWorld_weight_ge`), F(σ) ≠ 0 sur l'axe réel ]1/2, 1[ hors pôles (hypothèse du théorème de Landau satisfaite), exposant mesuré :

| δ | min poids/Λ | min \|ζ(σ ∓ δ)\|, σ ∈ ]1/2,1[ (> 0 : aucun zéro réel) | exposant mesuré | 1/2 + δ |
|---|---|---|---|---|
| 0.0 | 1.0000 | 1.500 | 0.5071 | 0.50 |
| 0.05 | 2.0012 | 1.316 | 0.5321 | 0.55 |
| 0.1 | 2.0048 | 1.163 | 0.5860 | 0.60 |
| 0.2 | 2.0192 | 0.925 | 0.7003 | 0.70 |
| 0.3 | 2.0434 | 0.749 | 0.8057 | 0.80 |
| 0.4 | 2.0774 | 0.615 | 0.9073 | 0.90 |

(δ = 0 : ζ elle-même, poids Λ ; le monde δ = 0 de la famille est ζ², poids 2Λ.)

Lecture : à poids positifs, mêmes premiers, axe réel sans zéro, l'exposant parcourt [1/2, 1[ avec δ. Ni la positivité ni l'hypothèse de Landau ne sélectionnent 1/2 ; le théorème de Landau convertit une borne d'un seul côté en bande (classique, non compilé), il ne fournit pas l'exposant. Ce qui sépare : la taille exacte du poids, poids/Λ = 2 ⟺ δ = 0 (`shiftedWorld_weight_eq_iff`).

## C. Li → J/π → reste de comptage (lecture macroscopique, hors route compilée)

J(x) = Σ_k π(x^{1/k})/k ; R = fonction de Riemann ; unité u(x) = √x/log x. Monde témoin : J_W(x) = Σ_{p^k ≤ x} (p^{kδ} + p^{−kδ})/k, fond Li(x^{1+δ}) + Li(x^{1−δ}).

| x | π − Li | (π − Li)/u | (J − Li)/u | (π − R)/u | (J − Li)/Li | W : (J_W − fond)/u | W : relatif |
|---|---|---|---|---|---|---|---|
| 10^3 | -9.5 | -2.084 | -0.184 | -0.063 | -4.7e-03 | -0.38 | -4.2e-03 |
| 10^4 | -17.1 | -1.573 | +0.093 | +0.196 | +8.1e-04 | +0.33 | +1.1e-03 |
| 10^5 | -37.8 | -1.375 | +0.146 | +0.168 | +4.2e-04 | +0.54 | +4.8e-04 |
| 10^6 | -129.5 | -1.789 | -0.420 | -0.406 | -3.9e-04 | -1.76 | -4.2e-04 |
| 10^7 | -339.4 | -1.730 | -0.464 | -0.451 | -1.4e-04 | -2.41 | -1.5e-04 |

Lecture : en relatif, le fond Li capte tout dans les deux mondes (10⁻⁴ et moins). Rapporté à √x/log x, le reste de comptage de ζ reste borné (π − Li porte le biais −½ Li(√x) que J retire ; R le retire aussi) ; celui du témoin est plusieurs fois plus grand à 10⁶–10⁷ ; son enveloppe x^δ n'est pas fixée par cinq points oscillants (elle l'est au panneau B sur le reste lissé). Le fond donne l'échelle ; le raffinement à l'échelle √x/log x est la même question d'exposant que le reste lissé, avec des facteurs logarithmiques en plus (non lissé).

## Verdict

* Canal réel exact : le reste lissé lu sur les premiers est la somme des cosinus réels −2a·x^β·cos(T log x − φ) à la queue près, dans ζ et dans W_δ.
* Audit Landau : Λ ≥ 0 donne l'exposant 1 et rien de plus (compilé). La soustraction du fond retire le signe. Les mondes témoins ont la positivité, l'axe réel sans zéro et des exposants 1/2 + δ couvrant [1/2, 1[ : aucune propriété de signe ne peut porter θ* = 1/2. Seule la taille exacte du poids sépare.
* Li : lecture macroscopique ; le raffinement est la même question d'exposant.

Durée : 6 s.
