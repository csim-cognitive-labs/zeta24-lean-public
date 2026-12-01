# E112 — quantum de phase par événement : ΔΘ_n = T·log(p_{n+1}/p_n) a-t-elle une borne inférieure positive ? (Odlyzko zeros1, 300 hauteurs publiées ; supplément de tendance sur 5000)

Objet : ΔΘ_j = T_j·log(p_j/p_{j−1}) = π·TowerPrimeGapSpan (compilé, `phase_increment_eq_pi_span`), mouvement analytique continu de l'événement ON de rang j. Théorème : ΔΘ_j > 0 toujours. Question : existe-t-il c > 0 avec ΔΘ_j ≥ c pour tout j ?

## A. La progression de phase des 300 événements ON réels

- ΔΘ_j > 0 : 300/300 (théorème, contrôle)
- min ΔΘ_j : 0.5508 rad (rang 296, arête 1949→1951, T = 537.070) ; max ΔΘ_j : 13.7516 rad (rang 4)
- ΔΘ_j < π (moins d'un anneau, cohérent E111) : 191/300 ; ΔΘ_j < π/2 : 83/300 ; ΔΘ_j < 1 : 39/300

| bloc | min ΔΘ | moyenne ΔΘ | max ΔΘ | min sur arêtes g=2 | moyenne T·g/p (modèle) |
|---|---|---|---|---|---|
| Z1..Z50 | 1.2379 | 5.1947 | 13.7516 | 1.2379 | 5.6096 |
| Z51..Z100 | 0.8888 | 3.1940 | 7.9077 | 0.8888 | 3.2302 |
| Z101..Z150 | 0.7354 | 2.6165 | 5.3485 | 0.7354 | 2.6321 |
| Z151..Z200 | 0.6623 | 2.4125 | 7.3311 | 0.6623 | 2.4239 |
| Z201..Z250 | 0.6038 | 2.2686 | 10.6781 | 0.6038 | 2.2782 |
| Z251..Z300 | 0.5508 | 2.2531 | 6.9911 | 0.5508 | 2.2606 |

Lecture : le minimum ET la moyenne par bloc DÉCROISSENT avec le rang. Le mouvement analytique par événement n'est pas borné inférieurement par une constante visible : il s'affaiblit. Heuristique (citée, non prouvée, hors code) : T_n ~ 2πn/log n (Riemann–von Mangoldt) et log(p_{n+1}/p_n) ~ g_n/(n log n) (PNT), donc ΔΘ_n ~ 2π·g_n/log²n → 0, même en moyenne (g_n ~ log n).

## B. Test de quantum : le minimum du premier bloc est-il respecté par les blocs suivants ?

- c := min ΔΘ sur Z1..Z50 = 1.2379 rad
- Z51..Z100 : ΔΘ_j < c dans 9/50 événements ON
- Z101..Z150 : ΔΘ_j < c dans 9/50 événements ON
- Z151..Z200 : ΔΘ_j < c dans 7/50 événements ON
- Z201..Z250 : ΔΘ_j < c dans 17/50 événements ON
- Z251..Z300 : ΔΘ_j < c dans 17/50 événements ON
- total Z51..Z300 : 59/250 événements ON sous le quantum du premier bloc

Lecture : tout c > 0 calibré sur les premiers événements ON est violé par des événements ON ultérieurs. « L'événement zéro exige ΔΘ ≥ c » exclurait donc des zéros SUR LA LIGNE ; ce n'est pas une loi ON.

## C. Supplément de tendance : 5000 hauteurs publiées (même convention)

| bloc | min ΔΘ | moyenne ΔΘ | ΔΘ < 1 | ΔΘ < 0,5 | min sur g=2 | 2π·moy(g)/log²(n_milieu) (heuristique) |
|---|---|---|---|---|---|---|
| 1..500 | 0.4544 | 2.5783 | 97/500 | 22/500 | 0.4544 | 1.4752 |
| 501..1000 | 0.3589 | 1.7265 | 149/500 | 78/500 | 0.3589 | 1.2462 |
| 1001..1500 | 0.3154 | 1.5525 | 191/500 | 69/500 | 0.3154 | 1.1472 |
| 1501..2000 | 0.2892 | 1.4541 | 250/500 | 59/500 | 0.2892 | 1.0871 |
| 2001..2500 | 0.2715 | 1.3842 | 231/500 | 76/500 | 0.2715 | 1.0441 |
| 2501..3000 | 0.2575 | 1.3512 | 224/500 | 58/500 | 0.2575 | 1.0247 |
| 3001..3500 | 0.2468 | 1.2979 | 253/500 | 93/500 | 0.2468 | 0.9905 |
| 3501..4000 | 0.2383 | 1.2655 | 260/500 | 122/500 | 0.2383 | 0.9686 |
| 4001..4500 | 0.2313 | 1.2263 | 270/500 | 116/500 | 0.2313 | 0.9419 |
| 4501..5000 | 0.2242 | 1.2639 | 248/500 | 116/500 | 0.2242 | 0.9742 |

- min global sur 5000 : 0.2242 rad (rang 4986) ; nombre d'événements ON avec ΔΘ < min(Z1..Z300) = 0.5508 : 942/5000

## D. Le quantum, s'il existait, discrimine-t-il la paire miroir OFF (même T, deux arêtes consécutives) ?

Paire consécutive : z (hauteur T_j) réalise p_{j−1}→p_j ; z* (MÊME T_j, β-aveugle par théorème) réalise p_j→p_{j+1}. Quantum c := min ΔΘ ON sur les 300 (le plus exigeant compatible avec la ligne).
- z ET z* satisfont ΔΘ ≥ c* = 0.5508 à la même hauteur : 299/300
- ΔΘ(z*) < ΔΘ(z) (second événement moins de mouvement que le premier, même T) : 157/300 ; > : 143/300 ; = : 0/300 — c'est le signe de g_{j+1} − g_j, rien d'autre
- T minimal qui satisferait les DEUX quanta : max(c*/log(p_j/p_{j−1}), c*/log(p_{j+1}/p_j)) ≤ T_j dans 299/300

Lecture : une borne inférieure uniforme ΔΘ ≥ c est une condition sur T·log(ratio) SEUL ; à T donné, elle est satisfaite par les deux membres dès que T ≥ c/log(ratio) (pure inégalité réelle, `quantum_pair_satisfiable_at_same_height`). Elle force T ≥ c/log(p_{n+1}/p_n) → ∞ EN MOYENNE, jamais T_E < T_L sur un passage : la croissance stricte par événement (`PHeightProgression` ⟺ RH) n'en découle pas.

## E. Verdict

RÉFUTÉ : « l'événement zéro exige une progression de phase ≥ c > 0 structurelle » — le minimum ON décroît par bloc (1.238, 0.889, 0.735, 0.662, 0.604, 0.551 sur 300 ; 0.359, 0.289, 0.257, 0.238, 0.224 par millier sur 5000), tout quantum calibré sur un préfixe est violé ensuite par des zéros ON ; tendance ~2π·g_n/log²n → 0 (heuristique citée).
BORNÉ : ΔΘ_n > 0 toujours (théorème) ; ΔΘ_n < T·log 2 (Bertrand, à compiler) ; le quantum, même admis, est β-aveugle et satisfait par les deux membres miroir à la même hauteur (D).
NON DÉMONTRÉ (inchangé) : « progression continue > 0 ⟹ T progresse ».
SÉLECTIONS : Terminal/MirrorFrequency.lean (`phase_increment_eq_pi_span`), base TowerPrimeGapSpan.lean, E085/E111 (cités, non rejoués). RH_FOUND=FALSE.
