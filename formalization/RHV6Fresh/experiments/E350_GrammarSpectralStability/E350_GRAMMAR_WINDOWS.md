# E350 — Axe B : grammaire première, classification des fenêtres, recherche de la propriété de stabilité

Producteur : `e350_axisBC_grammar_windows.py` (premiers seuls ; fréquences prises de l'axe A, elles-mêmes extraites des seuls
premiers ; section B5 contrefactuelle séparée et étiquetée). Résultats : `data/e350_axisBC_results.json`,
`data/e350_axisBC_log.md`, figure `figures/e350_BC_grammar_windows.png`.

## B2. Inventaire de la grammaire première (définition, statut, portée, effet spectral, capacité sur β)

| propriété | définition exacte | statut | portée | effet sur le signal spectral (mesuré) | contraint β ? |
|---|---|---|---|---|---|
| écart g_k = p_{k+1} − p_k = 6a + c | magnitude a, classe c ∈ {0,2,4} (premiers > 3) | identité | locale | la projection lit g seulement par la longueur Δu = log(p_{k+1}/p_k) | non (aveugle au régime) |
| état s = p mod 6 ∈ {5 (A), 1 (B)} | résidu | identité (`prime_goodMod6`) | locale | projection de Λ(p)p^{−1/2}δ_p restreinte à chaque transition : parts 0,197 / 0,308 / 0,314 / 0,193 du total à T̂₁, phases ±0,26 : les quatre canaux portent le même pic | non |
| transitions τ55, τ51, τ15, τ11 ⟺ classes 0, 2, 4, 0 | `transitionOf_cls` | théorème | locale | fractions 0,205 / 0,296 / 0,296 / 0,203 ; projections par étiquette de même amplitude (B6) | non (E056 : canal commun aveugle aux étiquettes) |
| alternance : deux changements consécutifs ⟹ r − p = 6(a + a' + 1) | `alternating_two_step_gap` | théorème | locale | aucun (identité sur les bornes) | non |
| verrou de canal |#τ15 − #τ51| ≤ 1 | `ab_ba_channel_lock_abs_le_one` | théorème | toute fenêtre | 3520/3520 fenêtres | non |
| retour d'état ⟺ Σ g ≡ 0 (6) ⟺ #τ15 = #τ51 | `window_return_iff_gap_sum_mod6`, `complete_window_criteria_agree` (E350) | théorème | toute fenêtre | un seul critère de « fenêtre complète » | non |
| pattern (mot de classes), méta-pattern (retour du mot) | mots de longueur 2–3 | définition (KVM8) | locale | cycles de pattern : même marge que les fenêtres arbitraires de même longueur | non |
| planchers p_{n+m} − p_n ≥ 3m, log(1 + 3m/p_n) | `primeAtRank_window_ge_three_mul`, `primeWindow_log_ge` | théorème | fenêtre | fixent une longueur MINIMALE en u, pas la lecture radiale | non |
| canal commun Λ(n) / différentiel Λ(n)χ₃(n) (E048, E052, E056) | transformée exacte des états | théorème (E052/E053) | globale | pics du différentiel à 8,03 ; 11,30 ; 15,67 ; 20,44 (zéros de L(χ₃)), rien à T̂₁ (0,64 contre 41,6 pour le commun) | non : autre fonction L |
| progression d'Abel sur fenêtre, toute suite de hauteurs | `window_abel_all_sameHeight` | théorème | fenêtre | identité, satisfaite à hauteur constante | non |
| positivité Λ ≥ 0 + Chebyshev | `smoothedRemainder_linear_growth` | théorème | globale | borne d'exposant 1 de toute projection (D6) | non (témoin) |
| convolution d'Euler Λ = μ ∗ log | identité | — | globale | aucune borne | non |

Aucune de ces propriétés n'entre dans l'équation de la projection autrement que par la longueur en u de la fenêtre.

## B3. Classification des fenêtres (horizon 20000 écarts, fréquence du mode 1, marge médiane |β̂ − 1/2|)

**Arithmétiques, nombre d'écarts fixé, depuis x = 50** : m = 12 : 0,47 (L_u 0,70) ; 24 : 0,13 (1,18) ; 36 : 0,006 (1,51) ;
64 : 0,005 (2,04) ; 128 : 0,0013 (2,75) ; 256 : 0,0002 (3,50). **Même m ailleurs** : m = 128 depuis 1000 : 0,50 (L_u 0,66) ;
depuis 10000 : 16 (L_u 0,12) ; m = 1024 depuis 10000 : 0,82 (L_u 0,69). Un nombre d'écarts n'est pas une longueur spectrale :
seule la longueur en u compte, et 5000 écarts valent u ≤ 10,8 depuis 2 mais Δu ≈ 0,6 depuis 10⁵.

**Longueur appariée, complètes (retour d'état) contre non-retour** (fenêtres glissantes, fin ajustée au premier retour / premier
non-retour) : L ≈ 0,222 : 1,79 / 1,85 ; 0,445 : 1,08 / 0,88 ; 0,912 : 0,060 / 0,061 ; 1,778 : 0,0009 / 0,0011 ; 2,0 :
0,0046 / 0,0036. Permutation de l'étiquette : p = 0,40 ; 0,34 ; 0,28 (aucune différence).

**Cycles de pattern** (mot de 2 classes répété) : L ≈ 0,445 : 0,84 ; 1,778 : 0,0007 (= longueur).

**Spectrales** (consécutives / glissantes) : un demi-tour 1,96 / 1,93 ; un tour 1,66 / 1,14 ; 4 demi-tours 0,065 / 0,072 ;
8 demi-tours 0,0010 / 0,0011 ; 16 demi-tours 0,0004 / 0,0002 ; battement 1–2 (0,912) 0,047 / 0,059 ; battement 1–3 (0,578)
0,94 / 0,81 ; 2 battements 1–2 (1,825) 0,0010 / 0,0004 ; 4 battements 0,0003.

**Hybrides** : contact à contact (un demi-tour, bornes = premiers aux contacts) 1,60 ; 8 contacts 0,0012 ; 8 contacts ET
retour d'état 0,0015 ; 8 contacts non-retour 0,0012 ; équilibre ∫g du ≈ 0 (L ≥ 0,445, L_u médian 1,14) 0,051 ; commun des
battements 1–2 et 1–3 (1,825) 0,0010 / 0,0004.

**Réponse à la question prioritaire** : non. Aucune fenêtre grammaticalement complète n'isole mieux la croissance radiale qu'une
fenêtre arbitraire de même longueur en u. Les seules fenêtres qui gagnent à longueur égale sont SPECTRALES : la fenêtre de
longueur égale à une période de battement 1–2 (annulation exacte de l'interférence du mode 2, théorème
`beat_window_interference_vanishes`) et les fenêtres de plusieurs demi-tours. Risque de sélection a posteriori : nul pour les
familles grammaticales (permutation non significative) ; les gains spectraux sont prédits par une identité, non sélectionnés.

## B4. Loi exacte de compensation sur les fenêtres

m = 64 écarts, 312 fenêtres : var D(W) = 0,266 ; var Σ des cinq modes extraits = 0,174 ; var complément = 0,099 ;
R²(D ~ comptes de transitions + magnitude) = 0,003 ; R²(D ~ cinq modes) = 0,63 ; R²(complément ~ grammaire) = 0,008 ;
télescopage Σ_W D(W) = R(fin) − R(début) à 4·10⁻¹⁶ (identité). Sommes signées sur fenêtres de retour / non-retour : aucune
compensation propre aux cycles. Aucune identité ni inégalité reliant D(W) aux transitions, aux contacts ou à la succession
canonique n'apparaît au-delà de la formule explicite (D(W) = Σ_ρ d_ρ(W), vraie pour toute position radiale).

## B5. Stabilité sous perturbation radiale (canal contrefactuel séparé, jamais réinjecté)

Canal R − c₁(T̂₁, 1/2) + c₁(T̂₁, 1/2 + δ) et paire miroir (1/2 ± δ, deux signaux) :

| δ | β̂_env zêta | contrefactuel | paire miroir | décalage de β̂ sur fenêtres L = 1 (retour / non-retour) | log λ des contacts |
|---|---|---|---|---|---|
| 0,02 | 0,4996 | 0,5197 | 0,5030 | +0,013 / +0,023 | −1,0·10⁻⁴ |
| 0,05 | 0,4996 | 0,5497 | 0,5190 | +0,034 / +0,057 | −2,5·10⁻⁴ |
| 0,10 | 0,4996 | 0,5998 | 0,5665 | +0,074 / +0,114 | −5,0·10⁻⁴ |

Le signal individuel change (RMS 2·10⁻⁴ à 10⁻³), le bilan collectif D(W) change du même montant, les fenêtres équilibrées et
non équilibrées lisent le même décalage, les contacts ne bougent que de 10⁻⁴, les marges de succession (rang seul) ne bougent
pas, l'erreur de reconstruction avec les vrais modes croît du montant de la perturbation. La paire miroir est lue comme UN
signal d'exposant intermédiaire (enveloppe cosh) : à cet horizon aucune propriété de fenêtre grammaticale ne distingue une
contribution ON d'une paire OFF ; seule la courbure de log|P_T| sur l'horizon (cosh contre exponentielle) le pourrait, et elle
exige la comparaison d'enveloppe sur tout l'horizon. Pourquoi : les classes mod 6 ne figurent pas dans P_T ; le test plus fort
est la courbure de l'enveloppe, qui est une lecture globale, pas une propriété d'écart.

## B6. Grandeurs conservées candidates (fenêtres d'un tour consécutives, σ(ΔI)/|⟨I⟩|)

bilan signé D : 24 ; énergie quadratique de g : 0,72 ; covariance transition–phase : 23 (moyenne nulle) ; flux spectral
log|P| : 0,11 (c'est l'enveloppe : sa conservation ⟺ β = 1/2, D7) ; log-enveloppe RMS : 0,085 ; projections par étiquette τ :
0,6–1,0. Aucune n'est conservée. Positivité de Λ : exposant 1 seulement. Convolution d'Euler, caractères de Dirichlet : le canal
différentiel χ₃ ne porte pas T̂₁ (pics aux zéros de L(χ₃)) : indépendance de canaux, pas une contrainte.

## Conclusion de l'axe B

Des trois explications possibles (B1) : la première est établie (amélioration purement analytique, fuite spectrale en 1/L),
la deuxième est réfutée à longueur appariée (aucune fenêtre grammaticale n'ajoute de contrainte), la troisième n'est ni
établie ni réfutée : aucun candidat testé n'est une loi collective indépendante, et la seule forme qui contraindrait la
croissance radiale (borne du complément sur l'horizon d'exposant < 1) n'a pas de démonstration dans le dépôt. Ce résultat
négatif porte sur les tests exécutés, pas sur l'existence d'une loi.
