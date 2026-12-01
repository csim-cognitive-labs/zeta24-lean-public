# E310 — Courbe des écarts (« PrimeMusic »), premier zéro retrouvé, stabilité de l'amplitude, amplitude d'un zéro sous un demi (2026-10-15)

Demande de l'auteur : « expérience reprenant le graphique d'E219 avec la courbe des écarts (PrimeMusic.png), replacée sur
li(x) ; nous avons retrouvé le premier zéro (14,xxx) et son amplitude : 1/2 ; dérive un script ; prouve que l'amplitude de cette
courbe reste stable, cela exclura le OFF ; établis l'amplitude d'un zéro < 1/2 ». Le fichier PrimeMusic.png n'est pas dans le
dépôt : la courbe des écarts est reconstruite par le script (`g_n = p_{n+1} − p_n`, écart attendu par li : `log p_n`, déficit
`π − li` aux premiers).

Script : `e310_prime_music_amplitude.py` (20 s, premiers ≤ 1e8). Sorties : `e310_output.md`, `e310_metrics.json`,
`e310_amplitude_profile.csv`, `e310_off_amplitude.csv`, `e310_prime_music.csv`, figure `e310_prime_music.png`.

## Protocole (déclaré avant exécution)

- Canal : celui qui est démontré en Lean, `R(x) = Σ_{n<x} Λ(n)(1 − n/x) − x/2 + log 2π` (`smoothedRemainder`). Aucune hauteur,
  aucune partie réelle connue n'entre avant le contrôle final ; aucune échelle n'est imposée.
- Détection : pic principal du spectre `|∫ R(e^u) w(u) e^{−iTu} du|`, `T ∈ [5, 40]`.
- Profil d'amplitude : projection locale `c(u₀)` du signal sur `e^{iT̂₁u}` avec une fenêtre de Hann de longueur 4 en `u = log x`.
  Pour un mode `A x^β cos(T₁ log x − φ)`, `|c(u₀)| = K(β) e^{β u₀}` exactement, `K` indépendant de `u₀` : la pente de
  `log|c(u₀)|` EST l'exposant d'amplitude du mode, lue sans rien imposer.
- Stabilité : pente globale et pentes locales par décade ; erreur type par jackknife sur les décades.
- Amplitude d'un zéro sous un demi : exposant `1/2 − d`, rapport sur l'horizon `e^{−dΔu}` (compilé : `pairAmplitude_eq`,
  `2x^{β−1/2}/‖ρ‖`, strictement décroissante pour `β < 1/2`, hypothèse `hDecr` du théorème ouvert). Exclusion numérique :
  `d ≥ d_excl := 1/2 − (b − 3σ_b)`.
- Contrôles : (a) signal synthétique des 300 zéros publiés, même pipeline ; (b) monde témoin `ζ(s−δ)ζ(s+δ)`, poids
  `Λ(n)(n^δ + n^{−δ})`, fond des pôles `1 ± δ`, `δ = 0,1`.

## Résultats (7 PASS, 0 FAIL)

| Mesure | Valeur |
|---|---|
| Premier zéro retrouvé depuis les seuls premiers | `T̂₁ = 14,1348` (contrôle 14,1347) |
| Exposant d'amplitude lu, 151 fenêtres, `x₀ ∈ [7·10³, 1,3·10⁷]` | `b = 0,5000 ± 0,0001` |
| Pentes locales par décade | 0,500 ; 0,500 ; 0,500 ; 0,491 (dernière décade tronquée) |
| Même lecture sur le canal brut de PrimeMusic, `ψ(x) − x` | `b = 0,5000 ± 0,0001` (0,501 ; 0,499 ; 0,501 ; 0,486) ; amplitude mesurée / `2x^{1/2}/|ρ₁|` = 0,999 |
| Amplitude mesurée / amplitude d'un mode d'exposant 1/2 avec `2/|ρ₁(ρ₁+1)|` | médiane 1,000 (0,997 … 1,003) |
| Rapport d'amplitude dernière/première fenêtre (`Δu = 7,5`) | 42,42 mesuré ; 42,52 pour l'exposant 1/2 ; ramené : 0,998 |
| Zéro sous un demi, facteur relatif `e^{−dΔu}` | d = 0,005 : ×0,963 ; 0,01 : ×0,928 ; 0,05 : ×0,687 ; 0,1 : ×0,472 |
| Seuil d'exclusion numérique à 3σ sur cet horizon | `d_excl = 0,0004` |
| Contrôle (a), 300 zéros publiés | `b = 0,5000 ± 0,0001` (identique à ζ à 10⁻⁷ : le pipeline a un biais commun de 4·10⁻⁵) |
| Contrôle (b), monde témoin δ = 0,1 | `b = 0,585 ± 0,003` (pentes locales 0,577 → 0,591, vers 1/2 + δ) : une famille hors ligne est lue comme telle |
| E219 repris avec `(β̂₁, T̂₁)` retrouvés au lieu du zéro publié | écart relatif médian de `Δ_{ρ,n}` : 8,6·10⁻⁴ |

Lecture : l'amplitude du signal du premier zéro, lue sur la courbe des premiers seuls, est STABLE (exposant constant
0,5000 sur quatre décades, rapport ramené 0,998) ; un zéro sous un demi aurait une amplitude strictement décroissante
relativement à ce signal (facteur `e^{−dΔu}`), incompatible à 3σ dès `d ≥ 0,0004` sur l'horizon mesuré. Le monde témoin
montre que la méthode lit bien l'exposant et ne l'impose pas.

## Portée exacte

- Mesure sur un horizon fini (`x ≤ 10⁸`) : elle exclut numériquement tout `d ≥ 0,0004` pour le PREMIER zéro ; `d < 0,0004`
  n'est pas exclu par la mesure ; rien n'est dit des zéros au-delà des fréquences lues.
- Pour le premier zéro, `β₁ = 1/2` est DÉMONTRÉ dans Lean (N(15) = 1, `anchor_canonical_one`) : la mesure confirme un théorème.
- Le but Lean `off_signal_amplitude_incompatible` (zéro à la hauteur du zéro SUIVANT, amplitude décroissante) n'est pas touché :
  aucune mesure finie ne ferme un but quantifié sur tous les passages. Aucun Lean modifié ; signature inchangée.

## Réponse au texte collé (chat avec une autre IA)

1. « E307 : T ≈ 14,1284, β ≈ 0,5038 » : E307 n'existe pas dans le dépôt ; les valeurs sont celles d'E308 (ajustements A/B/C
   à plusieurs horizons : 0,4976 … 0,5284 selon le mode et l'horizon, l'exposant 1/2 imposé ne dégradant jamais la prédiction).
   La lecture du texte est juste : ce sont des erreurs d'estimation d'un ajustement de modes couplés, pas des positions. E310
   remplace l'ajustement par une projection locale dont la pente est exactement l'exposant : `0,5000 ± 0,0001`.
2. « E305 établit que les zéros ont une place fixe » : exact, déjà consigné (audit §84, `prime_gap_contributions_determine_point`).
3. « Compensation individuelle exclue (E305) ; compensation collective : vérifier qu'un théorème sur les sommes est compilé » :
   il l'est. `cpow_series_fibre_sum_zero` (Mellin, prolongement, lecture du pôle) et `SpectralRepresentation` : dans toute
   représentation du reste, chaque vrai zéro figure avec son exposant, sa fréquence et sa multiplicité (`recovers_member`),
   aucun intrus n'a de poids (`no_intruder`), le poids d'un membre authentique est rigide (`authentic_weight_rigid`) ; deux
   familles de sommes égales sur tout `x > 1` ont les mêmes membres et les mêmes poids. Conditions exactes : points injectifs,
   `Re ≤ 1`, famille localement finie, poids absolument sommables, égalité pour tout `x > 1`. Ajouté à la part acquise du lock.
   Ce que cette unicité ne dit pas : elle fixe la famille à partir du reste, elle ne dit pas où est la famille (le monde témoin
   a une famille unique, toute hors ligne) ; c'est exactement ce que le lock laisse en reste.
