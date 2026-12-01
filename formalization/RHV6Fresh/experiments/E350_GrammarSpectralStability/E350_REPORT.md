# E350 — Extraction spectrale et recherche de la loi arithmétique de stabilité (2026-10-20)

Mission de l'auteur : reprendre E345, E346 et E349 sur deux axes (A : extraction de (T, β) depuis les seuls premiers par
projections sur fenêtres logarithmiques translatées ; B : quelle propriété exacte des écarts premiers imposerait la stabilité
de l'enveloppe), les croiser (C), formaliser (D), auditer E349 (E). Règles respectées : premiers seuls dans la chaîne de
découverte, (T, β) libres, aucune amplitude libre, aucun zéro fabriqué (le contrefactuel B5 est un canal séparé et étiqueté),
aucune normalisation variable, aucune borne ⟺ RH supposée, aucun théorème terminal présenté comme inconditionnel.

Documents : `E350_MATHEMATICS.md`, `E350_SPECTRAL_PROJECTIONS.md`, `E350_GRAMMAR_WINDOWS.md`, `E350_LEAN_AUDIT.md`,
`E350_AXIS_E_AUDIT.md`, `E350_TRACEABILITY.md`. Scripts : `e350_common.py`, `e350_axisA_projections.py`,
`e350_axisBC_grammar_windows.py`, `e350_validator.py` (seul lecteur des zéros publiés), `e350_axisE_audit.py`,
`e350_figures_bc.py`. Données : `data/*.json`, journaux `data/*_log.md`, `data/e350_validation.md` (6 PASS, 0 FAIL, 29
MESURE). Figures : `figures/e350_A_spectral_projections.png`, `figures/e350_A_windows_projections.png`,
`figures/e350_BC_grammar_windows.png`. Lean : `RHV6Fresh/Terminal/SpectralWindowProjection.lean` (21 théorèmes, axiomes
standard), importé par `RHV6Fresh.lean` ; `lake build RHV6Fresh` : une erreur, `DemonstrationChain.lean:854`, inchangée.

## Résultat A (découverte de méthode, mesures)

* **Estimateur** : g(u) = R(e^u) e^{−u/2} sur grille dense, projection P_T(U, L) avec fenêtre de Hann, x ≥ 50 ; T̂ = pic de
  |P_T| ; β̂ = 1/2 + (1/H) log|P_T(U+H)|/|P_T(U)| (identité de translation d'un mode isolé, compilée) ou pente de log|P_T|.
* **Mesuré** : huit fréquences retrouvées depuis les seuls premiers dès 2000 écarts (14,1346 ; 21,0216 ; 25,0106 ; 30,426 ;
  32,938 ; 37,586 ; 40,913 ; 43,330 à 20000 écarts, toutes à moins de 0,006 d'une hauteur publiée, lue seulement à la
  validation) ; β̂ à 20000 écarts : 0,4996 ; 0,5011 ; 0,4993 ; 0,5155 ; 0,4951 ; 0,4994 ; 0,5110 ; 0,4934. E349 n'en retrouvait
  que cinq, à 0,001–0,02 d'un demi, et dégénérait ensuite.
* **Modèle d'erreur** (compilé) : |β̂ − β| ≤ (1/H) log((1+ε)/(1−ε)), ε = erreur relative des projections. Mesuré (validation) :
  l'erreur est portée à plus de 95 % par les autres fréquences (fuite spectrale), le conjugué ne compte qu'aux fenêtres
  courtes rectangulaires, le résidu (queue + numérique) est < 10⁻³ dès L ≥ 1. ε mesuré ≤ 0,012 pour L ≥ 2.
* **Témoin** ζ(s−δ)ζ(s+δ) : lu à 0,566–0,568 (un signal par fréquence à l'exposant moyen de la paire) : détection, sans
  résolution de la paire.
* **Certification** : impossible avec les théorèmes disponibles ; elle exigerait une borne démontrée du complément sur la
  fenêtre d'exposant < 1 ; la seule borne est d'exposant 1 (`normalizedSignal_projection_le_exponent_one`).

## Résultat B (analyse systématique, résultat négatif sur les tests exécutés)

* **Trois critères de « fenêtre complète » coïncident** (compilé) : retour d'état ⟺ Σ écarts ≡ 0 (mod 6) ⟺ #τ15 = #τ51.
* **À longueur appariée en u, aucune famille grammaticale n'améliore la lecture radiale** : retour d'état contre non-retour
  0,0009 / 0,0011 (L ≈ 1,78), 0,060 / 0,061 (L ≈ 0,91), permutations p = 0,28–0,40 ; cycles de pattern, bornes aux contacts,
  équilibre de signe : idem. Les seules fenêtres qui gagnent sont spectrales : période de battement 1–2 (annulation exacte de
  l'interférence du mode 2, théorème `beat_window_interference_vanishes`) et multiples de demi-tours.
* **Un nombre d'écarts n'est pas une longueur spectrale** : 128 écarts depuis x = 50 donnent 0,0013, depuis 10⁴ donnent 16 ;
  « 5000 écarts » ne vaut que par u ≤ 10,8 ; depuis 10⁵, 5000 écarts font Δu ≈ 0,6.
* **Loi de compensation** : D(W) est expliqué à 63 % par cinq modes et à 0,3 % par les transitions ; le complément n'est pas
  corrélé à la grammaire (R² 0,008) ; télescopage exact. Aucune identité nouvelle au-delà de la formule explicite.
* **Perturbation radiale** (contrefactuel séparé) : β̂ lit δ (0,52 / 0,55 / 0,60 pour δ = 0,02 / 0,05 / 0,1) sur les fenêtres
  équilibrées comme sur les autres ; les contacts bougent de 10⁻⁴ ; la paire miroir est lue comme un signal d'exposant
  intermédiaire (0,503 / 0,519 / 0,567) : aucune propriété de fenêtre grammaticale ne distingue ON d'une paire OFF ; le test
  plus fort est la courbure de l'enveloppe sur l'horizon (lecture globale).
* **Grandeurs conservées** : aucune (bilan signé, énergie, covariance transition–phase, flux spectral, log-enveloppe,
  projections par étiquette) ; la seule « conservation » qui vaut est celle de l'enveloppe, qui EST le but (D7).
* **Pourquoi 128 → 5000 améliore β̂** (B1) : explication 1 (analytique : interférence ∝ 1/L, plus trois biais de méthode
  d'E349) établie ; explication 2 (organisation des écarts sur des fenêtres particulières) réfutée à longueur appariée ;
  explication 3 (loi collective indépendante) ni établie ni réfutée : aucun candidat testé ne survit, et la forme qui
  contraindrait la croissance radiale (borne du complément d'exposant < 1 sur l'horizon) n'a pas de démonstration.

## Résultat C (croisement)

Fenêtres d'un tour glissantes (n = 68) : corr(marge, interférence estimée depuis les modes extraits) 0,27 ; R² marge ~
grammaire 0,06 ; R² interférence ~ grammaire 0,03 ; R² ~ phase de battement 0,001. La relation structure grammaticale →
contrôle des interférences n'existe pas ; la relation longueur en u → contrôle des interférences → lecture stable existe et
est analytique. Le passage « lecture stable → β = 1/2 » reste une identification : la convergence de l'estimateur vers la
vraie valeur n'est pas une preuve que cette valeur est un demi.

## Résultat D (Lean)

21 théorèmes compilés, axiomes standard : projections finies, identité de translation et inversion radiale, décomposition
cible + complément, borne de perturbation sous erreur explicite, identités des fenêtres grammaticales, borne d'exposant 1,
annulation au battement, et la caractérisation « projection stable ⟺ β = 1/2 ». Le but `:854` est inchangé : aucune
implication indépendante ne contredit `hFrozen` ; rien n'est rebaptisé en hypothèse.

## Résultat E (audit d'E349)

Huit questions, réponses chiffrées dans `E350_AXIS_E_AUDIT.md` : fréquences et β d'E349 non circulaires ; amélioration par
la longueur en u seulement ; stabilité sur fenêtres disjointes dès L = 2 ; dégénérescence après cinq modes = trois biais de
méthode (quadrature aux événements premiers, fenêtre rectangulaire, borne basse x = 2) ; aucune fenêtre grammaticale ne la
réduit ; décroissance en 1/K = fuite spectrale analytique (même dans le témoin) ; 1000–2000 écarts avec la bonne quadrature
battent 5000 écarts d'E349.

## Bilan séparé

* **Découvertes** : estimateur spectral huit fréquences / β̂ à 10⁻³, explication des biais d'E349, annulation au battement.
* **Identités** : translation, décomposition, télescopage, coïncidence des critères de fenêtre complète, synchronisation.
* **Mesures** : toutes les valeurs ci-dessus (finies, non certifiées).
* **Théorèmes** : 21, module `SpectralWindowProjection`.
* **Questions ouvertes** : une borne démontrée du complément d'exposant < 1 sur une fenêtre (= certification de l'estimateur
  = contrainte de croissance radiale) ; aucune propriété des écarts premiers testée ne l'apporte ; but `:854` ouvert.

## Réponse à la question finale

Ce qui explique la stabilité observée des amplitudes est la longueur logarithmique des fenêtres (la fuite spectrale des autres
fréquences décroît en 1/L, s'annule exactement aux périodes de battement) et la propreté de la quadrature ; ce n'est pas
l'organisation des écarts premiers sur des fenêtres grammaticales, qui à longueur égale n'ajoute rien de mesurable. Cette
organisation ne fournit, parmi les propriétés testées, aucune inégalité indépendante imposant l'absence de dérive radiale ;
la seule qui le ferait est une borne du complément d'exposant strictement inférieur à un, non démontrée. Résultat négatif sur
les tests exécutés, pas sur l'existence d'une loi.
