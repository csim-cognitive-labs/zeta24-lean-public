# E224–E230 — fermeture expérimentale du but `:399` par stabilité harmonique, structure de ξ et contre-modèles (2026-10-13)

Question de la mission : existe-t-il une propriété de ζ (ou de ξ), démontrable indépendamment de RH, qui interdise à un zéro
de passer d'une oscillation pure à une oscillation amplifiée ou amortie après un régime ON ? La chaîne visée est :

structure de ξ ⟹ contrainte harmonique indépendante ⟹ `d = 0` ⟹ `radialFactor = 1`.

La première flèche est le cœur de la mission.

## 1. Le but compris par le compilateur (Partie II)

Diagnostic complet en quatorze points : `e224_e230_compiler_diagnostic.md`. Points essentiels :

- **Erreur.** `lake build RHV6Fresh` donne EXIT=1 et une seule erreur, `DemonstrationChain.lean:399`, signature
  `643740d74406`. Le build a été relancé après l'ajout du module de cette mission : l'erreur est identique.
- **But.** `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1`. Il est atteint par `refine absurd ?_ (ne_of_gt hLambda)` sous
  `hBelow : β_l < 1/2`. Dans son contexte, il équivaut donc à `False`.
- **Variantes reproduites** dans une sonde hors build (`e224_e230_compiler_probe/GoalDiagnostic.lean`) :
  - A, but radial, affiché en `pp.all` ;
  - B, position `β_l = 1/2` ;
  - C, défaut de fibre `fibre_BASSE(T_l) = 0`.
- **Relations entre variantes**, toutes FERMÉES :
  - A ⟺ B : par le classement géométrique de `radialFactor`, sans aucune propriété de ζ ;
  - B ⟺ C : par le classement des membres et la réflexion `β ↦ 1 − β` (équation fonctionnelle, par le port zeta23).
- **Témoins**, FERMÉS, qui ne sont PAS des preuves :
  - `hMissing` (le but lui-même en hypothèse) ferme la conclusion ;
  - l'énergie harmonique stationnaire de l'arrivée la ferme aussi, mais c'est une caractérisation.
- **Nature du blocage.** C'est un blocage mathématique, pas une erreur d'implémentation.

## 2. Modèle harmonique exact (Partie III) : `Terminal/HarmonicRestoringLaw.lean`

Module FERMÉ et importé : 23 théorèmes, 5 objets (`harmonicMode`, `harmonicCompanion`, `harmonicEnergy`, `complexMode`,
`shiftedCompleted`), axiomes standard.

Résultats :
- **Mode et équation.** `y = e^{dt}cos(Tt − φ)` vérifie `y'' − 2dy' + (T² + d²)y = 0` pour TOUT `(d, T, φ)`
  (`harmonicMode_ode`). Sur la ligne, `y'' + T²y = 0`.
- **Énergie.** `E = ½((y' − dy)² + T²y²) = (T²/2)e^{2dt}` et `E' = 2dE`. À `T ≠ 0`, `E' = 0` en un point ⟺ `d = 0`. Le signe
  de `E'` est celui de `d`.
- **Paire miroir.** Somme `2cosh(dt)e^{iTt}` ; différence `2sinh(dt)e^{iTt}`. Le module de la somme est `2cosh(dt) ≥ 2`, et
  il vaut `= 2` en un point ⟺ `d = 0`.
- **Stabilité.** Un mode est borné sur toute la droite ⟺ `d = 0` (`complexMode_bounded_iff`).
- **Lecture sur un vrai zéro.** `x^ρ/√x = e^{(ρ − 1/2)log x}`. On a :
  - énergie stationnaire ⟺ `radialFactor = 1` ;
  - mode borné ⟺ `radialFactor = 1`.

  Ce sont des CARACTÉRISATIONS. Le mode de tout zéro vérifie sa propre équation, quelle que soit `β`.
- **Contre-modèle de l'équation fonctionnelle.** `Λ(s − δ)Λ(s + δ)` vérifie `F(1 − s) = F(s)` et s'annule en `ρ ± δ`.

## 3. Les six tentatives

### A — énergie harmonique (E224, `ClosureA_HarmonicEnergy`)

- **Démontré.**
  - L'équation et l'énergie, pour toute `β`.
  - L'énergie du départ est stationnaire (depuis `hOn`).
- **Mesuré.**
  - L'énergie du signal arithmétique exact `(ψ − x)/√x` à la fréquence `T_n` est stationnaire dans ζ : `|d| ≤ 2·10⁻⁴` aux
    cinq premières fréquences, pour `x ≤ 10⁷`.
  - Dans `W_{0,1}`, elle croît avec la pente de la paire miroir, `δ⟨tanh δu⟩ = 0,0714`.
- **Propriété amont cherchée.** Une identité du noyau, de l'opérateur ou de la structure de ξ qui force `E' = 0`. Aucune n'a
  été trouvée. Toute identité de ce type vraie pour `Λ` l'est aussi pour `Λ(s − δ)Λ(s + δ)`, dont l'énergie croît.
- **But résiduel.** `radialFactor = 1`, avec en contexte `hIff : E'_l = 0 ⟺ radialFactor = 1`.
- **Verdict.** La stationnarité de l'énergie de l'arrivée EST le but. C'est une caractérisation, pas une propriété acquise.
  Tentative CIRCULAIRE dans sa forme suffisante.

### B — paire miroir et équilibre collectif (E225, `ClosureB_MirrorBalance`)

- **Démontré.** Les identités `cosh` et `sinh`.
- **Avec les vrais dénominateurs `1/ρ±`.**
  - Le terme croisé est constant en `t` et strictement positif : aucune compensation interne à la paire.
  - La croissance en `cosh` apparaît des deux côtés : en `x → ∞` pour le membre haut, en `x → 0⁺` pour le membre bas.
- **Compensation libre** par 300 modes ON (600 coefficients réels) :
  - une insertion à une fréquence nouvelle n'est pas compensée (résidu 0,97). C'est la séparation des fréquences, déjà
    compilée comme unicité spectrale ;
  - un remplacement à la même hauteur est absorbé dans la fenêtre (résidu 0,17–0,21), mais pas au-delà (0,52–0,56).
- **But résiduel.** Identique.
- **Verdict.** Aucune identité de ξ démontrée n'interdit la croissance collective en `cosh` pour un membre de la famille
  authentique. La compensation n'est ni exclue ni démontrée. Pas de contrainte nouvelle.

### C — noyau de Fourier de Ξ (E226, `ClosureC_XiKernel`)

- **Noyau de Riemann** (Titchmarsh §2.16). Sa normalisation est vérifiée à `3·10⁻³¹`. On a `Φ > 0`, `Φ` pair et décroissant.
- **P1, positivité du noyau.** Elle est insuffisante. Trois noyaux positifs, pairs et rapidement décroissants ont une
  transformée à zéros NON réels :
  - `e^{−u²}(1 + ½cos 6u)`, avec des zéros exacts ;
  - `K_δ = (Φe^{δu}) ∗ (Φe^{−δu})` (monde `W_δ`, zéros `γ ± iδ`) ;
  - `e^{tu²}Φ` pour `t < 0` (de Bruijn–Newman ; Rodgers–Tao 2018).

  La positivité ponctuelle n'est ni la positivité définie ni la réalité des zéros.
- **P2, opérateur symétrique.** Aucun opérateur n'est défini (voir E).
- **P3, stabilité des fréquences.** La forme connue est l'hyperbolicité des polynômes de Jensen de Ξ (Pólya). Elle est
  démontrée pour chaque degré à partir d'un rang (Griffin–Ono–Rolen–Zagier 2019). Pour tous les degrés et tous les décalages,
  elle ÉQUIVAUT à RH.
- **Dans Lean.** Le noyau `Φ` n'existe pas dans Mathlib. Le seul énoncé structurel sur `Λ`, l'équation fonctionnelle, est
  composé avec son contre-modèle.
- **Verdict.** Aucune propriété démontrée du noyau ne donne des fréquences réelles. Les contre-modèles sont conservés.

### D — restauration par l'équation fonctionnelle (E227, `ClosureD_FunctionalRestoration`)

- **Symétries.** `F(d, T) = F(−d, −T)` et `conj F(d, T) = F(d, −T)`, donc `|F(d, T)| = |F(−d, T)|`.
- **Force radiale.** `R = ∂_d log|F| = Re ξ'/ξ = Σ_ρ (σ − β)/|s − ρ|²`, vérifiée avec 5000 zéros.
- **ζ.** `R > 0` sur la grille et `|ξ|` est croissante en `σ`.
- **Contre-modèle minimal.** `F_δ = ξ(s − δ)ξ(s + δ)` a la même équation fonctionnelle et est réelle sur la ligne. Pourtant
  `R_δ = −17,8` juste sous le zéro décalé.
- **L'identité de restauration existe.** Elle est ÉQUIVALENTE à RH :
  - `Re ξ'/ξ > 0` sur `Re s > 1/2` (Lagarias 1999) ;
  - `|ξ|` croissante en `σ > 1/2` (Sondow–Dumitrescu 2010).
- **Verdict.** La restauration n'est pas une conséquence de l'équation fonctionnelle. Démontrée, elle serait RH. CIRCULAIRE
  si on la pose.

### E — stabilité spectrale des modes (E228, `ClosureE_SpectralModes`)

- **Contrôles.**
  - Autoadjoint : spectre réel.
  - Compagnon de l'équation harmonique : valeurs propres `d ± iT`.
  - Symétrique complexe non autoadjoint : spectre complexe.
  - Fonction paire réelle : zéros complexes.
  - `diag(γ_n)` : construction circulaire.
- **Ce qui sépare.** Seule l'autoadjonction pour un produit scalaire défini positif exclut les modes instables.
- **Démontré dans Lean.** Mode borné ⟺ `d = 0` ⟺ `radialFactor = 1`. La stabilité du départ est démontrée.
- **Manque.** Aucun opérateur défini sans les zéros, avec domaine, symétrie et autoadjonction démontrées et une correspondance
  spectre = zéros. Il n'existe ni dans Mathlib, ni dans le dépôt, ni dans la littérature.
- **Verdict.** Le théorème spectral n'a pas d'objet auquel s'appliquer. La caractérisation est démontrée. Fermeture
  impossible en l'état.

### F — réponse sur les écarts premiers (E229, `ClosureF_PrimeGapResponse`)

- **Démontré.** `Δ_{ρ,n} = ∫ t^{ρ−1}` ; compatibilité avec tous les écarts pour toute `β` (E219).
- **Mesuré.**
  - Pente de la réponse normalisée : `+0,0001` (ON), `+0,1000` (amplifié), `−0,0999` (amorti).
  - La paire suit exactement `2cosh(d log p)`.
  - Le canal de comptage reste dans l'enveloppe `2p^{β−1}g/log p`.
- **Verdict.** La réponse est un DÉTECTEUR exact et aval. Elle ne contredit aucune propriété amont démontrée, et
  l'incrément d'un écart est collectif (E220).

## 4. Matrice de fermeture

| Tentative | Propriété amont | Théorèmes compilés | But résiduel | Contre-modèle | Verdict |
|---|---|---|---|---|---|
| A | énergie harmonique `E' = 0` | `harmonicMode_ode`, `harmonicEnergy_eq`, `harmonicEnergy_hasDerivAt`, `harmonicEnergy_flat_iff`, `harmonicEnergy_flat_iff_radialFactor` | `radialFactor ⟨l, hL⟩ = 1` | `W_δ` (énergie croissante, E224) | identités PROUVÉES ; forme suffisante = caractérisation du but (circulaire) |
| B | équilibre de la paire miroir | `mirrorMode_add`, `mirrorMode_sub`, `mirrorMode_add_norm`, `mirrorMode_add_norm_eq_two_iff`, `mirrorMode_add_norm_ge` | idem | compensation locale (E221, E225) | identités PROUVÉES ; aucune contrainte sur `d` |
| C | noyau `Φ` de Ξ (P1–P3) | `completedRiemannZeta_one_sub` (Mathlib), `shiftedCompleted_one_sub`, `shiftedCompleted_zero_shift` | idem | `K_δ`, `e^{−u²}(1 + ½cos 6u)`, `e^{tu²}Φ` | P1 RÉFUTÉE comme suffisante ; P3 ⟺ RH ; P2 inexistante |
| D | restauration `Re ξ'/ξ > 0` | équation fonctionnelle, réflexion des vrais zéros, contre-modèle | idem | `F_δ = ξ(s−δ)ξ(s+δ)` (`R_δ < 0`) | identité trouvée, ⟺ RH (Lagarias) ; non démontrée |
| E | stabilité spectrale | `complexMode_bounded_iff`, `zero_mode_bounded_iff_radialFactor`, `zeroTerm_normalized_mode` | idem | matrice symétrique complexe ; `diag(γ_n)` circulaire | caractérisation PROUVÉE ; aucun opérateur autoadjoint |
| F | réponse sur les écarts | `gapVariation_eq_integral`, `gap_signature_constraint_vacuous` | idem | profil `ρ + 1/4` en contexte | détecteur exact ; aucune contrainte |

## 5. Point commun des six routes

Toutes les propriétés étudiées se rangent en trois classes.

1. **Des identités vraies pour toute `β`**, ou vraies pour la structure. C'est le cas de l'équation harmonique, de la paire
   miroir, de l'équation fonctionnelle, de la positivité du noyau, de la réponse aux écarts. Elles sont satisfaites par le
   contre-modèle `W_δ` (`Λ(s − δ)Λ(s + δ)`) : même équation fonctionnelle, réel sur la ligne, noyau positif et pair, même
   support premier, poids `Λ(n)(n^δ + n^{−δ})`.
2. **Des caractérisations du but** pour le zéro donné : énergie stationnaire, mode borné, équilibre de la paire.
3. **Des formes amont équivalentes à RH** : Lagarias, Sondow–Dumitrescu, Jensen–Pólya, de Bruijn–Newman `Λ ≤ 0`, et la borne
   du complément d'exposant `< 1/2 + d` (E218–E223).

Le contre-modèle `W_δ` se distingue de ζ par la taille exacte des poids premiers `Λ(n)`, pas par une structure. Une
contrainte harmonique indépendante de RH devrait lire cette taille exacte. Aucune des six routes ne la lit sans passer par la
croissance du reste, qui est la même obligation, ⟺ RH.

## 6. Diagnostic mathématique nouveau

- **L'énergie harmonique mesure la paire, pas le membre.** Dans le monde témoin, l'énergie du signal arithmétique à la
  fréquence `T_n` ne croît pas avec la pente `δ` d'un membre, mais avec celle de la paire miroir, `δ⟨tanh δu⟩` (E224 M3,
  0,0714 mesuré contre 0,0714 prédit). Le signal arithmétique ne voit jamais un mode amplifié isolé : il voit toujours
  `cosh`. Il est donc pair en `d`, et sa dérivée en `d = 0` est nulle (E158, E221). La stationnarité observée dans ζ est
  compatible avec `d = 0` et, sur toute fenêtre finie, avec un `d` assez petit. Aucune lecture finie de l'énergie ne ferme le
  but.
- **La structure ne sépare pas.** L'équation fonctionnelle, la réalité sur la ligne, la positivité et la parité du noyau, la
  symétrie de l'opérateur compagnon sont toutes vraies pour `Λ(s − δ)Λ(s + δ)`. La première implication de la mission
  (« structure analytique de ξ ⟹ contrainte harmonique indépendante ») est donc FAUSSE pour toute structure que `W_δ`
  partage. Ce contre-modèle est compilé en partie (`shiftedCompleted_one_sub`, `shiftedCompleted_zero_shift`) et numérique
  pour le reste (E226, E227).

## 7. Verdict

```
HEAD_INITIAL = 80e09480
HEAD_FINAL = commit de cette livraison sur main (HEAD du statut)
COMPILER_GOAL_399_REPRODUCED = TRUE (sonde, variantes A, B, C ; build relancé : même erreur, signature 643740d74406)
COMPILER_GOAL_399_EXPLAINED = TRUE (but ⟺ False sous hBelow ; A ⟺ B ⟺ C fermées ; témoins hMissing et intermédiaire fermés)
MISSING_PREMISE_IDENTIFIED = un fait démontré, indépendant de la position radiale de l'arrivée, faux sous β_l < 1/2 ; toutes ses formes connues sont des caractérisations du but (énergie stationnaire, mode borné, fibre_BASSE(T_l) = 0) ou, quantifiées, ⟺ RH
HARMONIC_ODE_PROVED = TRUE (harmonicMode_ode, pour tout (d, T, φ))
HARMONIC_ENERGY_IDENTITY_PROVED = TRUE (harmonicEnergy_eq, harmonicEnergy_hasDerivAt, harmonicEnergy_flat_iff)
MIRROR_COLLECTIVE_BALANCE = IDENTITIES_PROVED_NO_CONSTRAINT (croissance cosh des deux côtés ; compensation locale ni exclue ni transportée)
XI_KERNEL_PROPERTY = POSITIVITY_INSUFFICIENT (contre-modèles K_δ, e^{−u²}(1+½cos 6u), e^{tu²}Φ) ; JENSEN_HYPERBOLICITY ⟺ RH ; OPERATOR_ABSENT
FUNCTIONAL_RESTORATION = RESTORING_IDENTITY_EQUIVALENT_TO_RH (Lagarias, Sondow–Dumitrescu) ; contre-modèle F_δ
SPECTRAL_MODE_STABILITY = CHARACTERIZATION_PROVED (mode borné ⟺ radialFactor = 1) ; NO_SELF_ADJOINT_OPERATOR
PRIME_GAP_RESPONSE = EXACT_DETECTOR_NO_CONSTRAINT
CLOSURE_ATTEMPTS = 6
CLOSURE_ATTEMPTS_WITH_NEW_INFORMATION = 3 (A : l'énergie arithmétique lit la paire cosh ; C : contre-modèles positifs du noyau, dont K_δ ; D : contre-modèle minimal de la restauration)
CLOSURE_ATTEMPTS_CIRCULAR = 3 (A, D, E : forme suffisante = caractérisation du but ou ⟺ RH)
CLOSURE_ATTEMPTS_REFUTED = 3 (B, C, F : propriété vraie pour tout β ou réfutée par contre-modèle)
FIRST_INDEPENDENT_UNPROVED_GOAL = radialFactor ⟨p.zLaterMember, hL⟩ = 1 (DemonstrationChain.lean:399), sans forme intermédiaire indépendante de RH trouvée ; plus petite forme : fibre_BASSE(T_l) = 0
RADIAL_CONSERVATION_PROVED = FALSE
SORRY = 0
ADMIT = 0
AXIOMS = propext, Classical.choice, Quot.sound
LAKE_BUILD = FAIL (EXIT=1, une erreur :399, signature 643740d74406)
RH_FOUND = FALSE
FINAL_COMMIT = commit de cette livraison sur main (HEAD du statut)
```
