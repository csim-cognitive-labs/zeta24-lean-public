# E230 — six tentatives de fermeture du but `:399` (sondes HORS build)

Chaque module reprend exactement les hypothèses de `radial_conservation_anchored`, compose la propriété candidate (théorèmes
FERMÉS du dépôt) et laisse le but tel que le compilateur l'affiche. Aucun `sorry`, `admit` ni axiome. Chacun se compile seul
par `lake env lean experiments/e230_terminal_closure_challenge/<module>.lean` ; les journaux sont dans `<module>.log`.

| Module | Propriété candidate | Composé (fermé) | Contient RH ? | But résiduel (compilateur) | Contre-modèle |
|---|---|---|---|---|---|
| `ClosureA_HarmonicEnergy` | énergie harmonique stationnaire | `zero_mode_ode_all_beta`, `harmonicEnergy_hasDerivAt`, `harmonicEnergy_deriv_sign`, départ stationnaire (depuis `hOn`), `harmonicEnergy_flat_iff_radialFactor` | non, mais appliquée à l'arrivée elle EST le but | `radialFactor ⟨p.zLaterMember, hL⟩ = 1` | `W_δ` : énergie croissante (E224 M3) |
| `ClosureB_MirrorBalance` | équilibre de la somme miroir | miroir de l'arrivée, `mirrorMode_add/sub`, `mirrorMode_add_norm_ge`, `mirrorMode_add_norm_eq_two_iff` | non ; l'équilibre de la paire est une caractérisation | idem | compensation locale (E225, E221) |
| `ClosureC_XiKernel` | propriété du noyau de Ξ | `completedRiemannZeta_one_sub`, `shiftedCompleted_one_sub`, `shiftedCompleted_zero_shift` ; `Φ` absent de Mathlib | positivité : non ; Jensen hyperbolique : ⟺ RH | idem | `K_δ`, `e^{−u²}(1 + ½cos 6u)`, `e^{tu²}Φ` (E226) |
| `ClosureD_FunctionalRestoration` | restauration radiale `Re ξ'/ξ > 0` | réflexion sur les vrais zéros, équation fonctionnelle, contre-modèle | ⟺ RH (Lagarias 1999) | idem | `F_δ = ξ(s−δ)ξ(s+δ)` (E227) |
| `ClosureE_SpectralModes` | stabilité du mode | départ stable (démontré), `zero_mode_bounded_iff_radialFactor`, `zeroTerm_normalized_mode` | non ; aucun opérateur autoadjoint construit | idem | matrice symétrique complexe, construction circulaire (E228) |
| `ClosureF_PrimeGapResponse` | réponse sur tous les écarts | `gapVariation_eq_integral`, `gap_signature_constraint_vacuous` pour `ρ_l` et `ρ_l + 1/4` | non ; vraie pour tout `β` | idem | profil décalé en contexte (E229) |

**Résultat.** Les six tentatives laissent EXACTEMENT le but de `:399`. Aucune propriété candidate démontrée ne touche la
position radiale de l'arrivée. Deux sont des caractérisations du but (A, E). Deux ont une forme amont équivalente à RH (C par
Jensen, D par Lagarias). Deux sont vraies pour tout `β` (B, F). Le point commun est le même que pour E158–E223 : toute
propriété qui interdirait les modes amplifiés ou amortis lit la position radiale du zéro lui-même. Démontrée pour tous les
zéros, elle EST RH ; démontrée seulement pour la structure (équation fonctionnelle, noyau positif, symétrie), elle est
réfutée par `W_δ`.
