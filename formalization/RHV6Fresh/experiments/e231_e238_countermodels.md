# E231–E238 — contre-modèles (2026-10-13)

Les paires hors ligne sont toujours HYPOTHÉTIQUES : elles ne sont jamais des zéros de ζ. Chaque contre-modèle réfute une IMPLICATION
candidate (« contrainte de fenêtre ⟹ `d = 0` »), pas l'hypothèse de Riemann.

Les contre-modèles E224–E230 sont repris sans les refaire :
- `Λ(s − δ)Λ(s + δ)` : même équation fonctionnelle, zéros `ρ ± δ` ;
- noyaux positifs à zéros non réels : `e^{−u²}(1 + ½cos 6u)`, `K_δ`, `e^{tu²}Φ` ;
- `F_δ` pour la restauration `Re ξ'/ξ` ;
- matrice symétrique complexe.

## Nouveaux modèles de fenêtre finie

| # | Route | Modèle | Ce qui est respecté | Restriction qui l'éliminerait | Nature de cette restriction |
|---|---|---|---|---|---|
| CM1 | E231 | Complément `C' = C − D_d` sur chaque écart | Deux écarts exacts, contacts, signe démontré de `D_d` par segment | Une borne du complément plus petite que `|D_d|` | Analytique, non démontrée ; l'exposant 1 seul ne suffit pas |
| CM2 | E232 | Même triplet `(p, q, r)` et mêmes corrections `c₁, c₂` pour toute `d` | Grammaire, `L ≠ 0` (démontré), corrections exactes | Une identité liant `d` aux données de la grammaire | Aucune n'existe : ces données ne contiennent pas `d` (impossibilité seulement imposée par la définition du modèle) |
| CM3 | E233 | Quatre Tours, paire `d ≠ 0`, compensation libre des deux écarts | Six battements, décomposition exacte, parité `E(d) = E(−d)` | Une loi de conservation des battements | Aucune démontrée ; l'énergie n'est pas la formule explicite |
| CM4 | E234 | Queue `Q' = Q_vrai + (ΔB_simple − ΔB_d)` | Ensemble admissible DÉMONTRÉ `|ΔQ| ≤ budget(T_j)(a + b)` (rapport ≤ 0,12) | Borne de la queue d'exposant `< 1/2 + d` | Analytique ; ⟺ bande sans zéro |
| CM5 | E235 | `(d = 0,1 ; C)` et `(d = 0,3 ; C')`, mêmes sommes observées | Déterminant non nul, rang 2 des colonnes | Lecture séparée des colonnes `Δ_{ρe}`, `Δ_{ρl}` | Inexistante : la formule explicite ne voit que la somme (`twoGap_reading_swap_blind`) |
| CM6 | E236 | Fenêtre de raccords entrée/centre/sortie | Transports exacts, produit = charge, orientation des raccords qui montent | Interdire le renversement du raccord central | Caractérisation : ⟺ RH sur tous les passages (`no_sameHeight_iff_riemannHypothesis`) |
| CM7 | E237 | Compensation par 50 à 200 zéros ultérieurs à poids libres sur une fenêtre `U = 2` (résidu `1·10⁻⁶` à `T₁₀₀`) | Formule explicite sur la fenêtre, historique ON intact | (a) poids fixés par des multiplicités entières ; (b) tout l'horizon | (a) arithmétique, mais elle exclut ce modèle linéaire, pas un déplacement des zéros ; (b) unicité des exposants (démontrée), qui fait de la paire un terme de `R` : l'interdire exige une borne de `R` (⟺ RH) |
| CM8 | E238 | Formule de `J` tronquée avec une paire à `T₁₀₀₀` | Sauts exacts de `J`, fond `li` | Borne certifiée du reste de troncature | Absente du canal `J` (formule explicite non compilée) |
| CM9 | Euler | Poids `Λ(n)(n^δ + n^{−δ})` (`W_δ`) | Gram semi-défini positif pour `σ > 1 + δ` | Transport de la positivité dans la bande | Faux : valeurs propres négatives de la matrice exacte à `σ = 0,75` et `0,55` |

## Classement des impossibilités cherchées

- **Algébrique.** `q² ≠ pr` (démontré, factorisation unique) et `det M_0 = 0` (démontré). Ni l'une ni l'autre n'exclut `d ≠ 0`.
- **Géométrique.** Contacts en translation rigide, pas `π/T`, signe de `D_d` par segment : tout est démontré et vrai pour toute
  `d`.
- **Arithmétique.** Grammaire, corrections `c₁`, `c₂`, alternance, planchers : aucune donnée ne contient `d`.
- **Analytique.** Seule une borne de croissance de la queue ou du reste d'exposant `< 1/2 + d` élimine CM1, CM4 et CM7. C'est une
  bande sans zéro, de nature RH.
- **Imposée par le modèle.** CM2, CM5 et CM8 ne sont éliminés que si l'on modifie la définition de l'observation : lecture des
  colonnes, borne certifiée inexistante. Ce n'est pas recevable.
