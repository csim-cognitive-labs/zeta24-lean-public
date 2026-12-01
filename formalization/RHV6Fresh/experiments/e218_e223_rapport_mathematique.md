# E218–E223 — loi de compatibilité globale des zéros avec tous les écarts des nombres premiers (2026-10-13)

Question de la mission : chaque zéro intervient dans tous les écarts premiers jusqu'à l'infini. Cette participation globale
peut-elle introduire une puissance radiale supplémentaire qui dépasse la contribution du premier zéro, et sinon pourquoi ? La loi
n'est pas supposée : elle est cherchée, testée et confrontée.

## 1. Vérification de l'état de départ

| Point | État vérifié |
|---|---|
| HEAD | `dc3d3365` (= origin/main) |
| `RegimeTransportAudit.lean` | 13 théorèmes |
| Expériences E212–E217 | E212 : 42 entrées ; E213 : 42 PASS ; E214 : 8 PASS ; E215 : 7 PASS ; E216 : 4 PASS ; E217 : 5 sondes |
| `lake build RHV6Fresh` | EXIT=1, une seule erreur `DemonstrationChain.lean:399`, but `radialFactor ⟨p.zLaterMember, hL⟩ = 1`, signature 643740d74406 |

Le build a été relancé après l'ajout du module de cette livraison : l'erreur est la même.

## 2. Résultats historiques conservés

**Premier zéro ON.** `N(15) = 1`, `N(22) = 2` et `N(28) = 3` sont démontrés dans Lean (rectangles de ζ, chaîne
`DemonstrationChain.lean`). Les coupures 14, 17 et 23 ne sont certifiées qu'hors Lean, en Arb (E176). La parité explique
pourquoi un comptage égal à 1 impose un membre ON. Elle n'explique pas pourquoi ce comptage vaut 1 : c'est la certification
analytique du rectangle qui l'établit. Les cinq statuts restent séparés :
- propriété analytique de ζ ;
- symétrie miroir ;
- comptage avec multiplicité ;
- certification externe ;
- théorème Lean.

**Hiérarchie ON, croisement OFF, E214, E158.** Ces résultats sont repris et prolongés en §3 (E218) et §5.

## 3. Résultats des expériences E218–E223

### E218 — domination et croisement

Formules exactes et seuils (5000 zéros, profils hypothétiques). Seuils extrêmes calculés à 60 et 100 chiffres :

| hauteur | d | `log10 x_cross` (premier) | (Tour précédente) | membre bas |
|---|---|---|---|---|
| T_10 | 0,01 | 54,65 | 1,571 | −54,65 |
| T_10 | 0,1 | 5,46 | 0,157 | −5,46 |
| T_5000 | 0,001 | 2585,7 | 0,087 | −2585,7 |
| hyp 10²⁰ | 0,1 | 188,5 | 1,1·10⁻¹⁹ | −188,5 |

La frontière est `d·log x_cross = log(‖ρ_w‖/‖ρ₁‖) ≈ log(T/T₁)` : l'atténuation par la hauteur est **logarithmique**,
l'amplification radiale est **linéaire** en `log x`. L'amplification gagne donc toujours, à un seuil fini. Contre la Tour ON
précédente, le seuil tend vers 1.

### E219 — signature sur tous les écarts

Identités démontrées, vraies pour toute partie réelle `> 0` :
- représentation intégrale ;
- non-nullité ;
- enveloppe ;
- télescopage ;
- repondération par `t^d`.

Le décalage radial ne crée aucune incompatibilité avec aucun écart, aucune famille, aucun pattern ni méta-pattern.

L'approximation `Δ ≈ g p^{ρ−1}` a une erreur relative `≤ |ρ−1| g/(2p)`. Elle n'est pas uniforme en `T`. Sur un petit écart,
toutes les Tours ont la même enveloppe `g p^{β−1}` ; la hiérarchie `1/|ρ|` n'apparaît que par un facteur sinc.

### E220 — canal de comptage par écart

- L'identité `ΔR = Σ Δb + ΔC_m` est vérifiée à `10⁻¹⁵` près.
- L'incrément d'un écart n'est porté par aucun zéro isolé : corrélation `≤ 0,03` pour les zéros 1 à 3, 0,74 pour la somme des
  5000.
- La troncature a un RMS de 0,357 sur `C_5000`.
- Le complément n'est pas petit écart par écart : la médiane de `|ΔC|/|ΔR|` vaut 0,74.

### E221 — compensation collective

- Le défaut paire − double est d'ordre `d²`.
- Les horizons de visibilité vont de `10^{2,8}` à `10^{7,7}`.
- Une compensation libre ajustée sur une fenêtre ne se transporte pas pour une insertion : résidu de 1,3 à 1,5 hors de la
  fenêtre.
- Elle absorbe presque entièrement un remplacement à la même hauteur : résidu de 0,004 à 0,41 hors de la fenêtre.
- L'annulation collective par écart a une médiane de 0,043.

### E222 — extraction des signatures

- La transformée en `log x` du reste des premiers retrouve 15 sur 15 des hauteurs, avec des pics `≈ 1/|ρ|`.
- L'amplitude glissante identifie `β − 1/2` : `0,0000 ± 0,0001` au zéro 1, `0,113` pour un profil hypothétique `d = 0,1`.
- Un profil `d = 0,002` n'est pas séparé du bruit sur `x ≤ 10⁷`.
- L'exposant dominant mesuré vaut 0,499.

L'extraction identifie `(β, T)`, ce qui est l'unicité spectrale déjà compilée. Elle ne borne rien.

### E223 — Lean

Le module `Terminal/GlobalGapSignature.lean` est FERMÉ : 16 théorèmes, 2 objets, axiomes standard, importé.

Quatre sondes hors du build, chacune avec son but résiduel :

| Sonde | But résiduel |
|---|---|
| 1 | `β_w ≤ 1/2` ∧ support |
| 2 | `β = 1/2` |
| 3 | `False` sous un membre haut |
| 4 | `β = 1/2` |

Dans les sondes 2 et 4, le contexte contient la même obligation pour un profil décalé.

## 4. Nécessité de la première Tour : H_A … H_E

| Hypothèse | Confrontation | Verdict |
|---|---|---|
| H_A borne analytique globale | Une borne `‖R‖ ≤ C x^θ` force `β ≤ θ` pour tout zéro (`radial_le_of_remainder_growth`). Seul l'exposant 1 est démontré (`smoothedRemainder_linear_growth`). | ⟺ bande sans zéro ; à `θ = 1/2`, ⟺ RH |
| H_B reconstruction exacte des écarts | Les identités par écart télescopent et valent pour tout `β` (`gap_signature_constraint_vacuous`). La reconstruction est collective (E220). | aucune contrainte sur `β` |
| H_C séparation des fréquences | Elle identifie `(β, T)` (unicité, E222). Elle ne compare aucune amplitude à une borne. | identifie, ne borne pas |
| H_D conservation amplitude–fréquence | `A = x^{β−1/2}ℓ/√(π² + β²ℓ²)` vaut pour tout `β` (`amplitude_frequency_relation_all_beta`). | aucune relation `F(β, T) = 0` |
| H_E contrainte seulement collective | C'est la forme correcte : `R_J = Σ b_ρ`. La domination individuelle par la première Tour n'est pas requise par la reconstruction ; elle en serait une conséquence sous RH. Pour une Tour ON, la domination est un théorème. Pour une Tour OFF, la domination universelle ⟺ RH (`captivity_iff_insideField`). | seule H_E est compatible avec les théorèmes ; elle ne force pas `β = 1/2` |

**Propriété propre au premier zéro.** Au-delà de sa hauteur minimale et de son statut ON, la première Tour n'a aucune
propriété démontrée qui contraigne les suivantes. Sa domination sur les Tours ON est une conséquence de la hauteur : elle est
vraie pour toute paire de Tours ON ordonnées en hauteur. Elle ne se transmet à aucune Tour hors ligne.

## 5. Confrontation aux anciens résultats

| Candidat | Déjà formulé ? | Réfuté ? | Hypothèse rejetée ? | Contrainte nouvelle sur `β` ? | Résiste aux contre-modèles ? |
|---|---|---|---|---|---|
| domination globale par la première Tour | oui (FirstZeroField, E166, E170) | la domination de la SOMME est fausse (E170) | `hDom` (conclusion du raccord) | non : ⟺ RH | — |
| compatibilité de tous les écarts | E155 (télescopage pour `β` réel), E206 | non | — | non : vraie pour tout `β` | le profil décalé la satisfait |
| non-compensation d'une paire | E159, E163, E184, E186, InsertionExclusion | « compensation impossible » non démontrée | — | non : exclusion relative à la famille authentique | compensation libre sur fenêtre (E221) |
| rigidité amplitude–fréquence | JointParameterReading | non | — | non | relation vraie pour tout `β` |
| fenêtre E158 | E158, E215 | ordre 1 réfuté côté premier | — | non | parité `d²` (E221) |

**Invariants fondateurs.**
- `M^Z = M` est une étiquette de rang ; il est vrai sur le passage de même hauteur (`sameHeight_satisfies_both_rigidities`).
- `EV + 1` compte des membres, pas des hauteurs (`rank_step_counts_members_not_heights`).

Leur portée exacte est la succession. Aucun des deux ne remplace une loi analytique.

## 6. Réponse à la question finale

La participation d'un zéro à tous les écarts **est** la variation de sa Tour, et elle **télescope**. La lecture de tous les écarts
jusqu'à l'infini ne contient rien de plus que la Tour elle-même. Une Tour de partie réelle `1/2 + d` dépasse la première Tour à
un seuil fini : la hauteur atténue en `log T`, la partie réelle amplifie en `d log x`.

Ce qui l'interdirait n'est pas une propriété de la signature individuelle, puisque toutes les identités valent pour tout `β`. Ce
serait une borne du complément collectif, indépendante des zéros, d'exposant `< 1/2 + d`. Une telle borne est une bande sans zéro.
Pour tout `d > 0`, elle équivaut à RH. Aucun mécanisme démontré n'explique pourquoi les signatures changent de fréquence sans
changer de croissance radiale : la fréquence est lue par la hauteur, la croissance par `β`, et les deux coordonnées sont séparées
(`member_coordinates_separate`).

## 7. Verdict

```
E218_DOMINANCE_ON = PROVED (identité, onLine_amplitude_hierarchy)
E218_OFF_CROSSING = PROVED_CONDITIONAL (seuils exacts sous l'existence d'un membre OFF ; aucun n'est une contradiction)
E219_GAP_SIGNATURE = PROVED_IDENTITIES_NO_CONSTRAINT (vraies pour tout β > 0)
E220_COUNTING_RECONSTRUCTION = IDENTITY_VERIFIED_COLLECTIVE (aucun zéro isolé ne porte un écart)
E221_COLLECTIVE_COMPENSATION = H2_NOT_EXCLUDED (H1 seulement relatif à la famille authentique)
E222_FREQUENCY_EXTRACTION = IDENTIFIES_NOT_BOUNDS
E223_LEAN_INVARIANT = IDENTITIES_PROVED (GlobalGapSignature, 16 théorèmes), 4 sondes ouvertes
GLOBAL_COMPATIBILITY_PROPERTY = aucune propriété contraignante trouvée ; la forme suffisante est une borne du complément d'exposant < β (bande sans zéro)
PROPERTY_INDEPENDENT_OF_RH = FALSE (la seule forme suffisante identifiée est ⟺ RH une fois quantifiée)
PROPERTY_PROVED_FOR_ZETA = FALSE
PROPERTY_FORCES_BETA_HALF = FALSE (identités démontrées) ; la forme suffisante le ferait, non démontrée
FIRST_UNSOLVED_ARROW = borne du complément collectif d'exposant < 1/2 + d, indépendante des zéros (forme locale : radialFactor = 1, DemonstrationChain.lean:399)
COUNTERMODELS = profils décalés ρ + d (sondes 2, 4 ; E219), membre haut hypothétique (E218), compensation libre sur fenêtre (E221), reducedContactSystem_not_identifying
SORRY = 0
ADMIT = 0
AXIOMS = propext, Classical.choice, Quot.sound
LAKE_BUILD = FAIL (EXIT=1, une erreur :399, signature 643740d74406)
RH_FOUND = FALSE
FINAL_COMMIT = commit de cette livraison sur main (HEAD du statut)
```
