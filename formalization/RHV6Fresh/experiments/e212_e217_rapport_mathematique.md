# E212–E217 — audit archéologique, challenge d'E208–E211, recherche d'un transport du régime ON (2026-10-13)

Statuts jamais mélangés : THÉORÈME (Lean, axiomes standard), CONDITIONNEL, ⟺ RH, RÉFUTÉ, OBSERVÉ, MANQUANT.
Lean nouveau : `RHV6Fresh/Terminal/RegimeTransportAudit.lean` (13 théorèmes, importé ; `DemonstrationChain.lean` inchangé).
Sondes hors build : `e217_missing_property_probes/`. Archéologie : `e212_archaeology/` (42 entrées, 4688 commits, 22 branches) et
matrice de fidélité (13 points). Document de référence enrichi : `HISTORICAL_AUDIT_ON_REGIME_E212_20261013.md`.

## 1. Challenge d'E208–E211

| Point | Vérification | Verdict |
|---|---|---|
| `regime_probes_equivalent` | preuve relue : un membre bas de la fibre `T_l` précéderait `l` (ordre hauteur puis partie réelle) ; un membre haut a son miroir bas | correct |
| historique ON dans cette équivalence | superflu : la consécutivité seule fait de l'arrivée le membre de partie réelle minimale de sa fibre (`arrival_radial_le_fiber`) | renforcé : `arrival_fiber_interval_equivalent` sans `hHist` |
| fibre mixte (ON + paire miroir à même hauteur) | ADMISE par les définitions (clé d'ordre injective, aucune unicité de fibre) ; l'arrivée verticale y est le membre BAS (`mixed_fiber_arrival_low`) ; « membre ON quelconque ⟹ fibre ON » est faux (E213 D, E2 ; sonde C′) | l'équivalence ne parle que de l'arrivée ; elle ne dit rien d'un membre ON non arrivée |
| A / B / C (arrivée ON / fibre ON / aucun OFF dans l'intervalle) | équivalents sur tout passage qui monte (42/42 dans le modèle fini) | THÉORÈME |
| ancre | `N(15) = 1`, `N(22) = 2`, `N(28) = 3` démontrés dans `DemonstrationChain.lean` (rectangles de ζ à constantes générées par e192/e196 et vérifiées par `norm_num`, Euler–Maclaurin) ; `N = 1 ⟹ N₀ = 1` par parité (`upperCount_mod_two`) ; simplicité par `simple_of_count_one` ; coupures 14 et 17, 23 : certificat EXTERNE E176 (Arb, Turing + Backlund) seulement | RÉSERVE : ces déclarations sont vérifiées par le noyau dans un module qui échoue plus loin (`:399`) ; elles n'ont pas d'`.olean`, aucun autre module ne peut les importer |
| E208–E210 PASS | relus : observations sur 300/999/5000 zéros, aucune présentée comme loi | conforme |

## 2. Domaines de la comparaison des Tours (E214)

`inside_large_iff`, `inside_small_iff`, `passage_inclusion_split`, `inside_primes_iff_at_two` : depuis une Tour ON, l'inclusion sur
`x ≥ 1` ⟺ `β ≤ 1/2` ∧ support, sur `0 < x ≤ 1` ⟺ `β ≥ 1/2` ∧ support. Sur un passage qui monte, la moitié `x ≥ 1` (et donc toute
lecture par les premiers, réduite à `x = 2`) est une pure condition de hauteur ; la conservation radiale tout entière vit dans la zone
`0 < x < 1`, qui ne contient aucun premier. Les limites `x → 0+` et `x → ∞` fixent les deux sens de l'inégalité des exposants ; sur
`x ≥ 1` seul le sens déjà acquis subsiste. Mesuré : les 299 passages réels ont des rapports plats (écart ≤ 1e−9) ; toute arrivée basse
hypothétique satisfait la moitié `x ≥ 1` (1495/1495) et ne dépasse qu'en deçà de `x* < 1`.

## 3. Énergie (E216)

Égalités historiques d'E116 : `‖u_e(q)‖ = ‖u_l(q)‖` en `Occ(l)` et `p_min(l)`. `raccord_norm_equalities_iff` : ⟺ même partie réelle ∧
même module ; `raccord_norm_equalities_false_of_vertical` : FAUSSES sur tout passage qui monte, ON compris. Cause du blocage : une
comparaison de termes isolés de modules différents (pas une propriété analytique manquante). Forme corrigée : égalité des RAPPORTS en
deux raccords ⟺ même partie réelle (`transport_ratio_eq_at_two_points_iff`) = la même obligation que l'inclusion entière.

## 4. Fenêtre E158 (E215)

Identités (I1)–(I5) vérifiées exactement, passage par passage, valeurs signées (297 fenêtres × 7 profondeurs). Individuel linéaire,
collectif pair d'ordre `d²` (rapport médian 0,524) ; le collectif est la somme des individuels, aucune autre identité ne les relie.
Signe de la charge = différence seconde des trois premiers (52,2 % positives), jamais `d`. Toute profondeur satisfait tout : aucune
contrainte nouvelle.

## 5. Sondes E217 (buts résiduels exacts, `probe_raw.log`)

A : `β_l = 1/2` (zone `0 < x < 1`) ; B : tout membre de la fibre `T_l` ON ; C : FERMÉE (classement) ; C′ : `β_w = 1/2` pour un membre de
même hauteur qu'un membre ON (faux dans le modèle mixte) ; D : égalité des rapports en `M₁`, `M₂` ; E : `False` sur une cellule.
A, B, D sont équivalentes entre elles et à l'arrivée ON (théorèmes) ; aucune n'est plus faible.

## 6. Recherche active d'une propriété indépendante (cinq questions)

| Candidat P | vrai pour ζ ? | sans `β = 1/2` ? | ⟹ conservation ? | preuve indépendante de RH ? | contre-modèle du système réduit |
|---|---|---|---|---|---|
| saturation `ΔD = 0` | inconnu (⟺ RH quantifié) | oui | oui | non | E213 C, D |
| inclusion sur tout `x > 0` | inconnu | oui | oui | non : ⟺ arrivée ON sur le passage | — (réduction immédiate) |
| inclusion sur `x ≥ 1` / premiers | vrai sur les données | oui | non | oui (hauteur) | toute `d`, E214 |
| captivité, orientation, enroulement des contacts | THÉORÈME | oui | non | oui | toute `d` |
| charge E158, grammaire, premier partagé | THÉORÈME / identité | oui | non | oui | toute `d`, E215 |
| égalité des rapports en deux raccords | inconnu | oui | oui | non : ⟺ `d = 0` | — |
| égalités de normes d'E116 | FAUX | oui | — | — | toute paire ON réelle |
| rectangles de droite d'enroulement nul | inconnu | oui | oui | non (⟺ absence de zéro à droite dans la boîte) | — |

Interaction des pistes (saturation × enroulement × orientation × charge × énergie) : démontré qu'elles se rabattent toutes sur une
seule proposition locale, « aucun zéro de partie réelle `< 1/2` à la hauteur `T_l` » ; les pistes aveugles restent aveugles ensemble
(contre-modèle commun : toute `d`). Aucune propriété ne satisfait à la fois (2) et (4) avec (3).

## 7. Verdict

HISTORY_AUDIT = PARTIAL (tout l'historique parcouru par `git log --all -S` ; statuts historiques lus dans les messages de commit, aucune
recompilation en worktree) ; FABLE_EQUIVALENCE_AUDITED = PASS ; MIXED_FIBER_MODEL = ACCEPTED ; GLOBAL_TOWER_TRANSPORT = NOT_PROVED ;
COUNTING_SATURATION_TRANSPORT = NOT_PROVED ; ENERGY_RACCORD = NOT_PROVED ; E158_NEW_CONSTRAINT = NOT_PROVED ;
FIRST_UNSOLVED_LEAN_GOAL = `DemonstrationChain.lean:399` `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1` (forme E217 : `β_l = 1/2`) ;
INDEPENDENT_INVARIANT = aucun trouvé ; INDEPENDENT_INVARIANT_PROVED = FALSE ; PROPERTY_EQUIVALENT_TO_RH = TRUE (quantifiée) ;
LAKE_BUILD = FAIL ; RH_FOUND = FALSE.

Propriété manquante, forme minimale obtenue : à la hauteur d'arrivée d'un passage qui monte depuis un historique ON, aucun zéro de
partie réelle `< 1/2` ; côté Tours, l'inclusion de la Tour d'arrivée dans celle du départ sur `0 < x < 1`. Mécanisme analytique
susceptible de la satisfaire : une lecture de ζ à GAUCHE de la ligne (ou, par l'équation fonctionnelle, à droite) qui ne passe ni par
les premiers (aveugles à cette zone) ni par le comptage total (aveugle au côté) ; aucun énoncé de ce type n'est démontré dans le dépôt
ni connu inconditionnellement.
