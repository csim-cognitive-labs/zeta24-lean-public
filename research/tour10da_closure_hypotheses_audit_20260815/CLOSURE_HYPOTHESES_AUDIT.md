# Tour 10DA — Audit exhaustif des hypothèses de fermeture de LOCK-H

Base : `main` @ `79df392feee6b2814e53dc91d0e2a74349e5fe27`.
Document maître audité : `docs/RH_Hypotheses.md` (H0–H13).
Module Lean neuf : `RhGapCriterion/Round26DTRankOneScalarCollapse.lean` (compilé, 0 sorry,
0 admit, aucun axiome nouveau).

```text
RIEMANN_HYPOTHESIS_PROVED = false
INDEPENDENT_D_CONSTRAINT_FOUND = false
```

---

## §0 — Le résultat central du tour, en une phrase

> **Les hypothèses H1–H6 et H8–H13 sont toutes écrites sur un objet qui ne contient pas
> `ζ`.** Leur valeur de vérité est calculable depuis le seul réel `Re ρ`. Elles sont donc
> `TARGET_STRENGTH` **par type**, et non par extension — la distinction exacte qu'exige la
> doctrine corrigée du Tour 10CY-R. La découverte 10CZ des isométries partielles n'ajoute
> aucune force de fermeture, parce que la réalisation est **scalaire sur du rang 1**.

Ce n'est pas un verdict de doctrine : c'est un fait mécaniquement vérifiable, compilé
(`towerRadialObservable_eq_at_re`) et mesuré (E5, E6).

---

## §1 — Les deux faits d'audit qui commandent tout le reste

### A1 — Aucun fichier du dépôt ne mentionne à la fois `towerCharacter` et `riemannZeta`

```bash
grep -rl "towerCharacter" RhGapCriterion --include=*.lean | xargs grep -l "riemannZeta"
# → (vide)
```

La clôture transitive des imports de `Round26DS` contient 104 modules, dont **39
mentionnent `riemannZeta`**. La machinerie ζ est donc *disponible* — et n'est *jamais
consommée* par la tour.

**Réponse exacte à la gate G6** (« nommer le premier théorème amont où intervient
l'hypothèse `ρ est un vrai zéro` ») pour H1–H6, H8–H13 :

```text
IL N'Y EN A AUCUN.
```

### A2 — La forme close de l'objet

```lean
towerCharacter P ρ        = (P : ℂ) ^ (-(ρ - 1/2))            -- Round26DH:59
twistedTowerCharacter n ρ = sigma n * towerCharacter (p n) ρ  -- Round26DN:98
‖twistedTowerCharacter n ρ‖ = (p n) ^ (-(ρ.re - 1/2))         -- Round26DN:116
```

C'est une fonction élémentaire de `ρ`. Il n'existe pas de bloc de la tour dont la valeur
dépende de la suite réelle des zéros.

**Conséquence compilée** (`Round26DT`) :

```lean
def TowerRadialObservable (F : ℂ → Prop) : Prop :=
  ∃ Φ, ∀ ρ, F ρ ↔ Φ (fun n => ‖twistedTowerCharacter n ρ‖)

theorem towerRadialObservable_eq_at_re (hF : TowerRadialObservable F) (ρ : ℂ) :
    F ρ ↔ F ((ρ.re : ℝ) : ℂ)
```

Une observable radiale de tour a la même valeur de vérité en `ρ` et au **point réel**
`↑(Re ρ)`, qui n'est jamais un zéro non trivial. Elle ne peut donc consommer aucune
information portée par `ζ(ρ) = 0`.

Deux instances compilées, qui sont exactement les deux prémisses ouvertes du dépôt :

```lean
primeChannelEnergyBounded_is_towerRadial : TowerRadialObservable PrimeChannelEnergyBounded
towerTransportBounded_is_towerRadial     : TowerRadialObservable (TowerTransportBounded ∘ Q)
```

### Ce que A1/A2 ne disent PAS

Ils ne ferment aucune route. Ils localisent : la force ne peut pas venir d'un raffinement
algébrique de l'objet tour. Elle doit venir d'un **objet différent**.

---

## §2 — Le collapse rang-1 (correction du contrôle radial invalide)

Le contrôle radial `ρ ↦ ρ + δ` de 10CX est invalide (retiré en 10CY-R) : il quitte
l'ensemble des zéros. **Le contrôle correct est VERTICAL** : `ρ ↦ ρ + it` reste un énoncé
de classe licite, parce qu'il ne prétend rien sur les zéros — il constate seulement que
l'observable ne voit pas la différence (`towerRadialObservable_blind_to_height`).

### Le théorème de collapse

```lean
theorem scalar_partialIsometry_iff {τ : Matrix ι ι ℂ} (hτ : τ ≠ 0) (hpi : τ * τᴴ * τ = τ)
    (z : ℂ) : (z • τ) * (z • τ)ᴴ * (z • τ) = z • τ ↔ ‖z‖ = 1 ∨ z = 0
```

Valable pour **toute** `τ`, dans **tout** type d'indices. La matrice n'intervient que par
réécriture : rang, norme d'opérateur, idempotents `τ11² = τ11`, composition
`τtu·τst = τsu` — **rien de tout cela n'apparaît dans la preuve**. C'est le contenu exact
du no-go : dans la classe des réalisations scalaires, l'algèbre finie de 10CZ n'ajoute
strictement aucune force.

### Table de collapse mesurée (E2, `rank_one_collapse.py`)

Balayage `z = m·e^{iφ}`, 9 modules × 6 phases × 4 transitions :

| hypothèse | modules admissibles | dépend de la phase | ferme seule ? |
|---|---|---|---|
| H2 `T T* T = T` | `{1}` | non — **PHASE_SAFE** | oui |
| H8 `T*T = τ*τ` | `{1}` | non — **PHASE_SAFE** | oui |
| H3 `‖T‖ ≤ 1` | `{m ≤ 1}` | non | oui **par réflexion** |
| H12 `‖T‖ ≤ 1.5` (bloc isolé) | `{m ≤ 1.25}` | non | **non** |
| H13 rayon spectral ≤ 1 | **tous, jusqu'à 4.0** | non | **non — RÉFUTÉ** |

---

## §3 — Trois corrections exactes au document maître

### C1 — H4 sous sa forme naïve est **VIDE**, pas seulement forte

`docs/RH_Hypotheses.md` §7 propose `T* H T = H` avec `H` définie positive. En rang 1, le
membre de gauche est de rang ≤ 1 et ne peut **jamais** égaler une forme définie positive.
Recherche exhaustive sur 20 000 formes positives aléatoires × 4 transitions × 3 modules :

```text
naive_TsHT_eq_H_has_solution_for_any_z = false        (y compris pour z = 1)
```

L'hypothèse n'est donc pas « forte » : elle est **insatisfiable**. Seule la forme restreinte
aux sous-espaces initial/final a un sens.

### C2 — H4 restreinte ≡ H5 ≡ H13 : c'est un **cobord d'état**

Pour `τ = |cible⟩⟨source|`, la condition restreinte s'écrit exactement

```text
‖z‖² · h(cible) = h(source),        h(s) = ⟨H e_s, e_s⟩ > 0.
```

`‖z‖` est donc un cobord de la fonction d'état à deux valeurs. Compilé :

```lean
theorem stateCoboundary_loop_forces_unit (hpos : 0 < h s)
    (hcob : IsStateCoboundary h z s s) : ‖z‖ = 1
```

Sur une **boucle** (`source = cible`, c'est-à-dire `τ11` ou `τ55`) le poids s'élimine et
`‖z‖ = 1`. Les hypothèses H4, H5 et H13 sont donc **le même énoncé**, et pas plus faibles
que H2. La hiérarchie `PRIORITY_1 / PRIORITY_2` du document maître ne correspond à aucune
différence de force réelle.

Les boucles existent bien dans le chemin canonique (gate G1 — E4, 598 vrais premiers
`5 … 4409`) :

```text
n_loop_blocks_found        = 11 109
distinct_ratios_in_state_1 = 5 400
```

### C3 — H13 sous la forme « rayon spectral » est **RÉFUTÉE**

`τ15 = w vᵀ` et `τ51 = v wᵀ` sont nilpotentes (`⟨v,w⟩ = 0`). Leur rayon spectral vaut `0`
pour tout `z`. Contre-modèle compilé :

```lean
theorem nilpotent_offDiagonal_transition (z : ℂ) : (z • !![0,1;0,0]) ^ 2 = 0
```

Le rayon spectral ne lit `‖z‖` que sur les transitions diagonales — où H13 redevient H4/H5.

### C4 (mineure) — H12 sur un bloc isolé est **vide**

```lean
theorem singleBlock_bound_is_vacuous (ρ : ℂ) :
    ∃ C, 0 < C ∧ ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ ≤ C
```

Toute borne à `C` libre sur un unique bloc est satisfaite par tout `ρ`. Seule une borne
**uniforme le long de la tour** a du contenu — et c'est exactement `TowerTransportBounded`,
déjà traitée par `Round26DS`. H12 n'est pas une hypothèse nouvelle : c'est DS.

---

## §4 — Séparation de type : quels objets portent réellement de l'information ζ ?

Expérience `zeta_content_separation.py`, 300 vrais zéros (`mpmath`, 30 décimales),
200 points de Gram.

| | objet | mesure | verdict |
|---|---|---|---|
| E6 | rayon de tour `‖Q_n(ρ)‖` sur 300 vrais zéros | **constant = 1**, à 1e-20 | **d-FIDÈLE** — ne distingue aucun zéro d'un autre |
| E7 | lift entier `S_n = N(g_n) − n − 1` | `S_n ∈ {−1, 0, +1}`, 3 échecs de la loi de Gram : `n = 126, 134, 195` | **ζ-PORTEUR** — varie alors que `d = 0` partout |
| E8 | contrôle : même lift sur une suite lissée sans ζ | **constant** | la fluctuation de E7 est bien portée par ζ |

Le premier échec de la loi de Gram à `n = 126` est la valeur classique connue : la mesure
est correcte.

**C'est la conclusion structurante du tour.** `S_n` prend plusieurs valeurs alors que `d`
est identiquement nul sur tous les zéros concernés : ce n'est donc **pas** une fonction de
`d`. H7 est la seule hypothèse du document maître dont les objets échappent à la classe
aveugle.

---

## §5 — PHASE A — La table d'audit complète

Légende : `V/F/?` vrai / faux / inconnu · `TS` = TARGET_STRENGTH.

| H | énoncé | statut réel | force | phase-safe | réflexion | ≡ d=0 ? | provenance indépendante | théorème existant | contre-modèle | expérience ? | Lean ? |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **H0** | factorisation complexe complète | REFUTED (confirmé) | > RH | **non** (impose `e^{-iγ log r}=1`) | — | plus forte que | aucune | — | contraint γ | non | non |
| **H1** | factorisation radiale par la classe | **TS par type** | = RH | oui | non | **oui** | aucune (A1) | `norm_twistedTower_ratio_eq_one_iff` | — | faite (E2) | fait (DT) |
| **H2** | isométrie partielle préservée | **TS par type** | = RH | oui | non | **oui** | aucune (A1) | `scalar_partialIsometry_iff` (DT) | — | faite (E2) | fait (DT) |
| **H3** | contractivité vraie-zéro | **TS par type** | = RH | oui | **oui** | **oui** | aucune (A1) | `scalarBlock_…_iff_critical` | — | faite (E2) | fait (DT) |
| **H4** | forme hermitienne positive invariante | **naïve : VIDE (C1)** ; restreinte ≡ H5 | = RH | oui | non | **oui** | aucune (A1) | `stateCoboundary_loop_forces_unit` | 20 000 formes : aucune solution | faite (E3) | fait (DT) |
| **H5** | quasi-factorisation / cobord borné | ≡ H4 (C2), **TS par type** | = RH | oui | non | **oui** | aucune (A1) | `stateCoboundary_loop_forces_critical` | — | faite (E3/E4) | fait (DT) |
| **H6** | borne d'énergie réfléchie | **TS par type** — `TowerRadialObservable` compilé | = RH | oui | **oui** (intégrée) | **oui** | aucune (A1) | `primeChannelEnergyBounded_imp_critical` (DR) | — | faite (E6) | fait (DT) |
| **H7** | lift entier d'argument | **OUVERTE — seule hors classe aveugle** | = RH (prémisse) | oui | oui | prémisse oui | **type ζ-porteur établi (E7/E8)** | `A_m = 2ΣW_n` | — | **faite (E7)** | pas encore |
| **H8** | défaut de projecteur nul | ≡ H2 | = RH | oui | non | **oui** | aucune | `scalar_partialIsometry_iff` | — | faite (E2) | fait (DT) |
| **H9** | défaut borné sous itération | ≡ H12/DS | = RH | oui | non | **oui** | aucune | `boundedTransport_forces_critical_line` | — | faite (E2) | fait (DS) |
| **H10** | coefficient matriciel borné | ≡ DS | = RH | oui | non | **oui** | aucune | `towerTransportBounded_is_towerRadial` | — | faite (E2) | fait (DT) |
| **H11** | positivité de type Schwarz | = **critère de Weil** (§6) | = RH | oui | oui | **oui** | classique, mais RH-équivalente | absent du dépôt | — | non | non |
| **H12** | borne unilatérale + constante | **bloc isolé : VIDE (C4)** ; famille cofinale = DS | = RH | oui | oui | **oui** | aucune | `singleBlock_bound_is_vacuous` | — | faite (E2) | fait (DT) |
| **H13** | boucles / rayon spectral | **rayon spectral RÉFUTÉ (C3)** ; reste ≡ H4 | = RH | oui | non | **oui** | aucune | `nilpotent_offDiagonal_transition` | **oui, compilé** | faite (E2/E4) | fait (DT) |

---

## §6 — Recherche historique (section VIII de la mission) — résultat NÉGATIF, certifié

Balayage de 281 modules Lean sur le vocabulaire demandé :

```text
Isometr           1   (Mathlib, PerronPort/ZetaBounds — sans rapport)
Unitar            0
Hermitian         0
PosSemidef        0
Adjoint           0
Holonomy          0
Matrix            0   (avant ce tour)
rankOne           0
Gram             ~    (fenêtres de sommation, pas de matrice de Gram)
Coboundary       96   (cobord grammatical χ₃ — pas un cobord de transport)
def *Bounded      2   → TowerTransportBounded, PrimeChannelEnergyBounded (les deux connues)
```

**Aucune brique opératorielle n'a jamais été obtenue puis abandonnée sous un autre
vocabulaire.** Il n'y a rien à récupérer : H2, H4, H8, H10, H11, H13 n'ont jamais existé
dans le dépôt, sous aucun nom.

### Le point le plus important de cette section — H11

H11 demande « une matrice de Gram ou un noyau positif construit simultanément depuis Euler,
la réflexion/FE et χ₃, pour lequel Cauchy-Schwarz impose une contraction ». Cet objet
**existe en mathématiques**, il porte un nom, et il est classique : c'est la **forme
quadratique de la formule explicite de Weil**. Sa positivité (« positivité de Weil ») est
une **équivalence classique de RH**, tout comme le critère de Li (`λ_n ≥ 0`), dont le Tour
10R avait déjà noté qu'il est absent du dépôt.

Donc : H11 n'est pas une piste inexplorée. C'est la reformulation la plus étudiée de RH
depuis 1952. La classer `CANDIDATE_CAUSE` serait une erreur d'audit — elle est
`TARGET_STRENGTH`, et son statut de « mécanisme vers H3/H4/H6 » doit être retiré.

---

## §7 — Les gates, appliquées

| gate | résultat |
|---|---|
| **G1 type** | Les quatre transitions sont une **catégorie à deux états**, pas une algèbre. Aucun caractère `M₂(ℂ) → ℂ` n'a été utilisé. Les boucles employées sont **réelles** (E4 : 11 109 blocs sur les vrais premiers), non inventées. |
| **G2 phase** | H0 viole la gate (impose `e^{-iγ log r} = 1`) — confirmé. H1–H13 la passent : E2 mesure `depends_on_phase = false` partout. |
| **G3 radial** | Le contrôle radial est **abandonné** comme réfutateur (10CY-R). Remplacé par le contrôle **vertical**, licite, et compilé. |
| **G4 réflexion** | Systématiquement testée. Elle affaiblit réellement H3/H12 (`x ≤ 1` + `x⁻¹ ≤ 1` ⇒ `x = 1`) mais ne change pas leur type : la prémisse reste `TowerRadialObservable`. |
| **G5 circularité** | **Échec pour H1–H6, H8–H13** — et pas par extension : par type (A1/A2). |
| **G6 provenance** | Aucun premier théorème amont. Ingrédient consommé : **aucun**. |
| **G7 contre-modèles** | C1 (H4 naïve vide), C3 (H13 spectral) sont des contre-modèles nouveaux, exacts. Les no-go historiques (REST, congrArg, M^Z=M) restent respectés. |
| **G8 Lean** | 9 théorèmes compilés, 0 sorry, 0 admit, axiomes standards, `FULL_BUILD_EXIT = 0`. |

---

## §8 — Réponse à la question scientifique centrale (section XI de la mission)

> « Quelle propriété obligatoire d'un VRAI zéro interdit à la représentation analytique de
> transformer une isométrie partielle arithmétique en une dilatation non isométrique ? »

**La question, telle que posée, n'a pas de réponse — parce que sa prémisse est fausse.**

Il n'existe pas de « représentation analytique » construite depuis un vrai zéro. Ce qui
existe est `ρ ↦ p^{-(ρ-1/2)}`, une formule fermée qui accepte n'importe quel nombre complexe
et n'a jamais consulté `ζ`. « Vrai zéro » n'est pas une hypothèse consommée par cet objet :
c'est une étiquette posée à côté de lui.

Reformulation correcte, et c'est le vrai programme :

```text
CONSTRUIRE une réalisation dont la valeur DÉPEND de la suite réelle des zéros,
puis montrer qu'elle réalise le transport de tour.
```

C'est exactement `IntrinsicZeroTransport` + `RealizesTowerTransport` de `Round26DS`, dont
le document maître dit déjà qu'ils sont les deux seules étapes restantes. Le présent tour
ajoute la raison **pour laquelle** aucun raffinement algébrique ne les remplacera : le
collapse rang-1.

### La condition d'échappement, nommée

Pour que la structure matricielle contribue quoi que ce soit, la réalisation doit être
**non scalaire** : le côté zéro doit fournir **au moins deux coordonnées réelles
indépendantes par bloc**. Le dépôt possède exactement une famille d'objets qui en fournit
et qui est ζ-portée (E7) : le couple `(N(T), N₀(T))`, le lift `S_n`, `W`.

C'est la justification exacte de la **repriorisation de H7**.

---

## §9 — Repriorisation

```text
AVANT (docs/RH_Hypotheses.md §12)          APRÈS (Tour 10DA)

PRIORITY_1  H2, H4, H6                     H7      seule hypothèse ζ-portée
PRIORITY_2  H3, H5                         ——      H1-H6, H8-H13 : TS par type
PRIORITY_3  H7                             REFUTED H0 ; H4-naïve ; H13-spectral
REFUTED     H0                             RETIRÉ  H11 = positivité de Weil (classique)
```

La repriorisation ne se fonde pas sur la force logique (elles sont toutes équivalentes à
`d = 0`) mais sur le **type** : H7 est la seule dont les objets peuvent recevoir une preuve
consommant de l'information ζ.

**Réserve explicite, à ne pas perdre** : la prémisse propre de H7 (`A_m` borné, `W = 0`)
reste elle-même équivalente à RH. H7 n'est pas plus faible que les autres. Elle est
seulement la seule qui soit *attaquable* par des moyens analytiques.

---

## §10 — État final

```text
H0_FACTORISATION_COMPLEXE          = REFUTED_AS_TERMINAL_TARGET   (confirmé ; viole G2)
H1_FACTORISATION_RADIALE           = TARGET_STRENGTH_BY_TYPE
H2_PARTIAL_ISOMETRY                = TARGET_STRENGTH_BY_TYPE      (collapse compilé)
H3_TRUE_ZERO_CONTRACTIVITY         = TARGET_STRENGTH_BY_TYPE
H4_POSITIVE_HERMITIAN_INVARIANCE   = REFUTED (forme naïve, VIDE) / ≡ H5 (forme restreinte)
H5_BOUNDED_QUASI_FACTORIZATION     = TARGET_STRENGTH_BY_TYPE      (≡ H4 ≡ H13)
H6_REFLECTED_ENERGY_BOUND          = TARGET_STRENGTH_BY_TYPE      (TowerRadialObservable compilé)
H7_ARGUMENT_LIFT_DIFFERENTIAL_WELD = OPEN / PRIORITY_1            (seul objet ζ-porteur)
H8_PROJECTOR_DEFECT_ZERO           = ≡ H2
H9_PROJECTOR_DEFECT_BOUNDED        = ≡ DS
H10_BOUNDED_MATRIX_COEFFICIENT     = ≡ DS
H11_SCHWARZ_POSITIVITY             = TARGET_STRENGTH (= positivité de Weil, classique)
H12_ONE_SIDED_BOUND                = VIDE sur un bloc / ≡ DS sur la tour
H13_LOOP_RELATIONS                 = REFUTED (rayon spectral) / ≡ H4 (diagonale)

DT_COMPILES                        = true   (0 sorry, 0 admit, aucun axiome nouveau)
FULL_BUILD                         = true   (exit 0, 0 error, 0 sorryAx)
RANK_ONE_SCALAR_COLLAPSE_PROVED    = true
TOWER_IS_ZETA_FREE                 = true   (grep : 0 fichier commun)
ZETA_CARRYING_OBJECT_IDENTIFIED    = true   (lift d'argument S_n, E7/E8)
INDEPENDENT_D_CONSTRAINT_FOUND     = false
RIEMANN_HYPOTHESIS_PROVED          = false
```
