# Tour 10DG — objet de clôture MINIMAL par TDD

```text
TDD_TARGET_STATUS         = REEVALUATION_IN_PROGRESS
CURRENT_MINIMAL_CANDIDATE = TRUE_ZERO_LOOP_POWER_BOUNDED
RIEMANN_HYPOTHESIS_PROVED = false
```

Aucune cible n'est verrouillée. Ce rapport est révisable dès qu'un objet plus faible ou
plus simplement prouvable est trouvé.

Module : `formalization/rh_gap_criterion/RhGapCriterion/Round26EBTrueZeroLoopPowerBounded.lean`.

## 1. Correction du graphe de build

`Round26EA` n'était pas importé par `RhGapCriterion.lean`. Le `lake build` du target par
défaut ne le construisait donc pas par dépendance ; seul un build ciblé le compilait. Toute
certification antérieure du type « FULL_BUILD certifie EA » était fausse.

`Round26EA` (conservé comme module historique / expérience TDD) et `Round26EB` sont
désormais dans le graphe racine.

```text
avant : lake build → 8910 jobs, EA absent du graphe
après : lake build → 8912 jobs, EA et EB inclus
FULL_BUILD_INCLUDES_MODULE = true
```

## 2. Le candidat, tel que demandé

```lean
def LoopPowerBoundedAt (M N : ℕ) (ρ : ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ ^ k ≤ C

def TrueZeroLoopPowerBounded (M N : ℕ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → ¬ IsTrivialZetaZero ρ → ρ ≠ 1 → LoopPowerBoundedAt M N ρ
```

Bloc premier fixe certifié, indépendant de `ρ` : `[2, 4)`, soit `p 2 = 5` et `p 4 = 11`.

```text
loopBlock_same_state           p 2 % 6 = p 4 % 6          chemin grammatical FERMÉ
loopBlock_interval_holonomy    ∏_{Ico 2 4} (1-2·cross n) = 1   via prod_one_sub_two_cross
loopBlock_spectral_nontrivial  1 < p 4 / p 2
```

## 3. Clôture compilée jusqu'à `RiemannHypothesis`

Réutilise exclusivement le corpus déjà compilé :

```text
cofinal_pow_bounded_norm_le_one                     → ‖ratio‖ ≤ 1
reflectConjZero                                     → le réfléchi est un vrai zéro
Round26DU.reflection_oneSided_norm_forces_critical  → ρ.re = 1/2
```

Théorèmes de clôture :

```text
trueZeroLoopPowerBoundedCofinal_forces_rh
trueZeroLoopPowerBounded_forces_rh
trueZeroLoopPowerBounded_canonicalBlock_forces_rh
trueZeroRightHalfPlane_forces_rh
```

Une seule direction de bornitude suffit : la réflexion fournit l'autre moitié. Là où
`Round26DU.loopHolonomy_bounded_forces_critical` consomme les DEUX bornes (`z` et `z⁻¹`)
sur un `ρ` isolé, la quantification sur tous les vrais zéros permet de n'en garder qu'une.
C'est le seul échange effectué.

## 4. Réductions successives, toutes compilées

```text
R1  ∀ k, x^k ≤ C          →  exposants COFINAUX seulement, et C sans contrainte de signe
                             cofinal_pow_bounded_norm_le_one
                             (strictement plus général que loopHolonomy_bounded_norm_le_one,
                              qui exige 0 ≤ x et la majoration à TOUS les exposants)

R2  puissances bornées    ↔  ‖ratio‖ ≤ 1
                             loopPowerBoundedAt_iff_norm_le_one
                             le quantificateur sur k et la constante C ne portent rien

R3  ‖ratio‖ ≤ 1           ↔  1/2 ≤ ρ.re                        (pour M < N)
                             loopPowerBoundedAt_iff_half_le_re
```

### Conséquence — le noyau irréductible

```lean
def TrueZeroRightHalfPlane : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → ¬ IsTrivialZetaZero ρ → ρ ≠ 1 → 1 / 2 ≤ ρ.re

theorem trueZeroLoopPowerBounded_iff_rightHalfPlane {M N} (hMN : M < N) :
    TrueZeroLoopPowerBounded M N ↔ TrueZeroRightHalfPlane
```

Le candidat de boucle **est** la moitié classique de RH. Ni la tour, ni la grammaire, ni la
boucle, ni le bloc n'apparaissent dans son contenu : le module radial `(p N / p M)^(-d)` ne
lit que `d`. `trueZeroRightHalfPlane_forces_rh` ne prend aucun bloc en argument.

**C'est le résultat TDD du tour.** La forme sous laquelle la cible doit être écrite est
`TrueZeroRightHalfPlane`. Le bloc premier et sa boucle appartiennent entièrement au côté
PROVENANCE — ils ne contribuent rien à la clôture.

## 5. Comparaison de force et de simplicité

### Force

Toutes compilées :

```text
RiemannHypothesis                        → TrueZeroLoopPowerBounded    (_of_rh)
TowerTransportBounded (∀ vrais zéros)    → TrueZeroLoopPowerBounded
TrueZeroPrimePowerIntervalRealization A  → TrueZeroLoopPowerBounded
SymmetricPrimeChannelRegularityBudget    → TrueZeroLoopPowerBounded
PrimeChannelRegularityBudget + strip     → TrueZeroLoopPowerBounded
TrueZeroLoopPowerBounded (M<N)           ↔ RiemannHypothesis
```

L'objet est `≤` en force à tous les candidats antérieurs. Au niveau `∀ vrais zéros`, tout
ce qui ferme RH lui est équivalent — inévitable, et ce n'est pas un défaut.

### Simplicité — la mesure exacte

La réduction réelle se lit sur le prédicat PONCTUEL, où les deux objets ont une forme
close :

```text
Round26DX  TowerTransportBounded ρ    ↔  ρ.re = 1/2       (égalité)
Round26EB  LoopPowerBoundedAt M N ρ   ↔  1/2 ≤ ρ.re       (inégalité)

loopPowerBounded_is_exactly_half_of_towerBound
```

Le candidat est **exactement la moitié** de la condition de couronne. C'est toute la
réduction, et il n'y en a pas d'autre.

```text
STRICTLY_WEAKER_THAN_FULL_TOWER_BOUND = true
  loopPowerBoundedAt_of_towerTransportBounded       DS/DX → EB
  loopPowerBoundedAt_not_towerTransportBounded      réciproque FAUSSE, contre-modèle ρ = 1
```

Le contre-modèle `ρ = 1` compare les PRÉDICATS ponctuels ; il ne porte sur aucun vrai zéro
et ne dit rien de RH.

### Comparaison de provenance

| candidat | clôture | provenance | commentaire |
|---|---|---|---|
| `TowerTransportBounded` (DS/DX) | compilée | ouverte | contrôle uniforme sur TOUTE la tour |
| boucle bilatérale (DU) | compilée | ouverte | deux bornes, `ρ` isolé |
| `PrimeChannelRegularityBudget` (DY) | compilée | ouverte | plus analytique et global |
| `TrueZeroPrimePowerIntervalRealization` (EA) | compilée | dégénérée | `asset_independent` : n'utilise que `‖H n‖ = 1` |
| **`TrueZeroRightHalfPlane` (EB)** | **compilée** | **ouverte** | le plus faible et le plus simple ; ne mentionne aucune structure |

## 6. Correctif : `PRIME_POWER_SUPPORT_PROVED`

Le Tour 10DF rapportait `true` sur la foi de `twistedTowerCharacter_eq_asset_mul`. C'était
trop fort : ce théorème ne porte que sur le premier SIMPLE `p n`.

```text
support par intervalle d'indices premiers : PROUVÉ (prod_one_sub_two_cross)
support par étages p^m, m ≥ 2             : NON PROUVÉ
PRIME_POWER_SUPPORT_PROVED                = false
```

## 7. La flèche de provenance, unique

```text
PROVENANCE_ARROW
  amont : riemannZeta ρ = 0   (ρ non trivial, ρ ≠ 1)
  aval  : 1/2 ≤ ρ.re
```

Sous forme équivalente, si l'on veut y faire entrer la grammaire :

```text
riemannZeta ρ = 0  +  holonomie finie de la boucle première [2, 4)
→ ‖twistedTowerCharacter 4 ρ / twistedTowerCharacter 2 ρ‖ ≤ 1
```

Les deux énoncés sont le même (`trueZeroLoopPowerBounded_iff_rightHalfPlane`). La seconde
forme n'est utile que si l'holonomie de boucle fournit réellement la borne — c'est
précisément ce qui reste à établir, et ce que §4 montre ne pas être acquis par la seule
structure de l'énoncé.

Contraintes : aucune égalité complexe exacte, aucune phase arbitraire par indice, aucun
appariement `p_n ↔ γ_n`.

## 8. Alignement avec `RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md` (`41db1ed4`)

Main a introduit, pendant ce tour, un inventaire normatif des soudures déjà compilées et une
règle « composition-first » : ne créer aucun objet avant d'avoir tenté la composition des
actifs existants. Le rôle de EB est explicitement **AVAL**.

Ce tour est cohérent avec cette correction, et la renforce :

```text
EB n'est PAS un nouvel objet de transport.
EB est le TEST AVAL minimal : il certifie que si une composition des actifs existants
fournit une non-amplification, la fermeture est déjà disponible.
```

Le résultat §4 est précisément ce dont la règle composition-first a besoin : il prouve que le
côté AVAL est saturé. `TrueZeroLoopPowerBounded ↔ TrueZeroRightHalfPlane` montre qu'aucune
réécriture supplémentaire de la cible ne peut aider, et que **tout l'effort restant est du
côté provenance** — ce que l'inventaire organise.

### Vérification de la portée de `Round26CX`

L'inventaire annonce `TRUE_ZERO_TO_TOWER_REALIZATION = COMPILED`. Vérifié directement :
`towerMode_eq_normalized_zeroRow` est bien indexé par un vrai zéro non trivial et identifie
le mode de base de la tour au terme de zéro de Perron normalisé.

Portée exacte : sa preuve se réduit à `nontrivialZeroResidueTerm_eq_coeff_mul_cpow` puis à de
l'algèbre `cpow`/`exp` ; l'hypothèse de zéro n'entre que par le sous-type. C'est donc une
IDENTITÉ, pas une contrainte sur `d`. Son compagnon
`zeroRow_contactRatio_eq_one_iff_critical_line` est explicitement un DÉTECTEUR.

C'est exactement ce que l'inventaire lui-même conclut, et il faut le conserver sous cette
forme :

```text
EXACT_COMMON_CONSTRAINTS_EXIST = true
aucun théorème compilé ne réduit encore indépendamment d = Re rho - 1/2 à 0
```

Le rapport 10DF a été corrigé en conséquence : son constat négatif ne portait que sur les
familles indexées par `ℕ`, et ne doit pas se lire « aucun transport true-zero n'existe ».

## 9. Correctif d'inventaire : deux soudures non taguées

`tests/test_rh_tower_grammar_chain_guard.py` (garde amont, `91dc6517`) échouait contre
`docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md` — le document et sa propre garde étaient en
désaccord. Défaut préexistant, indépendant de ce tour : le fichier local était byte-identique
à celui d'`origin/main`.

Cause : deux sections utilisaient une abréviation qui ne nomme pas le module.

```text
"**Round26DF / DI / DJ / DL**"        → Round26DL jamais nommé en toutes lettres
"**Round26CO puis CR-CS-CT-CU**"      → Round26CR-CU jamais nommé en toutes lettres
```

Les deux soudures existent réellement et sont compilées (`chi3_natCast_p_eq_sigma` pour DL ;
`thetaMellin_eq_primeDirichlet` / `psiMellin_eq_thetaMellin_add_primePowerCorrection` pour
la chaîne CR-CU). Ce n'est donc pas une garde à affaiblir : c'est l'inventaire qui omettait
de nommer deux modules qu'il inventorie. Corrigé en écrivant les noms en entier, sans rien
retirer.

C'est exactement l'objet de la règle de non-régression : un module non nommé dans
l'inventaire est un module qu'un tour ultérieur peut reconstruire sous un autre nom.

## 10. Migration des gardes documentaires

31 tests échouaient depuis `f64f2765`, qui a retiré l'architecture documentaire verrouillée.
Aucun n'était un échec scientifique : tous épinglaient le CARRIER d'un invariant, pas
l'invariant. Migrés vers l'autorité courante (`CLAUDE.md` + les trois maîtres), sans
restaurer aucun ancien document et sans rendre aucune garde vacuous.

| garde | ancien ancrage | nouvel ancrage | invariant préservé |
|---|---|---|---|
| `assert_foundation_archived_and_non_normative` | phrase de démotion globale | existence des deux générations d'archives + pointeur par document | le texte prédécesseur reste archivé, pas vivant |
| `assert_current_authorities_declared` | « les seules autorités stratégiques actives » (2 docs) | ordre de lecture des 4 docs + démotion explicite de `RH_EXPERIMENTS.md` | l'autorité active est déclarée et ordonnée |
| `assert_no_rh_closure_claim` | gates + prose | idem, **étendu** au rejet de `CANONICAL_TARGET_ID` / `CANONICAL_TARGET_STATUS = LOCKED` | aucune revendication RH, aucun re-verrouillage |
| `assert_terminal_success_criterion_still_open` | `## 16. Critère de réussite` | `TDD_TARGET_STATUS`, `RIEMANN_HYPOTHESIS_PROVED = false`, critères de conservation | l'obligation reste ouverte |
| `assert_current_canonical_sections_unique_and_ordered` | `## N.` littéraux | titres, uniques et ordonnés, `## <n>.` en regex | la structure du document maître ne dérive pas |
| `..._names_the_only_open_lock` | `LOI INDÉPENDANTE DE PASSAGE` | la flèche de provenance, énoncée et non revendiquée | une seule obligation ouverte, explicite |
| `..._publishes_e030_and_reaudits_10k_10l` | prose 10BA/10K/10L | ligne d'index E030 + pointeur snapshot byte-for-byte | un résultat publié n'est jamais perdu |

Deux points d'honnêteté :

- les chaînes `LOI INDÉPENDANTE DE PASSAGE`, `R11-DIRECTE = SORTIE TERMINALE LOCALE`,
  `famille 0 ne peut pas absorber le passage nul` et la prose de ré-audit `Tour 10K/10L`
  n'existent plus nulle part (`grep -rn` sur `docs/` et `research/`). Le ré-audit 10K/10L
  n'a **pas** été migré : inventer du texte documentaire pour satisfaire une garde serait
  exactement le mode de défaillance que cette suite existe pour empêcher.
- la numérotation des sections n'est plus épinglée littéralement, le document ayant été
  renuméroté par ce tour même (insertion de « Correction du graphe de build »).

Non-vacuité vérifiée par mutation — chaque mutation fait bien échouer la garde attendue,
et les documents sont restaurés à l'identique après essai :

```text
RIEMANN_HYPOTHESIS_PROVED = true                    → échec (gardes de clôture)
ajout de CANONICAL_TARGET_ID / LOCKED               → échec (garde anti-verrou)
suppression de la ligne d'index E030                → échec (garde de préservation)
suppression de la flèche de provenance              → échec (garde d'obligation ouverte)
```

## 11. Certification

```text
MINIMAL_CLOSURE_COMPILES   = true
FULL_BUILD_INCLUDES_MODULE = true   (lake build, 8912 jobs)
SORRY_COUNT                = 0
ADMIT_COUNT                = 0
NEW_AXIOMS                 = aucun  ([propext, Classical.choice, Quot.sound])
RIEMANN_HYPOTHESIS_PROVED  = false
```
