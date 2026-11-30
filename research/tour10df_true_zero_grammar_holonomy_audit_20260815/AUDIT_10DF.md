# Tour 10DF — audit `TRUE_ZERO_TO_PRIME_HOLONOMY_REALIZATION`

```text
TDD_TARGET_STATUS       = REEVALUATION_IN_PROGRESS
CURRENT_MINIMAL_CANDIDATE = TRUE_ZERO_LOOP_POWER_BOUNDED
RIEMANN_HYPOTHESIS_PROVED = false
```

> **Note rétrospective (Tour 10DG).** Ce rapport a été écrit sous le verrou
> `docs/RH_TARGET_LOCK.md`, depuis SUPPRIMÉ. Plus aucune cible n'est verrouillée : les
> mentions ci-dessous de « cible canonique », de `CANONICAL_TARGET_ID` ou d'une règle de
> changement de cible sont HISTORIQUES et n'ont plus force normative. Les faits
> mathématiques et les résultats compilés du rapport restent valides.

## Étape 0 — compilation du squelette canonique

`Round26EATrueZeroGrammarHolonomyTarget` compilait déjà tel quel à
`e52da3236d7f2118aed286038d8d399f540d1d76`. Aucune correction de formalisation n'a été
nécessaire ; aucune des huit interdictions de l'étape 0 n'a eu à être approchée.

## Étape 1 — l'actif premier concret : TROUVÉ (issue A)

`PrimeGrammarHolonomyAsset` n'est plus une interface. L'objet concret est le signe de
potentiel de la grammaire mod 6.

| élément | énoncé | fichier | commit d'origine |
|---|---|---|---|
| `grammarPotentialV2 s = if s = 5 then 1 else 0` | définition | `RhGapCriterion/ScaleRigidity.lean:22` | historique Round 15/19 |
| `grammarCrossV2 s t = if s = t then 0 else 1` | définition | `RhGapCriterion/ScaleRigidity.lean:25` | historique Round 15/19 |
| `phi n = grammarPotentialV2 (p n % 6)` | définition | `Round26DFChebyshevGrammarWelding.lean:76` | Round 26DF |
| `sigma n = 1 - 2 * phi n` | définition | `Round26DFChebyshevGrammarWelding.lean:82` | Round 26DF |
| `sigma_mul_self` | `sigma n * sigma n = 1` | `Round26DF:147` | Round 26DF |
| `one_sub_two_cross_eq_sigma_mul` | `1 - 2*cross n = sigma n * sigma (n+1)` (hyp. `2 ≤ n`) | `Round26DF:153` | Round 26DF |
| **`prod_one_sub_two_cross`** | `∏_{n ∈ Ico M N} (1 - 2*cross n) = sigma M * sigma N` (hyp. `2 ≤ M`, `M ≤ N`) | `Round26DF:165` | Round 26DF |
| `abs_prod_one_sub_two_cross` | `|∏_{Ico M N} (1 - 2*cross n)| = 1` | `Round26DF:180` | Round 26DF |
| `abs_sigma` | `|sigma n| = 1` | `Round26DJChi3WalshCompression.lean:94` | Round 26DJ |
| `sigma_eq_one_or_neg_one` | `sigma n = 1 ∨ sigma n = -1` | `Round26DJ:88` | Round 26DJ |
| `chi3_natCast_p_eq_sigma` | `chi3 (p n) = sigma n` (hyp. `2 ≤ n`) | `Round26DLChi3CharacterBridge.lean:90` | Round 26DL |

Axiomes : `[propext, Classical.choice, Quot.sound]` pour tous. Aucune hypothèse RH, aucune
hypothèse de bornitude, aucune hypothèse zéro.

`prod_one_sub_two_cross` **est** la rigidité d'holonomie grammaticale finie demandée :
sur tout intervalle arithmétique fini `[M, N)`, le transport grammatical télescope
exactement en ses deux bords, donc son module vaut exactement `1` — identité exacte, pas
une borne asymptotique.

Chaîne complète vers `unit_norm_from_finite_holonomy` :

```text
grammarPotentialV2 (p n % 6) ∈ {0,1}
→ sigma n = 1 - 2*phi n ∈ {+1,-1}          (sigma_mul_self / sigma_eq_one_or_neg_one)
→ |sigma n| = 1                            (abs_sigma)
→ ‖(sigma n : ℂ)‖ = 1                      (Complex.norm_real ∘ Real.norm_eq_abs)
```

Instanciation compilée (nouvelle, Round26EA §2) :

```lean
def primeGrammarSigmaAsset : PrimeGrammarHolonomyAsset where
  H := fun n => (sigma n : ℂ)
  unit_norm_from_finite_holonomy := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sigma n]
```

`PRIME_HOLONOMY_CONCRETE_OBJECT = RhGap.primeGrammarSigmaAsset` — **résultat A**, pas B.

Le support est bien commun et non appariant : compilé dans le même module,

```lean
theorem twistedTowerCharacter_eq_asset_mul (n : ℕ) (ρ : ℂ) :
    twistedTowerCharacter n ρ = primeGrammarSigmaAsset.H n * towerCharacter (p n : ℝ) ρ := rfl
```

L'actif premier est littéralement le facteur grammatical du cocycle tordu, sur le même
indice `n` de la tour première `p n`. Aucun appariement `p_n ↔ γ_n` n'intervient.

> **CORRECTIF Tour 10DG.** Ce théorème ne suffit PAS à établir
> `PRIME_POWER_SUPPORT_PROVED = true`, comme ce rapport l'avait annoncé. Il ne porte que
> sur le premier SIMPLE `p n` ; il ne dit rien des étages `p^m` avec `m ≥ 2`, des
> contributions de von Mangoldt, ni du repliement des étages supérieurs. Statut corrigé :
>
> ```text
> support par intervalle d'indices premiers : PROUVÉ (prod_one_sub_two_cross)
> support par étages p^m, m ≥ 2             : NON PROUVÉ
> PRIME_POWER_INTERVAL_SUPPORT_PROVED       = false
> ```

## Étape 2 — le transport true-zero : ABSENT du corpus

Recherche exhaustive : `git log --all` (1625 commits), toutes les refs
(`main`, `worktree-agent-a65b7102a48cf743b`, `origin/main`, `stash`, 3 tags), tous les
fichiers `.lean` supprimés (`--diff-filter=D` : 9 fichiers, tous P4Port/Hadamard/énergie,
aucun holonomie/transport/tour), `formalization/`, `research/`, `docs/`.

`git log --all -S "RealizesPrimeHolonomy"` → uniquement `43e166b2` (hier).
`git log --all -S "grammarHolonomy"` → aucun résultat.
`git log --all -S "TRUE_ZERO_TO_PRIME_HOLONOMY"` → uniquement `43e166b2`, `e52da323`.

### Ce qui existe réellement côté vrai zéro

Objets qui consomment authentiquement `riemannZeta ρ = 0` (non-exhaustif, les plus
proches de la cible) :

| théorème | conclusion | type de sortie |
|---|---|---|
| `meromorphicOrderAt_grammarCombinedChannel_zero` (`Round26DM`) | ordre `-1` du canal grammatical combiné en `ρ` | entier (`WithTop ℤ`) |
| `meromorphicOrderAt_neg_logDeriv_zeta_mul_eq_neg_one` (`Round26DK:65`) | pôle exactement simple, pas de compensation par `F` | entier |
| `meromorphicOrderAt_combined_m_one_level_eq_neg_one` (`Round26DM:147`) | l'étage `m = 1` porte le pôle | entier (conditionnel `hsplit`/`hTail`) |
| `zetaZeroMultiplicity_pos`, `residue_neg_logDeriv_riemannZeta_zero` | multiplicité / résidu | entier / scalaire |
| `smoothed_riemann_explicit_formula` (`Round26DQ`) | formule explicite inconditionnelle | identité réelle globale |
| `primeGapMidpointError_eq_left_right_rest` (`Round26DF:194`) | seconde décomposition côté zéros | identité réelle, hyp. `ρ.re ≠ 1/2` |

### Le fait négatif exact

Recensement de TOUTES les définitions du corpus de type `(n : ℕ) (ρ : ℂ) → ℂ` :

```text
LiZeroSideAmplification.lean:169   liZeroTerm n ρ = 1 - liBase ρ ^ n
Round26DNTwistedTowerCocycle:98    twistedTowerCharacter n ρ = sigma n * towerCharacter (p n) ρ
Round26DRReflectedPairEnergy:74    reflectedPairEnergy n ρ            (à valeurs ℝ)
```

Aucune n'a `riemannZeta ρ = 0` dans ses hypothèses : les trois sont définies pour tout
`ρ : ℂ`. Symétriquement, aucun théorème consommant `riemannZeta ρ = 0` ne produit une
famille indexée par l'étage `ℕ` de la tour.

```text
TRUE_ZERO_TRANSPORT_CONSTRUCTED = false
```

Ce n'est PAS un verdict de non-dérivabilité (cf. `rh_tour10da_tower_is_zeta_free`,
`rh_detector_doctrine_overapplied`) : une absence au `grep` prouve « non implémenté »,
jamais « impossible ». C'est un constat d'état du dépôt.

> **PRÉCISION Tour 10DG (après `41db1ed4`).** La portée exacte de ce constat est : aucune
> famille **indexée par l'étage `ℕ` de la tour** ne consomme `riemannZeta ρ = 0`. Il ne dit
> rien des réalisations à paramètre CONTINU, et il ne faut pas le lire comme « aucun
> transport true-zero n'existe ».
>
> `Round26CXTowerCarrierBridge.towerMode_eq_normalized_zeroRow` EST une réalisation
> true-zero : pour `ρ` vrai zéro non trivial, le mode de base de la tour est exactement le
> terme de zéro de Perron normalisé par `x^(1/2)`. Elle porte sur `u : ℝ`, pas sur `n : ℕ`,
> d'où sa non-apparition dans le recensement ci-dessus.
>
> Vérification de sa portée : la preuve se réduit à `nontrivialZeroResidueTerm_eq_coeff_mul_cpow`
> puis à de l'algèbre de `cpow`/`exp`. L'hypothèse de zéro n'y entre que par le sous-type,
> qui fournit `reflectedRowCoeff ρ`. C'est donc une IDENTITÉ exacte, pas une contrainte sur
> `d` — même statut que les objets transportés par `congrArg` du réaudit 10CY. Le compagnon
> `zeroRow_contactRatio_eq_one_iff_critical_line` est explicitement un DÉTECTEUR (`↔ Re ρ = 1/2`).
>
> Cela ne réduit pas la valeur de CX : c'est une soudure réelle à composer, et
> `docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md` l'inventorie à juste titre comme point de
> départ obligatoire de la provenance.

## Étape 3–4 — soudure et support commun

La soudure exigée est bien celle de `Round26EA` :

```text
∃ u, (∀ n, ‖u n‖ = 1) ∧ ∀ n, Tr.T n = u n * H n        RealizesPrimeHolonomyUpToUnitPhase
∀ n, ‖Tr.T n‖ = ‖twistedTowerCharacter n ρ‖             RealizesHarmonicTowerModulus
```

Aucune tentative de forcer `exp(-i γ log P)` à coïncider avec une phase grammaticale n'a
été faite. Le support commun est `p n` (identité `twistedTowerCharacter_eq_asset_mul`,
`rfl`).

## Étape 5 — le DAG exact et la PREMIÈRE flèche absente

```text
riemannZeta ρ = 0
  ↓                                                     MISSING          ← flèche unique
IntrinsicZeroTransportCore  (avec les deux réalisations)
  ↓ RealizesPrimeHolonomyUpToUnitPhase                  COMPILED_EXISTING (def, Round26EA:56)
  ↓ primeGrammarHolonomyAsset_bounded                   COMPILED_EXISTING (Round26EA:47)
  ↓ bounded_of_primeHolonomyRealization                 COMPILED_EXISTING (Round26EA:67)
TowerTransportBounded Tr.T
  ↓ RealizesHarmonicTowerModulus                        COMPILED_EXISTING (def, Round26EA:61)
TowerTransportBounded (twistedTowerCharacter · ρ)       COMPILED_EXISTING (Round26EA:106-116)
  ↓ boundedTransport_forces_critical_line               COMPILED_EXISTING (Round26DS:81)
Re ρ = 1/2
  ↓                                                     COMPILED_EXISTING (Round26EA:98)
RiemannHypothesis
```

Tout l'aval est compilé. La flèche `MISSING`, unique et la plus en amont, est :

```text
FIRST_MISSING_ARROW
  amont : ZetaZeroMultiplicity.IsNontrivialZetaZero ρ  /  riemannZeta ρ = 0
  aval  : RhGap.RealizesPrimeHolonomyUpToUnitPhase Tr RhGap.primeGrammarSigmaAsset.H
          conjointement avec
          RhGap.RealizesHarmonicTowerModulus Tr ρ
```

## Certification du contenu exact de la flèche (nouveau, compilé)

Pour nommer la flèche sans spéculer, son contenu a été CALCULÉ en Lean plutôt qu'asserté.
Trois théorèmes neufs, `0 sorry`, `0 admit`, axiomes standard uniquement :

```lean
theorem exists_realization_iff_unit_tower (A : PrimeGrammarHolonomyAsset) (ρ : ℂ) :
    (∃ Tr, RealizesPrimeHolonomyUpToUnitPhase Tr A.H ∧ RealizesHarmonicTowerModulus Tr ρ)
      ↔ ∀ n, ‖twistedTowerCharacter n ρ‖ = 1

theorem trueZeroPrimePowerIntervalRealization_asset_independent (A B) :
    TrueZeroPrimePowerIntervalRealization A ↔ TrueZeroPrimePowerIntervalRealization B

theorem trueZeroPrimePowerIntervalRealization_iff_rh (A) :
    TrueZeroPrimePowerIntervalRealization A ↔ RiemannHypothesis
```

### Lecture scientifique — ce que cela dit et ne dit pas

CLASSIFICATION : `DETECTOR_EQUIVALENCE` + certification de contenu.

Ce n'est pas en soi une réfutation : une équivalence à RH ne dit rien de la provenance
(`rh_detector_doctrine_overapplied`). Ce qu'elle mesure, en revanche, a bien conduit à
rétrograder EA au Tour 10DG — non parce qu'il est équivalent à RH, mais parce que
`asset_independent` montre que son énoncé ne consomme rien de la grammaire.

Ce que cela établit, en revanche, est un fait de **provenance**, exactement la question
que pose la `Gate de provenance` :

1. La cible ne consomme de l'actif premier QUE `‖H n‖ = 1`. Le théorème
   `..._asset_independent` le prouve : deux actifs quelconques de module unité donnent la
   même proposition. Le quotient par la phase unitaire annule intégralement le contenu
   grammatical — `sigma`, `chi3`, le télescopage `prod_one_sub_two_cross`, les secteurs,
   la structure mod 6 : rien de tout cela n'entre dans l'énoncé.
2. Par conséquent, la formulation courante de la flèche manquante est littéralement
   `∀ n, ‖twistedTowerCharacter n ρ‖ = 1`, c'est-à-dire précisément l'objet que la
   `Gate de provenance` interdit d'importer comme prémisse indépendante.

Autrement dit : la chaîne aval est saine et complète, l'actif premier est concret et
réel, mais **la formulation actuelle de la soudure ne transporte aucune information
grammaticale**. Toute preuve future de la flèche devra donc tirer sa force d'ailleurs que
de la structure de `A` — ou la formulation de la soudure devra faire dépendre `u n` de
quelque chose que l'actif contraint (ce qui, sous le verrou actuel, n'est pas une
autorisation de modifier la cible mais une observation sur la difficulté restante).

## Étape 6 — fermeture

Non atteinte. `TrueZeroPrimePowerIntervalRealization primeGrammarSigmaAsset` n'est pas
démontré ; par `..._iff_rh`, le démontrer est exactement démontrer RH.

```text
TRUE_ZERO_PRIME_POWER_INTERVAL_REALIZATION_PROVED = false
RIEMANN_HYPOTHESIS_PROVED = false
```
