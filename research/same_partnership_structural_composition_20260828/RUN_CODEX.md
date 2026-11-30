# Codex collaboration prompt — same-partnership structural composition TDD

## Mission

Continuer immédiatement le TDD de clôture RH sur `main`, en remplaçant le socket conditionnel comme SUJET de recherche par l’objet déjà présent dans le contexte fully-aligned :

```lean
X.partnership : RhGap.CanonicalLocalizedZeroPrimePartnership T
```

Le but n’est PAS de créer une nouvelle propriété scientifique, un nouveau producteur, une nouvelle branche ou une nouvelle hypothèse.

Le but est de tester jusqu’au bout la composition des rigidités déjà compilées du **même partenariat**, sur le **même `X.zero`**, le **même `X.block`**, la **même capture**, les **mêmes carriers** et le **même premier retour**.

La sémantique autoritative est maintenant :

- `docs/RH_STRATEGIE_SEMANTIQUE.md`
- `docs/RH_STRATEGIE_MATHEMATIQUE.md`

Les lire AVANT tout code.

## Invariants de collaboration

- travailler uniquement sur `main` ;
- ne jamais reset/revert/force-push ;
- conserver tout changement collaborateur ;
- re-fetch/rebase/merge proprement si `origin/main` avance ;
- aucune branche de livraison ;
- aucun changement scientifique à la marge ;
- corrections tactiques Lean marginales autorisées seulement si sémantiquement équivalentes.

## Interdictions absolues

Ne jamais utiliser comme prémisse ou champ :

```text
FirstReturnMemberSensitiveFidelity
orientedFidelitySurface
RiemannHypothesis
Re rho = 1/2
ActualGrammarReversalNaturality / R12
common contact
right-half count = 0
unitarity
normality
self-adjointness
```

Ne créer :

- aucun nouvel axiome ;
- aucun `sorry` ;
- aucun `admit` ;
- aucun nouveau zéro synthétique ;
- aucune nouvelle contrainte scientifique ;
- aucune nouvelle route analytique.

## Point de départ compilé

Le replay précédent a certifié techniquement :

```text
LEAN_VERSION = 4.31.0
MATHLIB_VERSION = v4.31.0
TANGENT_CONTACT_GEOMETRY_COMPILES = true
CONTACT_BETA_WELD_COMPILES = true
QUARTET_VON_MANGOLDT_WELD_COMPILES = true
FINAL_CONDITIONAL_SOCKET_COMPILES = true
FINAL_TDD_COMPILES = true
ROOT_COMPILES = true
FULL_BUILD = success
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
```

Le socket conditionnel reste seulement un contrôle de force. Il ne doit plus être utilisé comme producteur.

## Objet déjà présent dans `FullyAlignedSameEventContext`

Vérifier d’abord sans modifier :

```lean
X.partnership
X.partnership_zero
X.partnership_block
X.capture_zero_members_full
X.zero_mem_capture
X.mirror_mem_capture
X.capture_primeSide_eq_M
X.capture_primeSide_eq_MZ
X.grammaticalReturn
X.directPerronCarrierWeld
X.reflectedPerronCarrierWeld
X.blockOperator_radial
X.liftedMemberDoesNotReturn
```

Le TDD doit exploiter CET objet, et non reconstruire un nouveau partenariat.

---

# TDD à créer

Créer un module dédié, par exemple :

```text
RhGapCriterion/SemanticTransportClosure20260821/SamePartnershipStructuralCompositionTDD.lean
```

Le nom exact peut changer marginalement si nécessaire, mais le sujet doit rester `X.partnership`.

## T1 — identité exacte du sujet

Pour tout `X : FullyAlignedSameEventContext T`, certifier :

```lean
X.partnership.zero = X.zero
X.partnership.block = X.block
X.partnership.block.pStart = X.start
X.partnership.block.pEnd = X.finish
```

Aucune conversion vers un autre zéro/bloc.

## T2 — source/capture complète du même sujet

Certifier :

```lean
(X.zero : ℂ) ∈ X.partnership.capture.zeroSide.members
(X.mirror : ℂ) ∈ X.partnership.capture.zeroSide.members
```

et que la capture est la fenêtre zéro canonique complète au même cutoff.

## T3 — `M^Z=M` du même partenariat

Certifier sur `X.partnership.capture.primeSide` les deux égalités déjà existantes :

```lean
primeSide = canonical prime grammar M
primeSide = zero-reconstructed prime grammar M^Z
```

Puis fournir un théorème local nommé sémantiquement, par exemple :

```lean
samePartnership_MZ_eq_M
```

qui ne fasse que composer ces deux égalités sur le même `primeSide`.

## T4 — premier retour projeté sur le `primeSide` du même partenariat

Ne pas se contenter de `X.grammaticalReturn` comme produit externe.

Prouver que l’entrée/sortie utilisées dans le premier retour de `X` sont exactement :

```lean
X.partnership.capture.primeSide.entry
X.partnership.capture.primeSide.exitState
```

et obtenir le retour grammatical via le théorème du partenariat localisé :

```lean
CanonicalLocalizedZeroPrimePartnership.block_grammatical_return
```

Le résultat doit porter le même `X.partnership.block`.

## T5 — carriers du même partenariat

Certifier que les holonomies utilisées sur `[X.start,X.finish)` sont littéralement celles de :

```lean
X.partnership.directCarrier
X.partnership.reflectedCarrier
```

et que ces carriers ont pour points de base `X.zero` et `X.mirror`.

## T6 — transport entièrement reconstruit depuis ces deux branches

Utiliser :

```lean
X.partnership.transport_eq_branch_holonomies
```

ou le théorème actuellement exposé équivalent.

Aucun transport reconstruit séparément.

## T7 — même défaut radial

Prouver que :

```text
X.partnership.defect.radial
```

est exactement :

```text
Re(X.zero) - 1/2
```

et que `X.blockOperator_radial` est la lecture radiale du même partenariat sur le même bloc.

Le TDD doit montrer explicitement que l’injectivité du bloc permet de récupérer le défaut radial depuis la lecture orientée.

## T8 — même événement bord → curl → Perron → carrier

Instancier les théorèmes existants du fully-aligned pour montrer que :

- les deux défauts de bord portent `X.zero/X.mirror` ;
- le curl porte le même couple ;
- les welds Perron utilisent `X.zero/X.mirror` ;
- les holonomies obtenues sont celles des carriers de `X.partnership`.

Le but n’est pas d’inventer une nouvelle égalité, mais de fermer toutes les identités de provenance.

## T9 — von Mangoldt same-quartet

Importer/réutiliser :

```text
FullyAlignedQuartetVonMangoldtWeld
```

Certifier que le quartet séparé dans la formule explicite a pour graine littérale `X.zero` et pour miroir supérieur `X.mirror`.

Aucune compensation ne doit être supposée impossible si aucun théorème existant ne le dit ; le TDD teste uniquement la provenance et la comptabilité exacte.

## T10 — RED : retour scindé du même partenariat sous OFF

Construire un théorème explicitement nommé, par exemple :

```lean
samePartnership_splitReturn
```

qui regroupe SANS nouvelle hypothèse :

```text
1. retour grammatical du bloc du même X.partnership
2. non-retour membre-sensible de X.zero sur les mêmes start/finish
```

Le type doit contenir littéralement le même `X.partnership`, `X.zero`, `X.start`, `X.finish`.

Ce théorème est attendu COMPILABLE à partir des acquis.

## T11 — test terminal de composition structurelle

Tenter ensuite, sans aucune prémisse terminale interdite, de dériver du paquet nonterminal existant de `X.partnership` une propriété de cohérence du retour complet suffisante pour contredire T10.

Priorité de réutilisation :

```text
LocalizedPartnershipCoverage
PrimeGrammarCoverage
FiberTowerCoverage
TransportProvenanceCoverage
DefectTransportCoverage
ReflectionStarCoverage
FiberedPartnershipTDDMinusFidelity
```

Ne pas ajouter `orientedFidelitySurface`.

Le test doit répondre à une question purement FORMELLE déjà connue : les rigidités nonterminales existantes contiennent-elles déjà une implication permettant de transformer le retour du `primeSide` en retour de la lecture membre-sensible ?

### Si T11 ferme

Alors écrire le théorème non conditionnel sur le même objet et composer immédiatement :

```text
same partnership structural coherence
+ samePartnership_splitReturn
-> False
-> Re(X.zero)=1/2
-> universalisation
-> RiemannHypothesis
```

Supprimer ensuite l’usage actif du socket `FirstReturnMemberSensitiveFidelity` de la route terminale ; le conserver seulement comme ancien TDD de force/audit si utile.

### Si T11 ne ferme pas

NE PAS inventer une nouvelle route.

Donner exactement :

```text
FIRST_UNPROVABLE_TYPE = <type Lean exact>
AVAILABLE_PREMISES = <liste exacte>
WHY_PREMISES_DO_NOT_CONTAIN_CONCLUSION = <audit de dépendance>
IS_FIRST_UNPROVABLE_TYPE_EQUIVALENT_TO_RH = true/false avec preuve si disponible
```

Le rapport ne doit pas écrire « nouvelle question scientifique ». Le sujet, la propriété terminale et la route sont déjà connus ; il s’agit uniquement d’un audit de conséquence formelle.

---

# Universalisation

Si la contradiction locale devient non conditionnelle, ne réutiliser l’existentiel faible que si l’identité est explicitement préservée.

La réserve du replay précédent doit être réparée : l’universalisation doit porter une égalité typée reliant le contexte produit au zéro d’entrée, ou utiliser une construction où cette identité est définitionnelle.

Pour positif : produire un contexte avec `X.zero = rho` explicitement dans le résultat.

Pour négatif : conjuguer, conserver `Re`, puis revenir au membre d’entrée avec une égalité typée.

Aucune promotion `SEMANTICALLY_CERTIFIED_LEAN` sans ce guard.

---

# Compilation obligatoire

Depuis `formalization/rh_gap_criterion` :

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/SamePartnershipStructuralCompositionTDD.lean
lake build RhGapCriterion
```

Compiler aussi tout module terminal créé ou modifié individuellement avant le root.

Audit :

```text
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS_ONLY_ALLOWED_SET = true
ALLOWED_AXIOMS = propext, Classical.choice, Quot.sound
```

---

# Rapport final obligatoire

Rendre exactement les statuts suivants :

```text
LEAN_VERSION =
MATHLIB_VERSION =
STARTING_MAIN_SHA =
STARTING_ORIGIN_MAIN_SHA =
FINAL_MAIN_SHA =
FINAL_ORIGIN_MAIN_SHA =
LOCAL_REMOTE_MATCH =
STARTING_GIT_STATUS_SHORT =
FINAL_GIT_STATUS_SHORT =

SAME_PARTNERSHIP_TDD_COMPILES =
ROOT_COMPILES =
FULL_BUILD =
SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOMS_ONLY_ALLOWED_SET =

T1_SAME_SUBJECT =
T2_FULL_CAPTURE =
T3_MZ_EQ_M_SAME_PARTNERSHIP =
T4_RETURN_FROM_SAME_PRIMESIDE =
T5_SAME_CARRIERS =
T6_TRANSPORT_RECONSTRUCTED =
T7_RADIAL_DEFECT_SAME_OBJECT =
T8_BORDER_CURL_PERRON_CARRIER_PROVENANCE =
T9_VON_MANGOLDT_SAME_QUARTET =
T10_SPLIT_RETURN =
T11_STRUCTURAL_COHERENCE_DERIVED =

FIRST_RETURN_MEMBER_SENSITIVE_FIDELITY_USED_AS_PREMISE = false
ORIENTED_FIDELITY_USED_AS_PREMISE = false
R12_USED_AS_PREMISE = false
RH_USED_AS_PREMISE = false

FIRST_UNPROVABLE_TYPE =
UNCONDITIONAL_LOCAL_CONTRADICTION =
UNCONDITIONAL_RH_PROVED =
UNIVERSALIZATION_SAME_ZERO_GUARD =

SEMANTIC_STATUS =
LEAN_STATUS =
```

Ne jamais déclarer `UNCONDITIONAL_RH_PROVED = true` si T11 n’est pas réellement dérivé et compilé sans prémisse terminale interdite.