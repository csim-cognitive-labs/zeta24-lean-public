# RH — recertification formelle avec kernel externe nanoda

**Date :** 2026-08-23  
**START_HEAD synchronisé :** `bfdf1556e709ce9c81898c4e0d4b60dc033454f7`  
**Nature :** audit et recertification de la chaîne existante, sans nouveau Lean de fermeture

## 1. Périmètre et gel sémantique

`SEMANTIC_FREEZE_DO_NOT_RUN_CODEX.md` interdit C10 et tout nouveau Lean de fermeture tant que
`hoff -> False` n'est pas démontré sur papier. Cette exécution respecte le gel : aucun statement,
type ou fichier Lean scientifique n'a été modifié. Seuls les registres d'audit sont actualisés.

## 2. Recertification Lean interne

Les modules suivants ont d'abord compilé individuellement :

```text
Audit/TrustedNativeZeta.lean
Audit/TrustedNativeBridge.lean
Audit/PrintAxiomsCore.lean
FullyAlignedFirstReturnCurlFourPoint.lean
FullyAlignedFirstReturnCurlPerronClosedForm.lean
Audit/AVSourceReplay.lean
```

Puis `scripts/rh_formal_excellence_audit.sh` a exécuté le scan lexical, les builds trusted, le
build racine, les `#print axioms` et la validation du manifest.

```text
LEAN_TOOLCHAIN = leanprover/lean4:v4.31.0
MATHLIB_SHA = fabf563a7c95a166b8d7b6efca11c8b4dc9d911f
TARGET_COMPILES = PASS
ROOT_FULL_BUILD = PASS — 9004 jobs
SORRY = 0
ADMIT = 0
NEW_AXIOM = 0
AXIOMS = [propext, Classical.choice, Quot.sound]
AXIOM_AUDIT = PASS
AXIOM_LINES = 37
COVERAGE_MANIFEST = PASS
RH_FORMAL_EXCELLENCE_AUDIT = PASS
```

Les avertissements de style historiques de PerronPort restent des warnings non bloquants; aucune
erreur Lean n'a été cachée.

## 3. Toolchain externe

```text
RUSTC = 1.98.0
CARGO = 1.98.0
COMPARATOR_COMMIT = fd2e25de155523dbce1f35d410511f9f63998461
COMPARATOR_TAG = v4.31.0
COMPARATOR_LANDRUN_ARGUMENT_BACKPORT = 9badaf4
LEAN4EXPORT_COMMIT = 8554815c2dc6b7abe99ec1f08849c9759ba77947
LANDRUN_COMMIT = 811cfff51ceaf3d9843708aa6d22e9b84ccac8b4
LANDRUN_VERSION = 0.1.18
NANODA_COMMIT = 6ae1f0cd962f081f6c423454c5da729d841236a7
NANODA_VERSION = 0.4.15
```

Empreintes des binaires exécutés :

```text
comparator  = 2ff51e0ef0535999d633b18c45b248b5b7dedcca87866e9d701c345261fd365e
lean4export = 9f7b3dbba23cdbc2d978205a24baf05af83e360cf6f49ad7483ecbd7c4f0525b
landrun     = 67043055130ff4ba1e773fe67dbc2ed25d89851bf7759048a677f0bae1240919
nanoda_bin  = 29ce059b45f234f0cfc982ec52d82927c6cd7d0f03a9d02f27687a61fb76bf17
```

## 4. Challenge éphémère contrôlé

Un projet neuf hors dépôt a été créé. `Challenge.lean` importe seulement la couche trusted
Mathlib-only et contient les deux placeholders exigés par comparator. `Solution.lean` importe le
bridge projet et fournit exactement :

```text
RhGapTrusted.R12PartitionStatement T
RhGapTrusted.C8BarycentricStatement T
```

Les `sorry` du challenge restent exclusivement dans `/tmp`; le dépôt actif reste zéro-sorry.

Empreintes des entrées :

```text
Challenge.lean = c94391e2cd46a02226842c54114aa0bfa7be83cc51e17af6fbe5d5f2619b22bf
Solution.lean  = f1f33d56a930c73a38f14c6c87f884a17b85cba8e9b859a625bb6bdd4088dc74
config.json    = 64d6766dde57d3db1263bd8ab74538821cf4f47a6b0c0c5b11933b2ab4fd866a
```

Configuration : axiomes permis `propext`, `Quot.sound`, `Classical.choice`, avec
`enable_nanoda=true`.

## 5. Double replay

Comparator a exporté séparément le challenge et la solution, vérifié l'égalité des statements et
les axiomes, puis exécuté deux mécanismes distincts :

```text
Nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

Verdicts séparés obligatoires :

```text
STATEMENT_EQUALITY_R12 = PASS
STATEMENT_EQUALITY_C8 = PASS
PERMITTED_AXIOMS_R12_C8 = PASS
COMPARATOR_CONTROLLED_REPLAY = PASS_R12_C8
EXTERNAL_INDEPENDENT_KERNEL_REPLAY = PASS_R12_C8
TERMINAL_EXTERNAL_KERNEL_REPLAY = NOT_APPLICABLE_NO_TERMINAL_PROOF
```

Le gain de certification est réel mais borné : G12 est maintenant satisfait pour les wrappers
trusted R12/C8. Il n'est pas satisfait pour une preuve terminale, puisqu'aucune telle preuve
n'existe.

## 6. État G0–G12 après recertification

| Gate | Statut | Limite exacte |
|---|---|---|
| G0 | PASS | toolchain, Mathlib et HEAD pinés |
| G1 | PASS | zéro sorry/admit/axiome projet dans la formalisation active |
| G2 | PASS | 37 sorties, trois axiomes standard uniquement |
| G3 | PASS R12/C8; PARTIAL global | trusted specs custom R1–R14 incomplètes |
| G4 | PASS R12/C8; PARTIAL global | statement comparator exact pour R12/C8 |
| G5 | PARTIAL | couverture complète en IDs; exact types trusted de chaque Ri à normaliser |
| G6 | PASS pour la chaîne certifiée | provenance same-object inchangée |
| G7 | PARTIAL | replay AV limité au premier étage closed-form |
| G8 | PASS C9 | contre-contrôles et factorisation exacte conservés |
| G9 | PASS candidat C9 | aucun DAG terminal, car R15 absent |
| G10 | NOT_TRIGGERED | aucun `hoff -> False` |
| G11 | NOT_TRIGGERED | aucune fermeture à ablater/auditer hostilement |
| G12 | PASS R12/C8; NOT_APPLICABLE terminal | double replay Lean+nanoda passé sur R12/C8 |

## 7. Validation de la chaîne et frontière scientifique

```text
TRUSTED_NATIVE_LAYER_COMPILED = true
TRUSTED_PRIMITIVE_BRIDGES = PASS
TRUSTED_SUPPORT_BRIDGES = PASS_STRICT_LT
TRUSTED_COUNT_BRIDGES = PASS
TRUSTED_R12_WRAPPER = PASS_COMPARATOR_AND_NANODA
TRUSTED_C8_WRAPPER = PASS_COMPARATOR_AND_NANODA

C9_MODULE_COMPILED = true
C9_FOUR_POINT_VALID = true
C9_COMPLEX_CLOSED_FORM_STATUS = PROVED
C9_EDGE_FACTORIZATION_STATUS = PROVED
C9_RESULT = DERIVED_UNCONSUMED
AV_SOURCE_REPLAY_STATUS = PARTIAL_CLOSED_FORM_REPLAYED

SEMANTIC_CONTRADICTION_EXPLICITLY_DERIVED = false
LEAN_TERMINAL_DERIVATION_FOUND = false
CLOSURE_CERTIFIED = false
NONCLOSURE_CERTIFIED = false
CURRENT_STRATEGY_REFUTED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Le double kernel renforce la confiance dans les deux wrappers trusted et dans leur intégration à
la chaîne compilée. Il ne crée aucune information mathématique nouvelle et ne lève pas le gel
sémantique.
