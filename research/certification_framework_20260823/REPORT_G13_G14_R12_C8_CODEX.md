# G13/G14 — recertification formelle R12/C8

**Date :** 2026-08-23
**Statut :** rapport de reproductibilité non normatif ; aucune modification scientifique et aucune revendication de fermeture.

## Périmètre exact

Statements trusted recertifiés :

```text
RhGapTrusted.R12PartitionStatement
RhGapTrusted.C8BarycentricStatement
```

Solutions existantes recertifiées :

```text
RhGap.SemanticTransportClosure20260821.trustedR12Partition
RhGap.SemanticTransportClosure20260821.trustedC8Barycentric
```

Le prompt versionné, les cinq maîtres, les statements trusted, les types R12/C8 et tous les fichiers Lean scientifiques sont restés inchangés.

## Git

```text
HEAD_INITIAL = 9a7fe09fddec5d1791603b20e11c2b60d714e655
HEAD_FINAL = POST_COMMIT_VALUE_REPORTED_BY_THE_REQUIRED_FINAL_GIT_VERIFICATION
```

Le SHA final ne peut pas être inclus honnêtement dans le commit qui le détermine sans référence circulaire. Le rapport conserve donc le SHA d'entrée exact ; le SHA final contenant ce rapport et toute la capsule est fourni par la vérification Git post-push et par le retour de mission.

## Toolchain piné

```text
Lean = 4.31.0 / 68218e876d2a38b1985b8590fff244a83c321783
Mathlib = fabf563a7c95a166b8d7b6efca11c8b4dc9d911f
Comparator base = fd2e25de155523dbce1f35d410511f9f63998461
Comparator landrun fix = 9badaf470d8f724346d33738bd273efacd78df76
lean4export = 8554815c2dc6b7abe99ec1f08849c9759ba77947
landrun = 811cfff51ceaf3d9843708aa6d22e9b84ccac8b4 / 0.1.18
nanoda = 6ae1f0cd962f081f6c423454c5da729d841236a7 / 0.4.15
```

Les quatre SHA256 binaires correspondent exactement à la recertification précédente acceptée. Les commits, arbres sources, blob comparator patché et hash du diff sont enregistrés dans `toolchain.json`.

## G13 — capsule persistante

`generate_challenge.py` reconstruit de manière déterministe, hors formalisation active :

```text
Challenge.lean c94391e2cd46a02226842c54114aa0bfa7be83cc51e17af6fbe5d5f2619b22bf
Solution.lean  f1f33d56a930c73a38f14c6c87f884a17b85cba8e9b859a625bb6bdd4088dc74
config.json    64d6766dde57d3db1263bd8ab74538821cf4f47a6b0c0c5b11933b2ab4fd866a
```

Ces hashes sont identiques aux entrées du replay nanoda antérieur. La configuration contient exactement :

```text
enable_nanoda = true
permitted_axioms = [propext, Quot.sound, Classical.choice]
```

La première auto-vérification de `sha256sums.txt` a retourné 1, car la commande de génération avait exclu par faute de nom `sha256s.txt` au lieu de son propre fichier `sha256sums.txt`. La liste a été régénérée avec l'exclusion correcte puis validée intégralement avec exit code 0. Cet incident de plomberie n'affecte aucun input ni verdict kernel.

Comparator a terminé avec exit code 0 et le transcript intégral contient :

```text
Nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
```

Comme les deux théorèmes figurent ensemble dans `theorem_names`, ce PASS couvre séparément l'égalité des deux wrappers et la whitelist d'axiomes sur chacun.

## G14 — clean-room

Le replay a utilisé :

- un fresh clone authentifié de `origin/main` exactement au `HEAD_INITIAL` ;
- l'utilisateur non privilégié `uid=1002` ;
- zéro fichier `.olean` dans le clone initial ;
- zéro `Solution.olean` avant le comparator final ;
- les entrées reconstruites par le générateur de la capsule ;
- comparator avec le vrai landrun ;
- le kernel Lean puis nanoda ;
- la comparaison SHA256 des trois entrées.

Le premier essai comparator clean-room a échoué avant comparaison parce que landrun ne pouvait pas écrire le `.lake` encore absent de la dépendance locale. Cet échec est conservé dans le transcript. La précondition documentée a ensuite été satisfaite : cache Mathlib trusted, build racine du clone, puis nouveau projet replay vierge. Le comparator final a terminé avec exit code 0 et les deux kernels ont accepté la solution.

Le premier build source de la dépendance a été interrompu avec exit code 130 uniquement pour appliquer le cache Mathlib trusted autorisé par comparator ; le build repris a terminé avec succès sur 9004 jobs. Aucun échec intermédiaire n'est masqué.

## Non-régression principale

L'invocation directe du script versionné a retourné 126 car le fichier n'a pas le bit exécutable. Son contenu inchangé a ensuite été lancé via `bash`, comme autorisé par le prompt :

```text
SORRY = 0
ADMIT = 0
NEW_AXIOM = 0
ROOT_FULL_BUILD = PASS — 9004 jobs
AXIOM_AUDIT = PASS — 37 sorties
AXIOMS = [propext, Classical.choice, Quot.sound]
COVERAGE_MANIFEST = PASS
RH_FORMAL_EXCELLENCE_AUDIT = PASS
```

## Résultats exigés

```text
STATEMENT_EQUALITY_R12 = PASS
STATEMENT_EQUALITY_C8 = PASS
PERMITTED_AXIOMS = PASS
LEAN_KERNEL = PASS
NANODA = PASS
INPUT_HASH_REPRODUCIBILITY = PASS
ROOT_FULL_BUILD = PASS
SORRY = 0
ADMIT = 0
NEW_AXIOM = 0
G13_CAPSULE = PASS
G14_CLEAN_ROOM = PASS
WORKTREE_CLEAN = VERIFIED_POST_COMMIT
HEAD_EQUALS_ORIGIN_MAIN = VERIFIED_POST_PUSH
```

Cette recertification augmente uniquement la persistance et la reproductibilité des preuves existantes R12/C8. Elle ne crée aucun nouveau théorème, aucune nouvelle hypothèse scientifique et aucune conclusion terminale.
