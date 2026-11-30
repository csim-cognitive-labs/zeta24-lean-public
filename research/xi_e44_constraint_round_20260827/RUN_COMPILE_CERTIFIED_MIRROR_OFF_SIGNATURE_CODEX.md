# Codex — replay strict du Lean de signature miroir OFF certifiée

## Mission unique

Compiler et auditer :

```text
formalization/rh_gap_criterion/RhGapCriterion/XiAGCertifiedMirrorOffSignature.lean
```

Cette mission est une mission de **compilation et d'audit logique**, pas une mission de recherche.

Ne pas tenter de prouver une nouvelle loi indépendante. Ne pas prétendre que RH est prouvée si le module établit seulement une équivalence de force.

## 1. État initial

Exécuter :

```bash
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

Travailler directement sur `main`.

Ne détruire aucun changement utilisateur non commité.

## 2. Autorités à lire avant compilation

Lire :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
CLAUDE.md
AGENTS.md
```

La définition sémantique obligatoire est :

> La symétrie ne fait pas disparaître un OFF. Elle le duplique, annule son orientation radiale et sa phase commune, puis laisse derrière elle une distance radiale positive, une multiplicité positive, une empreinte entière permanente et une dissymétrie miroir arithmétique persistante.

Cette phrase décrit une **signature de conséquences compatibles**, pas encore une contradiction.

## 3. Compilation étroite

Exécuter :

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/XiAGCertifiedMirrorOffSignature.lean
```

Si PASS sans modification : ne modifier aucun énoncé.

## 4. Réparations autorisées

Seulement réparations mécaniques minimales imposées par Lean :

```text
namespace / qualification exacte
import déjà existant dans le dépôt
cast ou annotation de type
parenthèses / associativité de And
tactique équivalente
simpa / exact / rw / convert / norm_num / linarith / omega
correction d'un nom de theorem déjà présent
réécriture du corps d'une preuve sans changer son statement
```

## 5. Réparations interdites

Interdit absolument :

```text
changer le statement public d'un theorem
ajouter une hypothèse
affaiblir une conclusion
supprimer un champ de HasCertifiedMirrorOffSignature
remplacer un vrai objet zêta par un proxy abstrait
supposer RH
supposer Re(rho)=1/2
supposer absence d'OFF
supposer rightHalfMultiplicityNat=0
supposer NoCertifiedMirrorOffSignature
supposer un raw decay certificate
supposer global A/G interlacing
ajouter sorry
ajouter admit
ajouter un axiome
utiliser une donnée numérique comme preuve
```

Si une modification sémantique semble nécessaire :

```text
STOP
SEMANTIC_REPAIR_REQUIRED
```

et retourner l'erreur exacte sans masquer le problème.

## 6. Théorèmes à vérifier obligatoirement

Après compilation, exécuter des `#check` ou équivalents pour :

```text
RhGap.HasCertifiedMirrorOffSignature
RhGap.permanent_rightHalf_footprint_of_positive_offline
RhGap.hasCertifiedMirrorOffSignature_of_positive_offline
RhGap.hasCertifiedMirrorOffSignature_iff_positive_offline
RhGap.NoCertifiedMirrorOffSignature
RhGap.positive_height_critical_of_noCertifiedMirrorOffSignature
RhGap.riemannHypothesis_of_noCertifiedMirrorOffSignature
RhGap.noCertifiedMirrorOffSignature_iff_riemannHypothesis
```

## 7. Audit sémantique obligatoire

Confirmer séparément que le theorem

```text
hasCertifiedMirrorOffSignature_of_positive_offline
```

utilise uniquement des conséquences déjà certifiées :

```text
TrueZeroQuartet
centeredQuartetFirstMoment_eq_zero
cpow_mul_conj_cpow_reflect
quartetRadialSecondMoment_pos_iff
zetaZeroMultiplicity_pos
offline_positive_zero_yields_rightHalf
concreteRightHalfDegree_mono
reflectedDifferenceEventuallyStrictOnPrimes_proved
```

Confirmer qu'il n'utilise PAS :

```text
RH
absence d'OFF
nullité du compteur droit
raw decay
interlacement global
```

## 8. Audit de force obligatoire

Le theorem final attendu est :

```text
NoCertifiedMirrorOffSignature <-> RiemannHypothesis
```

Interprétation obligatoire :

```text
CERTIFIED_OFF_SIGNATURE = consequence of positive OFF
DIRECT_EXCLUSION_OF_COMPLETE_SIGNATURE = RH_HARD_EQUIVALENT
```

Ne jamais interpréter cette équivalence comme une preuve inconditionnelle de RH.

Si l'équivalence compile, elle constitue un certificat anti-circularité : les certitudes de la signature sont cohérentes entre elles ; la nouvelle information mathématique nécessaire à une vraie preuve doit être une loi indépendante interdisant une trace particulière, et non l'énoncé global `NoCertifiedMirrorOffSignature`.

## 9. Audit axiomes

Exiger :

```text
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
```

Axiomes autorisés seulement :

```text
propext
Classical.choice
Quot.sound
```

Auditer les `#print axioms` présents dans le fichier.

## 10. Import root

Seulement après PASS étroit :

ajouter dans

```text
formalization/rh_gap_criterion/RhGapCriterion.lean
```

l'import :

```lean
import RhGapCriterion.XiAGCertifiedMirrorOffSignature
```

si absent.

Puis exécuter :

```bash
lake build RhGapCriterion
```

Ne modifier aucun autre module mathématique pour faire passer le build.

## 11. Commit

Si compilation et build passent, committer uniquement :

```text
réparations mécaniques minimales éventuelles du nouveau Lean
import root éventuel
```

Ne pas modifier les documents maîtres pendant cette mission.

Pousser sur `main`.

## 12. Retour obligatoire

Retourner exactement :

```text
HEAD_INITIAL = ...
HEAD_FINAL = ...
FILES_CHANGED = ...

NARROW_COMPILE = PASS/FAIL
ROOT_IMPORT_ADDED = true/false
ROOT_BUILD = PASS/FAIL

SORRY_COUNT = ...
ADMIT_COUNT = ...
NEW_AXIOMS = ...
AXIOMS = ...

STATEMENTS_CHANGED = none / list
HYPOTHESES_ADDED = none / list
SEMANTIC_CHANGE = false/true

QUARTET_CARDINAL_FOUR = CHECKED/FAIL
CENTERED_FIRST_MOMENT_ZERO = CHECKED/FAIL
REFLECTED_PHASE_CANCELLATION = CHECKED/FAIL
RADIAL_SECOND_MOMENT_POSITIVE = CHECKED/FAIL
MULTIPLICITY_POSITIVE = CHECKED/FAIL
PERMANENT_INTEGER_FOOTPRINT = CHECKED/FAIL
PERSISTENT_ARITHMETIC_ASYMMETRY = CHECKED/FAIL

POSITIVE_OFF_IMPLIES_CERTIFIED_SIGNATURE = CHECKED/FAIL
DIRECT_SIGNATURE_EXCLUSION_EQUIV_RH = CHECKED/FAIL

INDEPENDENT_CONTRADICTION_PROVED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

`RIEMANN_HYPOTHESIS_PROVED` doit rester `false` dans cette mission, sauf si Codex produit réellement, sans nouvelle hypothèse et sans modification sémantique interdite, un theorem kernel-checké de type `RiemannHypothesis`. Une simple équivalence avec une propriété non prouvée ne compte pas.
