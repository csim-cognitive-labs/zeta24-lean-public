# TOUR 10EH — SINGLE-LOCK COMPOSITION / CONJECTURE-GUIDED DISCOVERY

Tu travailles dans `csim-cognitive-labs/neuro-symbolic-consensus`, branche `main`.

Base documentaire avant création de ce prompt :

```text
BASE_DOC_HEAD = d4495a9b20f62e12e9e5662c7f745ded54ccfecb
```

Le HEAD réel est forcément au moins un commit plus récent puisque ce prompt est lui-même
commité. RECERTIFIE le HEAD réel avant toute action.

## OBJECTIF UNIQUE

Faire un PROGRÈS MATHÉMATIQUE RÉEL vers l'unique verrou restant :

```lean
OrientedFidelitySurface : Prop :=
  ∀ ρ : ℂ, IsNontrivialZetaZero ρ →
    TrueZeroReflectedCrossOperator ρ 0 1
      = TrueZeroReflectedCrossOperator ρ 1 0
```

État canonique immuable sauf preuve Lean contraire :

```text
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES = 32/32
REAL_CARRIER = 32/33
OPEN_LOCK_COUNT = 1
TERMINAL_LOCK = orientedFidelitySurface
P_A = DELETED_AS_LOCK / ALREADY PROVED
P_B = DELETED_AS_SEPARATE_LOCK
RH_DEMONSTRATED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

CE TOUR N'EST PAS UN TOUR DE RAPPORT SEUL.

Si la composition directe ne ferme pas la 33e surface, tu dois quand même livrer au moins UN
nouveau théorème Lean substantif qui :

1. compose réellement deux infrastructures auparavant séparées ; OU
2. dérive une nouvelle identité inconditionnelle utile au verrou ; OU
3. ferme formellement une famille de faux candidats par un no-go exact.

Aucune régression de compteur n'est autorisée.

---

# 0. RÈGLES ABSOLUES

```text
WEB = OFF
SORRY = 0
ADMIT = 0
NEW_AXIOMS = 0
ALLOWED_AXIOMS = [propext, Classical.choice, Quot.sound]
EXPERIMENTS_ARE_PROOF_PREMISES = false
CONJECTURES_ARE_PROOF_PREMISES = false
CONJECTURE_IN_FINAL_PROOF_DEPENDENCIES = false
NEW_TDD_FIELD = forbidden
NEW_LOGICAL_LOCK = forbidden unless formally proved independent
```

Une conjecture classique peut uniquement GENERER une idée de relation candidate. Elle ne peut
jamais apparaître comme hypothèse d'un théorème utilisé vers RH.

Exemple de protocole admissible :

```text
named conjecture
-> structural idea only
-> repository-native candidate Q
-> generic-z / target-strength audit
-> prove Q from repository objects WITHOUT conjecture
OR refute Q.
```

Si tu n'es pas certain de la formulation exacte d'une conjecture, utilise seulement son nom
comme étiquette heuristique et ne lui attribue AUCUN énoncé technique précis.

---

# 1. LECTURE OBLIGATOIRE

Lis avant tout code :

```text
CLAUDE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_MASTER_TRANSFORMED_ZERO_GRAMMAR_PROOF_LOCK.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md
```

Puis au minimum :

```text
Round26DN TwistedTowerCocycle
Round26EL PrimeHeightCrossOperatorFiber
Round26EM PrimeHeightCrossClosureObject
Round26EN GrammarTowerZeroFidelityObject
Round26EY CarrierFidelityRegistry
Round26EZ CanonicalCarrierCore
Round26FDPerronCarrierHolonomy
Round26FDOrientedResidueCarrierWeld
Round26FEAccumulatedCarrierResidueRealization
Round26FGSixWayTerminalSocketMatrix
Round26FHCentralPrimePivotCarrier
Round26FIPivotReflectionCovarianceAudit
```

Recherche également dans TOUT le dépôt et l'historique les définitions/théorèmes autour de :

```text
reflectConjZero
reflectConjZero_multiplicity
reflectConjZero_im
reflectConjZero_re
functional equation / one_sub / conjugation
orientedTau15Cont
orientedTau51Cont
carrierOrientedResidue
carrierBaseLaurentDatum
canonicalCarrier.accumulationConstant
canonicalCarrier.toBlockHolonomy
transformedZeroEdgeCocycle
twistedTowerCharacter_reflect
TrueZeroReflectedCrossTransport
TrueZeroReflectedCrossOperator
tau15 / tau51 / inverse transition
centralPivot / p2 p3 p4
```

Ne te fie jamais aux commentaires seuls. Imprime les TYPES EXACTS.

---

# 2. P0 — RECERTIFICATION ANTI-RÉGRESSION

Avant toute nouvelle preuve :

1. `git rev-parse HEAD`
2. `git status --short`
3. build root `RhGapCriterion`
4. build ciblé EN, EZ, FD-Perron, FD-Oriented, FE, FG, FH, FI
5. recherche mécanique `sorry`, `admit`, nouveaux axiomes
6. `#print axioms` sur :

```text
grammarTowerZeroFidelityObjectMinusFidelity_holds
grammarTowerZeroFidelityObject_of_orientedFidelitySurface
orientedFidelitySurface_iff_rh
centeredPerronResidueSignature_ratio_eq_carrier_holonomy
orientedFidelity_at_rho_iff_centeredPerronResidue_ratio_eq
residue_orientedTau15_eq_tau51
twistedTowerCharacter_reflect
twoIncidences_share_central_member_sensitive_factor
```

Rapporte obligatoirement :

```text
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES = 32/32
REAL_CARRIER = 32/33
OPEN_LOCK_COUNT = 1
```

Si tu obtiens autre chose, ARRÊTE la nouvelle théorie et trouve d'abord l'erreur de comptage.

---

# 3. P1 — AUDIT DE COMPOSITION EXHAUSTIF, PAS AUDIT DE NOMS

Objectif : vérifier si la 33e surface est déjà une composition oubliée de théorèmes existants.

Construis un graphe de TYPES. Les nœuds minimum doivent inclure les trois formes du verrou :

## Forme opératorielle

```lean
TrueZeroReflectedCrossOperator ρ 0 1
=
TrueZeroReflectedCrossOperator ρ 1 0
```

## Forme holonomie

```text
(canonicalCarrier rho).toBlockHolonomy 2 4
=
(canonicalCarrier (reflectConjZero rho)).toBlockHolonomy 2 4
```

## Forme Perron centrée

```text
centeredPerronResidueSignature rho (p 2)
 / centeredPerronResidueSignature rho (p 4)
=
centeredPerronResidueSignature (reflectConjZero rho) (p 2)
 / centeredPerronResidueSignature (reflectConjZero rho) (p 4)
```

Pour chaque théorème candidat, donne :

```text
THEOREM
EXACT_TYPE
ASSUMPTIONS
TRUE_ZERO_SPECIFIC = yes/no
GENERIC_Z_VALID = yes/no
USES_RH = yes/no
USES_RE_EQ_HALF = yes/no
USES_ORIENTED_FIDELITY = yes/no
OUTPUT_NODE
```

Recherche aussi l'historique Git (`git log -S`, `git grep`) : un théorème retiré, renommé ou
non importé peut contenir une composition utile.

### Condition de succès P1

```text
COMPOSITION_ALREADY_CLOSES = true
```

uniquement si tu compiles réellement :

```lean
orientedFidelitySurface_from_existing_unconditional_theorems : OrientedFidelitySurface
```

SANS hypothèse terminale ou équivalente.

Si cela compile, utilise immédiatement le constructeur FG puis la fermeture EN et certifie RH.

---

# 4. P2 — CALCULER LA RÉFLEXION SUR LE DATUM ANALYTIQUE COMMUN

Même si P1 ne ferme pas immédiatement, cette section DOIT produire une composition Lean
substantive si elle n'existe pas déjà.

Vérifie d'abord si le dépôt contient déjà :

```lean
carrierOrientedResidue (reflectConjZero rho) = carrierOrientedResidue rho
```

La multiplicité du zéro réfléchi est déjà connue identique. Donc si le théorème n'existe pas,
PROUVE-LE sans nouvelle hypothèse.

Puis dérive la relation exacte — PAS une relation souhaitée — entre :

```text
carrierBaseLaurentDatum rho M
carrierBaseLaurentDatum (reflectConjZero rho) M
```

à partir de :

```text
carrierBaseLaurentDatum
= accumulationConstant * carrierOrientedResidue.
```

But scientifique : faire apparaître explicitement ce qui est COMMUN sous réflexion et ce qui
reste dans `accumulationConstant` / `towerCharacter`.

Interdiction : ne jamais supposer l'égalité des `accumulationConstant`.

Livrable attendu : au moins un théorème du type :

```text
REFLECTED_COMMON_SINGULAR_DATUM = PROVED
REMAINING_REFLECTION_DEPENDENCE = exact closed formula
```

Cette étape est NONTERMINALE et doit rester vraie pour un vrai zéro hors ligne.

---

# 5. P3 — DÉCOMPOSITION DU BLOC [2,4] PAR LE PIVOT 3

Décompose le transport du bloc canonique :

```text
2 -> 3 -> 4
5 -> 7 -> 11
```

sur le vrai carrier, avant toute somme.

Tu dois établir, avec les objets EXISTANTS :

```text
blockHolonomy(2,4)
= edgeHolonomy(2,3) * edgeHolonomy(3,4)
```

ou la formule exacte réellement définie dans le dépôt.

Puis spécialise simultanément :

```text
rho
reflectConjZero rho
```

et utilise UNIQUEMENT :

```text
twistedTowerCharacter_reflect
canonical tau51/tau15 specialization
shared central member-sensitive factor
source/target projector continuity
carrier holonomy identities.
```

Calcule le quotient / produit / transformé exact des DEUX holonomies réfléchies.

Ne cherche pas à imposer leur égalité. Cherche la formule exacte de leur différence après
annulation de tout ce qui est déjà commun.

Livrable : un théorème Lean NONTERMINAL du genre conceptuel :

```text
REFLECTED_BLOCK_HOLONOMY_RELATION = exact formula
```

qui ne conclut pas `rho.re=1/2` et qui est vérifiable sur `rho` hors ligne.

Si cette formule existe déjà sous un autre nom, compose-la avec P2 et produis le théorème
suivant non encore présent au lieu de la dupliquer.

---

# 6. P4 — COMMUTATEUR RÉFLEXION / ORIENTATION AU NIVEAU DES CONTINUATIONS

Recherche une éventuelle composition oubliée entre :

```text
orientedTau15Cont
orientedTau51Cont
s -> 1 - conj(s)
reflectConjZero
twistedTowerCharacter_reflect
```

Ne suppose AUCUNE symétrie. Calcule-la.

Question exacte :

```text
Que vaut réellement
orientedTau15Cont Corr (1 - conj s)
par rapport à
conj(orientedTau51Cont Corr s)
ou à la forme exacte correspondante ?
```

Si la réponse contient un terme de correction, IDENTIFIE ce terme avec des objets déjà définis.
Ne crée pas un nouveau Prop ; un helper de donnée/fonction est acceptable uniquement s'il
abrège une formule exacte.

À un vrai zéro, exploite ensuite les théorèmes de résidu déjà acquis pour déterminer si le
commutateur :

```text
- s'annule automatiquement ;
- est holomorphe ;
- est générique ;
- ou porte précisément une information supplémentaire nonterminalement exploitable.
```

Tout énoncé obtenu doit passer le test `generic-z` et le test de force terminale.

---

# 7. P5 — CONJECTURES : GÉNÉRER DES PISTES, JAMAIS DES PRÉMISSES

Cette phase est autorisée seulement comme générateur de candidats, en parallèle ou après P1-P4.

Génère 4 à 8 mécanismes conjecturaux, puis CLASSE-LES. Ne force pas Goldbach si sa structure
n'a aucune interface naturelle avec nos objets.

Familles heuristiques à considérer au minimum :

```text
A. Goldbach-type additive rigidity
B. Hardy-Littlewood / prime-tuple local correlation
C. Chowla-Elliott-type signed correlation / cancellation
D. Montgomery-type zero-pair structure
E. prime-gap / Polignac-type recurrence if structurally relevant
F. Möbius/random-cancellation heuristic if it maps to LEFT/RIGHT/REST
```

Pour CHAQUE famille :

```text
CONJECTURE_NAME
HEURISTIC_IDEA_ONLY
EXACT_REPOSITORY_OBJECTS
CANDIDATE_Q
WHY_Q_MIGHT_CONNECT_SURFACES_1_32_TO_33
GENERIC_Z_STATUS
RADIAL_DEFORMATION_STATUS
TARGET_STRENGTH_STATUS
CAN_Q_BE_ATTACKED_WITHOUT_CONJECTURE
RANK = 0..5
```

Règles :

```text
- si aucun objet du dépôt ne réalise naturellement l'idée : RANK=0 / IRRELEVANT ;
- si Q est vrai pour tout z : infrastructure, pas producteur ;
- si Q <-> RH ou Q <-> orientedFidelity : TERMINAL_REFORMULATION / REJECT ;
- si Q exige la conjecture dans la preuve : HEURISTIC_ONLY / NOT ADMISSIBLE ;
- seuls les Q formulés exclusivement sur objets existants sont éligibles au Lean.
```

Choisis AU PLUS les 2 meilleurs Q et tente immédiatement de les prouver ou les réfuter dans
Lean SANS aucune conjecture comme hypothèse.

Cette phase doit donc produire soit :

```text
CONJECTURE_INSPIRED_Q_PROVED_UNCONDITIONALLY = true
```

soit un no-go formel utile.

---

# 8. P6 — TESTS DE NON-CIRCULARITÉ

Pour tout nouveau candidat Q :

```text
TEST A: Q true for arbitrary complex z ?
TEST B: Q survives radialDeform d with d != 0 ?
TEST C: Q -> orientedFidelity ?
TEST D: orientedFidelity -> Q ?
TEST E: RH -> Q ?
```

Classification :

```text
GENERIC_IDENTITY
NONTERMINAL_TRUE_ZERO_STRUCTURE
TERMINAL_REFORMULATION
FALSE
OPEN_BUT_NONTERMINAL
```

No-go déjà connus à ne pas reproposer :

```text
normality
self-adjointness
unitarity
H1..H6 six-way sockets
source = reflectedSource
localEdgeDefect equality
edgeCurvature = 1
CentralPivotWeightTransport
CentralPivotResidualZeroBlind
CommonFactorWeldAt
```

---

# 9. P7 — LIVRAISON LEAN OBLIGATOIRE

Ce tour ne doit pas se terminer par seulement `NOT_FOUND`.

Après l'audit, crée ou modifie un module seulement si nécessaire.

Avant de choisir le nom, vérifie si `Round26FJ...` existe.

Nom préféré si libre :

```text
Round26FJSingleLockComposition.lean
```

Le module doit contenir au minimum UN nouveau théorème substantif compilé parmi :

```text
A. une vraie composition vers orientedFidelity ;
B. une relation de réflexion sur le datum analytique commun ;
C. une factorisation reflected block-holonomy autour du pivot ;
D. une loi exacte reflection/orientation des continuations ;
E. un Q conjecture-inspired prouvé sans conjecture ;
F. un no-go theorem éliminant une famille candidate entière.
```

Chaque nouveau théorème doit être marqué :

```text
IDENTITY
NONTERMINAL_COMPOSITION
NO_GO
TERMINAL_CLOSURE
```

Si TERMINAL_CLOSURE : vérifie explicitement qu'aucune prémisse n'est terminal-strength.

---

# 10. BUILD / CERTIFICATION

Après code :

```text
lake env lean <module cible>
lake build RhGapCriterion
rg "sorry|admit" nouveau module + imports critiques
#print axioms nouveaux théorèmes
```

Pour chaque nouveau théorème :

```text
THEOREM =
EXACT_STATEMENT =
ASSUMPTIONS =
USES_RH = false
USES_RE_EQ_HALF = false
USES_ORIENTED_FIDELITY = false sauf theorem downstream après fermeture
USES_EXTERNAL_CONJECTURE = false
AXIOMS = [propext, Classical.choice, Quot.sound] or smaller
GENERIC_Z_STATUS =
CLASSIFICATION =
```

---

# 11. DOCUMENTATION OBLIGATOIRE À LA FIN DE CE TOUR

Mets à jour au minimum :

```text
docs/RH_EXPERIMENTS.md
docs/RH_Hypotheses.md
```

Et si la structure du graphe ou le statut du verrou change :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_MASTER_TRANSFORMED_ZERO_GRAMMAR_PROOF_LOCK.md
docs/RH_MASTER_FORMAL_SOLUTION.md
docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md
CLAUDE.md
```

Ne change AUCUN compteur pour une simple piste, un helper, un no-go ou une conjecture.

---

# 12. RAPPORT FINAL — FORMAT EXACT

```text
HEAD_INITIAL =
HEAD_FINAL =
WORKTREE_CLEAN =
ROOT_BUILD =
TARGET_BUILD =
SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOMS =

TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES = 32/32
REAL_CARRIER = 32/33 ou 33/33 SI fermeture réelle
OPEN_LOCK_COUNT = 1 ou 0 SI fermeture réelle

P1_COMPOSITION_ALREADY_CLOSES = true|false
P2_REFLECTED_COMMON_SINGULAR_DATUM = proved|already_existing|failed
P2_REMAINING_REFLECTION_DEPENDENCE = exact formula
P3_REFLECTED_BLOCK_HOLONOMY_RELATION = theorem/type
P4_REFLECTION_ORIENTATION_CONTINUATION_LAW = theorem/type/none

CONJECTURE_GUIDED_PISTES_USED = yes|no
CONJECTURE_CANDIDATES_TESTED = number
BEST_CONJECTURE_INSPIRED_Q =
BEST_Q_PROVED_WITHOUT_CONJECTURE = true|false
CONJECTURE_IN_PROOF_DEPENDENCIES = false

NEW_SUBSTANTIVE_THEOREMS = list
NO_GO_THEOREMS = list
FIRST_ACTUAL_MISSING_ARROW = exact Lean type or NONE

CHANGES_32_OF_33 = yes|no
CHANGES_OPEN_LOCK_COUNT = yes|no
ORIENTED_FIDELITY_DERIVED = true|false
GRAMMAR_TOWER_ZERO_FIDELITY_OBJECT_33_33 = true|false
RH_DEMONSTRATED = true|false
RIEMANN_HYPOTHESIS_PROVED = true|false
DOCUMENTATION_SYNCED = true
NEXT_SINGLE_ACTION =
```

Valeurs par défaut tant qu'aucune fermeture kernel-checkée n'est obtenue :

```text
CHANGES_32_OF_33 = no
CHANGES_OPEN_LOCK_COUNT = no
ORIENTED_FIDELITY_DERIVED = false
RH_DEMONSTRATED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Le progrès réel attendu de ce tour est soit la fermeture de la surface 33, soit un nouveau
théorème Lean qui réduit réellement l'espace des compositions possibles sans créer de nouveau
verrou.