# Tour 10EK — Codex — progression forte vers le producteur terminal RH

```text
DATE = 2026-08-19
EXECUTOR = Codex
AUTHORITATIVE_BRANCH = main
WORK_BRANCHES_ALLOWED = false
WEB_ALLOWED = false
PROMPT_PREPARATION_PARENT_SHA = 86bae1fee5c1f41a939c68d7a9c28e3307b4dd09
EXPECTED_RUNTIME_HEAD_INITIAL = FOURNI PAR L'OPERATEUR AU LANCEMENT
```

Ce tour part de la situation nettoyée après invalidation de l'ancienne provenance 10EJ. Il doit
faire DEUX choses dans la même exécution :

1. remettre le VPS exactement sur le dernier `origin/main`, compiler et réauditer l'état réel ;
2. progresser au maximum vers la seule fermeture encore ouverte, sans transformer une
   reformulation de RH en prémisse.

Aucun nouveau tour ne doit être demandé simplement parce qu'une sous-route échoue. Si une
sous-route est fermée par un type/no-go exact, documente-la puis poursuis immédiatement la route
suivante autorisée dans CE tour.

---

# 0. PROTOCOLE GIT/VPS ABSOLU — AVANT TOUTE ANALYSE

Lis d'abord `AGENTS.md` et `docs/RH_TOUR_EXECUTION_PROTOCOL.md`.

Sur le VPS, dans le dépôt réel :

```bash
git switch main
git fetch --prune origin
git status --short
git branch --show-current
git rev-parse HEAD
git rev-parse origin/main
git ls-remote origin refs/heads/main
git log -1 --oneline
```

Règles :

- si le worktree est sale : NE JETTE RIEN, NE RESET RIEN, STOP et rapporte exactement les fichiers ;
- si la branche n'est pas `main` : STOP ;
- si local `main` est en retard mais fast-forwardable et propre :

```bash
git pull --ff-only origin main
```

- si local est en avance ou divergé : STOP, aucun rebase automatique ;
- après le pull éventuel, les trois SHA suivants doivent être identiques :

```bash
git rev-parse HEAD
git rev-parse origin/main
git ls-remote origin refs/heads/main | awk '{print $1}'
```

- ils doivent aussi être EXACTEMENT égaux au `EXPECTED_RUNTIME_HEAD_INITIAL` fourni par
  l'opérateur avec ce prompt.

Ensuite seulement :

```bash
HEAD_INITIAL="$(git rev-parse HEAD)"
printf 'HEAD_INITIAL=%s\n' "$HEAD_INITIAL"
```

Le SHA doit être complet, 40 caractères.

## Nettoyage physique des anciennes refs historiques

Le programme est `main`-only. Les anciennes refs suivantes ont été préalablement neutralisées
sur le même commit que `main`, mais peuvent encore exister nominalement :

```text
agent/tour-10eh-audit-evidence
assistant/round26-ez-carrier-33-integration
assistant/round26-fc-global-laurent-provenance
```

Pour chacune : vérifie d'abord que `git rev-parse <ref> == git rev-parse main` et qu'il n'existe
aucun commit unique. Seulement dans ce cas, supprime la ref distante et locale. Si une ref a
retrouvé du contenu unique, STOP et rapporte les SHA ; ne fusionne pas à l'aveugle.

État exigé ensuite : `main` seule ligne de travail RH, aucune nouvelle branche créée.

---

# 1. BUILD DE RÉFÉRENCE ET CERTIFICATION INITIALE

Avant tout nouveau Lean :

```bash
cd formalization/rh_gap_criterion
lake build
```

Enregistre le nombre RÉEL de jobs de cette exécution.

Scanne la cible formelle :

```bash
rg -n '\bsorry\b|\badmit\b|^\s*axiom\b' RhGapCriterion RhGapCriterion.lean
```

Ne compte pas des commentaires comme preuves, mais signale séparément les occurrences textuelles.

Vérifie le socle d'axiomes avec les `#print axioms` des théorèmes terminaux et des nouveaux
modules. Le socle autorisé reste :

```text
[propext, Classical.choice, Quot.sound]
```

État TDD NON NÉGOCIABLE à réauditer dans le Lean réel :

```text
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES_PROVED = 32/32
REAL_CARRIER_TOTAL = 32/33
OPEN_LOCK_COUNT = 1
TERMINAL_LOCK = orientedFidelitySurface
ACTIVE_EXTRA_ASSUMPTION_COUNT = 0
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Si un compteur documentaire diffère du type Lean réel, corrige le DOCUMENT, pas le Lean pour
faire correspondre le nombre attendu.

---

# 2. RÉAUDIT 10EJ/10EJ-REDO — SANS REJOUER LES IMPASSES

Lis intégralement :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md
docs/RH_TDD_INVARIANTS.md
research/tour10ej_peer_review_closure_20260819/STATUS.md
research/tour10ej_peer_review_closure_20260819/REPORT.md
research/tour10ej_redo_20260819/CODEX_PROMPT.md
```

Puis les modules au minimum :

```text
Round26DNTwistedTowerCocycle.lean
Round26EEGrammarFinitenessSubstitution.lean
Round26CPPrimeChannelPoleIsolation.lean
Round26CUPrimeChannelCompletion.lean
Round26ESOrientedPrincipalPartGeneric.lean
Round26ETCrossTrueZeroPole.lean
Round26EUOperatorWeldDichotomy.lean
Round26EKPrimeHeightCrossFiber.lean
Round26ELPrimeHeightCrossOperatorFiber.lean
Round26ENGrammarTowerZeroFidelityObject.lean
Round26EXCanonicalTrueZeroCarrier.lean
Round26EZCanonicalCarrierCore.lean
Round26FBReflectedSourceAudit.lean
Round26FCGlobalLaurentProvenance.lean
Round26FDOrientedResidueCarrierWeld.lean
Round26FDPerronCarrierHolonomy.lean
Round26FEAccumulatedCarrierResidueRealization.lean
Round26FGSixWayTerminalSocketMatrix.lean
Round26FHCentralPrimePivotCarrier.lean
Round26FIPivotReflectionCovarianceAudit.lean
Round26FJSingleLockComposition.lean
Round26FKCanonicalCorrelationReflection.lean
Round26FLGenericPrimeCell.lean
Round26FMXiLocalReflectionAudit.lean
ZetaPerronResidueInterface.lean
ZetaConjugationOrbit.lean
ZetaReflectionMultiplicity.lean
P4Port/Analysis/SpecialFunctions/CompletedXi.lean
P4Port/NumberTheory/LSeries/ZetaFunctionalEquation.lean
```

Confirme par type, pas par commentaire :

```text
FL_GENERIC_CELL_VALID = true|false
FM_XI_GENERIC_CONTROL_VALID = true|false
CORR_CONNECTED_CONTINUATION_EXISTS = true|false
GRAMMAR_FINITE_IMPLIES_TRANSPORT_RETURN = false|regression
```

Trois routes sont interdites tant qu'aucun nouveau théorème indépendant ne change leur statut :

1. `finitude grammaticale -> retour/bornitude du transport` : 10DK la réfute explicitement ;
2. continuation de `Corr` fabriquée ou `tsum` utilisé hors domaine ;
3. dérivée/log-dérivée de `xi` prise seule : 26-FM montre que c'est un contrôle générique.

---

# 3. DISCIPLINE ANTI-CIRCULARITÉ — POUR CHAQUE NOUVEAU Q

Avant toute utilisation d'un candidat `Q`, consigne :

```text
Q_STATEMENT = type Lean exact
Q_PROVENANCE = théorèmes/objets exacts
USES_TRUE_ZERO_ESSENTIALLY = true|false
USES_PRIME_CHANNEL_ESSENTIALLY = true|false
RADIAL_SENSITIVE = true|false
TRUE_FOR_GENERIC_STRIP_POINT = true|false
SURVIVES_RADIAL_DEFORMATION = true|false
USES_FREE_CORR = true|false
USES_CHOSEN_NORMALIZATION = true|false
RH_IMPLIES_Q = true|false|unknown
Q_IMPLIES_ORIENTED_FIDELITY = true|false|unknown
ORIENTED_FIDELITY_IMPLIES_Q = true|false|unknown
CLASS = PRODUCER_CANDIDATE | GENERIC_CONTROL | TERMINAL_REFORMULATION | FALSE | VACUOUS | DEFINITIONAL | PACKAGING | OPEN_EXTERNAL_STRENGTH
```

Un énoncé équivalent à l'un des objets suivants est TERMINAL, jamais un producteur :

```text
Re rho = 1/2
entry01 = entry10
|H| = 1
normality / self-adjointness / unitarity du détecteur
source = reflectedSource
CommonFactorWeldAt
GrammarSpectralTransportCompatibility
LoopPowerBoundedAt
orientedFidelitySurface
RiemannHypothesis
```

Ne renomme jamais une de ces propositions pour la présenter comme nouvelle loi.

---

# 4. FRONT A PRIORITAIRE — TERME RÉGULIER CANONIQUE DU CANAL PREMIER

C'est la priorité absolue du tour.

Le dépôt possède déjà :

```text
primeGrammarChannelContinuation
meromorphicOrderAt_primeGrammarChannelContinuation_zero = -1   si 1/2 < Re rho
residue_primeGrammarChannelContinuation_zero = -m(rho)
residue_primeGrammarChannelContinuation_eq_carrier_source_mul
```

Et `ZetaPerronResidueInterface.lean` possède déjà :

```lean
exists_logDeriv_eventuallyEq_principal_add
logDeriv_sub_principal_isBigO
neg_logDeriv_riemannZeta_sub_principal_zero_isBigO
```

Le premier théorème factorise localement une fonction analytique :

```text
f(s) = (s-rho)^m * g(s)
g analytique
g(rho) != 0
logDeriv f(s) = m/(s-rho) + logDeriv g(s)
```

Donc NE TE CONTENTE PAS d'une borne `O(1)`. Tente la LIMITE canonique réelle.

## A1 — existence d'une limite régulière de `-ζ'/ζ`

Pour tout zéro `rho`, prouve un énoncé de forme :

```lean
∃ c : ℂ,
  Tendsto
    (fun s => -logDeriv riemannZeta s
      + (zetaZeroMultiplicity rho : ℂ) / (s-rho))
    (𝓝[≠] rho) (𝓝 c)
```

Utilise le `g` analytique/non nul de la factorisation locale et la continuité de `logDeriv g`.

Puis prouve l'UNICITÉ de `c` via l'unicité de la limite. Avant toute définition par
`Classical.choose`, il faut :

```lean
∃! c : ℂ, Tendsto (...) (𝓝[≠] rho) (𝓝 c)
```

Seulement après cette unicité, une définition canonique est autorisée, par exemple un nom du
type :

```text
zetaLogDerivRegularDatum rho
```

Le nom exact est libre ; la propriété caractérisante, elle, doit être le type d'autorité.

`Classical.choose` est acceptable UNIQUEMENT après `∃!`, jamais pour choisir une normalisation.

## A2 — terme régulier du vrai canal premier

Pour un vrai zéro droit `rho` avec `1/2 < Re rho`, utilise

```text
primeGrammarChannelContinuation
  = -logDeriv riemannZeta - s * primePowerCorrectionMellin s
```

et l'analyticité de `primePowerCorrectionMellin` pour prouver l'unique limite :

```text
primeGrammarChannelContinuation(s)
  + m(rho)/(s-rho)
    -> zetaLogDerivRegularDatum(rho)
       - rho * primePowerCorrectionMellin(rho)
```

ou la formule exacte obtenue par Lean.

Ce datum doit être construit depuis le canal premier RÉEL, sans `Corr`, sans secteur fictif et
sans continuation ponctuelle vacue.

Sorties obligatoires :

```text
PRIME_CHANNEL_REGULAR_DATUM_EXISTS = true|false
PRIME_CHANNEL_REGULAR_DATUM_UNIQUE = true|false
FIRST_MISSING_TYPE_A = exact Lean type | NONE
```

---

# 5. FRONT B — RÉFLEXION DU TERME RÉGULIER : ZÊTA + CONJUGAISON + ÉQUATION FONCTIONNELLE

Si A produit le datum, compose immédiatement les actifs EXISTANTS au lieu de fabriquer une
symétrie :

```text
ZetaConjugationOrbit.riemannZeta_conj
ZetaConjugationOrbit.zetaZeroMultiplicity_conj
ZetaReflectionMultiplicity
Complex.completedRiemannZeta_one_sub / zeta_functional_equation
Complex.riemannXi_one_sub
reflectConjZero
```

Le partenaire terminal du carrier est `reflectConjZero rho = 1 - conj rho`, donc la preuve doit
composer explicitement :

```text
conjugaison : rho -> conj rho
équation fonctionnelle : conj rho -> 1 - conj rho
```

et NON confondre `1-rho` avec `1-conj rho`.

## B1 — dériver la loi de log-dérivée sur voisinage ÉPOINTÉ

Dérive l'équation fonctionnelle dans une forme valide hors des zéros/pôles, avec TOUS les termes
Gamma/pi/polynomiaux explicites.

Ne totalise pas une égalité au zéro pour l'interpréter comme partie régulière. La stratégie est :

1. identité sur un voisinage épointé ;
2. soustraction des parties principales `±m/(s-rho)` ;
3. passage à la limite ;
4. seulement alors relation des termes réguliers.

## B2 — relation exacte des data réguliers sur l'orbite

Cherche un théorème vrai-zéro du type :

```text
regularDatum(reflectConjZero rho)
  = conj(regularDatum rho) + EXPLICIT_CORRECTION(rho)
```

La correction doit être calculée depuis les facteurs de l'équation fonctionnelle ; aucune
constante libre.

Puis effectue le test de force :

```text
TRUE_FOR_GENERIC_STRIP_POINT ?
RADIAL_SENSITIVE ?
RH_IMPLIES_Q ?
Q_IMPLIES_RH ?
```

Une relation qui vaut pour tout point par simple équation fonctionnelle est `GENERIC_CONTROL`.
Elle ne devient producteur que si la combinaison avec la ZÉROÏTÉ et la provenance première
supprime réellement une liberté qui survit au point générique.

Sorties :

```text
REGULAR_DATUM_REFLECTION_LAW = theorem | NONE
USES_ZEROHOOD_ESSENTIALLY = true|false
RADIAL_SENSITIVE = true|false
FIRST_MISSING_TYPE_B = exact Lean type | NONE
```

---

# 6. FRONT C — SOUDURE AU CARRIER : TESTER, PAS SUPPOSER

Le carrier réel possède :

```text
source
accumulationConstant M = source / towerCharacter(p M,rho)
carrierBaseLaurentDatum rho M = accumulationConstant M * carrierOrientedResidue rho
```

et les théorèmes :

```text
canonicalCarrier_toBlockHolonomy_eq_towerCharacter_ratio
carrierBaseLaurentDatum_ratio_eq_blockHolonomy
carrierBaseLaurentDatum_ratio_eq_crossTransport_zero_one
carrierBaseLaurentDatum_reflected_ratio_eq_crossTransport_one_zero
```

Le but n'est PAS de poser un nouveau `CommonFactorWeldAt`. Il faut vérifier si le datum régulier
obtenu en A/B apparaît DÉJÀ dans une projection analytique du carrier ou dans une identité de
changement de base.

## C1 — audit des sommes accumulées du carrier

Exploite :

```text
canonicalCarrier_toAccumulatedSectorPartialFrom_eq_shifted
```

qui donne exactement :

```text
accumulated sector from base M
 = accumulationConstant M
   * raw sector evaluated at s + (rho - 1/2)
```

Cherche si, pour deux bases `M<N`, une même singularité/limite canonique du facteur de droite
permet d'identifier le quotient des `accumulationConstant` SANS supposer une égalité terminale.

Le quotient lui-même vaut déjà l'holonomie ; ce n'est pas une découverte. Le producteur doit
venir d'une propriété analytique indépendante de la base, dérivée du vrai canal premier.

## C2 — test de soudure du datum régulier

Teste toutes les compositions naturelles de TYPE entre :

```text
prime regular datum
carrier source
accumulationConstant M
carrierBaseLaurentDatum rho M
canonicalCarrier.toBlockHolonomy M N
reflected carrier equivalents
```

Pour chaque tentative, reporte le PREMIER mismatch de type exact.

Interdiction absolue : définir un facteur `A` par division afin de rendre la soudure vraie. C'est
exactement la vacuité déjà démontrée par `twoFactorWeld_always_satisfiable`.

Si une soudure canonique réelle est prouvée, enchaîne IMMÉDIATEMENT jusqu'à :

```text
holonomy rho 2 4 = holonomy (reflectConjZero rho) 2 4
-> TrueZeroReflectedCrossOperator rho 0 1
   = TrueZeroReflectedCrossOperator rho 1 0
-> orientedFidelitySurface
-> GrammarTowerZeroFidelityObject
-> RiemannHypothesis
```

Chaque flèche doit être un théorème Lean exact déjà présent ou ajouté ce tour.

---

# 7. FRONT D DE SECOURS — PREMIER JET LOCAL, PAS UNE NOUVELLE THÉORIE

Si le terme régulier A/B est construit mais classé `GENERIC_CONTROL` ou reste insuffisant après
C, NE TERMINE PAS LE TOUR immédiatement.

Teste un cran supplémentaire, mais un seul : la dérivée du germe régularisé au zéro.

Une fois la singularité soustraite et l'extension analytique canonique obtenue, son `deriv` au
point est un datum canonique. Établis :

```text
FIRST_REGULAR_JET_EXISTS = true|false
FIRST_REGULAR_JET_REFLECTION_LAW = theorem | NONE
FIRST_REGULAR_JET_WELD_TO_CARRIER = theorem | NONE
```

Même audit anti-circularité.

Ne crée pas une tour infinie de jets. Si valeur régulière + premier jet ne soudent pas au
carrier, documente le no-go exact et passe au Front E.

---

# 8. FRONT E DE SECOURS — CORR : UNIQUEMENT SI LE DÉPÔT FOURNIT UNE NOUVELLE BORNE RÉELLE

Réaudite rapidement si un théorème nouveau, postérieur aux anciens rapports, prouve désormais
une borne suffisante pour les sommes partielles adjacentes.

La cible connue est de classe :

```lean
∃ C : ℝ, 0 <= C ∧
  coeffPartialSumBound
    (fun k => if 2 <= k then
      grammarPrimeStateChi3 k * grammarPrimeStateChi3 (k+1) else 0)
    C (1/2 : ℝ)
```

ou son équivalent exact après décalage.

- si AUCUN théorème nouveau : `CORR_ROUTE = OPEN_EXTERNAL_STRENGTH`, ne perds pas de temps ;
- si une borne réelle est présente : construis la continuation CONNECTÉE du vrai canal et
  reprends `Round26FKCanonicalCorrelationReflection` ;
- aucune interpolation numérique ou hypothèse de cancellation ne devient une prémisse Lean.

---

# 9. EXPÉRIENCES — SEULEMENT POUR TESTER UNE FORMULE DÉRIVÉE

Ne lance pas d'exploration numérique générique.

Si B ou D produit une formule explicite de réflexion du terme régulier/jet, crée un script
reproductible dans :

```text
research/tour10ek_regular_part_producer_20260819/
```

et teste :

1. plusieurs vrais zéros déjà disponibles localement dans le dépôt ;
2. des points génériques de même hauteur mais déplacés radialement ;
3. `rho` et `reflectConjZero rho` ;
4. la taille du résidu numérique de l'identité.

Objectif : détecter immédiatement une identité générique faussement présentée comme
vrai-zéro-spécifique. Les résultats numériques ne sont JAMAIS une prémisse Lean.

---

# 10. CORRECTIONS LEAN ET QUALITÉ

Crée au maximum les modules réellement nécessaires, avec noms séquentiels après `Round26FM`,
par exemple `Round26FN...`, `Round26FO...`, etc. N'utilise pas ces noms si un module existant
porte déjà le contenu.

Exigences :

```text
SORRY = 0
ADMIT = 0
NEW_AXIOMS = NONE
NO_NATIVE_DECIDE_FOR_ANALYTIC_FACT
NO_FLOAT_PROOF
NO_TERMINAL_ASSUMPTION
NO_FREE_CONTINUATION
NO_CHOSEN_WELD_FACTOR
```

Après chaque sous-chaîne importante, compile le module ciblé. À la fin :

```bash
lake build
```

Le build global doit être vert.

---

# 11. MISE À JOUR OBLIGATOIRE DES PROGRÈS

Mets à jour DANS LE MÊME TOUR :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md
```

La matrice globale de `RH_STRATEGIE_MATHEMATIQUE.md` reste l'autorité.

Pour chaque nouvelle pièce, ajoute/ajuste :

```text
SEMANTIC_STEP
LEAN_THEOREMS
LEAN_FILES
ASSUMPTIONS
CORE_DEPENDENT
DEFINITIONAL
PARAMETERS
V_SCORE
R_SCORE
E_SCORE
CORRECTION_REQUIRED
```

Ne change les compteurs 32/33 ou `OPEN_LOCK_COUNT=1` que si une preuve Lean de la modification
existe réellement.

Crée :

```text
research/tour10ek_regular_part_producer_20260819/REPORT.md
```

Le rapport doit distinguer :

```text
THEOREM_PROVED
GENERIC_CONTROL
TERMINAL_REFORMULATION
NO_GO_PROVED
OPEN_EXTERNAL_STRENGTH
EXPERIMENT_ONLY
```

---

# 12. CRITÈRE DE SUCCÈS

## SUCCESS_A — fermeture réelle

Accepter uniquement si le dépôt contient un terme Lean fermé de type :

```lean
RiemannHypothesis
```

sans hypothèse supplémentaire terminale/RH-équivalente, avec build global vert et axiomes
historiques seulement.

## SUCCESS_B — producteur nonterminal réel

Sinon accepter une progression forte seulement si un nouveau `Q` vérifie :

```text
DERIVED_FROM_REAL_OBJECTS = true
USES_TRUE_ZERO_ESSENTIALLY = true
USES_PRIME_CHANNEL_ESSENTIALLY = true
RADIAL_SENSITIVE = true
TRUE_FOR_GENERIC_STRIP_POINT = false
USES_FREE_CORR = false
USES_CHOSEN_NORMALIZATION = false
NOT_EQUIVALENT_TO_RH = true
NOT_EQUIVALENT_TO_ORIENTED_FIDELITY = true
COMPOSES_STRICTLY_CLOSER_TO_SURFACE_33 = true
```

et si la distance restante est donnée par UN TYPE Lean exact.

## SUCCESS_C — no-go décisif

Si A-D échouent, le tour n'est utile que s'il ferme formellement une classe entière de faux
producteurs et identifie le prochain type minimal sans invention.

---

# 13. COMMIT/PUSH DIRECT MAIN ET SYNCHRONISATION FINALE VPS

Une fois les tests terminés :

```bash
git status --short
git add <uniquement les fichiers du tour>
git commit -m "formalization(rh): Tour 10EK canonical regular-part producer audit"
git push origin main
```

Puis OBLIGATOIREMENT :

```bash
git fetch origin main
HEAD_FINAL="$(git rev-parse HEAD)"
REMOTE_FINAL="$(git rev-parse origin/main)"
LS_REMOTE_FINAL="$(git ls-remote origin refs/heads/main | awk '{print $1}')"
MERGE_BASE="$(git merge-base "$HEAD_INITIAL" "$HEAD_FINAL")"
git status --short
printf 'HEAD_INITIAL=%s\nHEAD_FINAL=%s\nREMOTE_FINAL=%s\nLS_REMOTE_FINAL=%s\nMERGE_BASE=%s\n' \
  "$HEAD_INITIAL" "$HEAD_FINAL" "$REMOTE_FINAL" "$LS_REMOTE_FINAL" "$MERGE_BASE"
```

Conditions finales :

```text
HEAD_FINAL != HEAD_INITIAL si fichiers modifiés
HEAD_FINAL = REMOTE_FINAL = LS_REMOTE_FINAL
MERGE_BASE = HEAD_INITIAL
WORKTREE_FINAL = clean
BRANCH_FINAL = main
```

Si un push concurrent a avancé `origin/main`, NE REBASE PAS silencieusement. Réévalue la
concurrence, intègre uniquement par méthode sûre compatible avec `main` et rapporte la lignée
réelle. Le SHA final annoncé doit toujours être celui qui contient effectivement les fichiers du
tour.

---

# 14. SORTIE CONSOLE FINALE OBLIGATOIRE

Imprime exactement :

```text
TOUR_10EK_DONE = true
BRANCH = main
VPS_SYNCED_TO_START_SHA = true|false
HEAD_INITIAL = <40-char sha>
HEAD_FINAL = <40-char sha>
ORIGIN_MAIN_FINAL = <40-char sha>
WORKTREE_FINAL = clean|dirty
OLD_RH_BRANCH_REFS = deleted|still_present_with_reason
FULL_BUILD = green|red
FULL_BUILD_JOBS = integer
SORRY = integer
ADMIT = integer
NEW_AXIOMS = exact list
TDD_FIELD_COUNT = integer
NONTERMINAL_SURFACES_PROVED = x/32
REAL_CARRIER_TOTAL = x/33
OPEN_LOCK_COUNT = integer
PRIME_CHANNEL_REGULAR_DATUM = theorem | NONE
REGULAR_DATUM_REFLECTION_LAW = theorem | NONE
FIRST_REGULAR_JET = theorem | NONE
NEW_PRODUCER = theorem | NONE
NEW_PRODUCER_CLASS = PRODUCER_CANDIDATE | NONE
FIRST_ACTUAL_MISSING_ARROW = exact Lean type | NONE
ORIENTED_FIDELITY_DERIVED = true|false
RIEMANN_HYPOTHESIS_PROVED = true|false
GLOBAL_MATRIX_UPDATED = true|false
MASTER_DOCS_SYNCHRONIZED = true|false
```

Puis donne une conclusion scientifique de 10 lignes maximum fondée uniquement sur les types
compilés.

Ne substitue jamais une hypothèse à une difficulté. Ne déclare jamais une identité générique
« vrai-zéro spécifique ». Ne déclare jamais un détecteur « producteur ». Le but de ce tour est
soit de fermer RH, soit de construire le premier producteur canonique réellement nouveau, soit
de réduire le verrou à un type plus précis qu'avant — sans régression de la chaîne 32/33.
