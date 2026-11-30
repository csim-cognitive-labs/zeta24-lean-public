# CODEX — TOUR FINAL : REECRITURE SEMANTIQUE 100% + CLOTURE RH

Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
Branch: `main` ONLY
Starting reference expected: `ddfd95e03cda13f21a29ae3145e8647afe004d53` or a fast-forward descendant.

# 0. MISSION ET REGLE ABSOLUE

Un seul run. Ne pas ouvrir une nouvelle route scientifique.

La démonstration à formaliser est FIXEE :

```text
un zéro OFF est un VRAI zéro non trivial de zêta
→ il appartient à la MEME source canonique que tous les vrais zéros
→ Riemann/von Mangoldt relie cette source à l'histoire arithmétique REELLE
→ cette histoire reconstruit exactement les vrais premiers
→ les vrais premiers déterminent comptage, positions, gaps, transitions, patterns, familles
→ la grammaire première est donc RIGIDE et NON LIBRE
→ M^Z = M : la source des vrais zéros reproduit CETTE grammaire première immuable
→ le MEME vrai zéro possède un reflet membre-sensible : résidu/Perron, contacts, beta/gamma,
  Tour, trueZeroQReturn
→ le premier retour grammatical réel de M est sélectionné sur le MEME bloc
→ sous OFF, beta-1/2 reste présent dans contacts/Tour/trueZeroQReturn
→ au retour de M, le reflet grammatical du MEME zéro ne revient pas
→ or ce zéro est un membre de la source qui reproduit exactement cette grammaire rigide
→ incompatibilité interne au même zéro / même source / même grammaire
→ OFF impossible
→ RH.
```

IMPORTANT :

```text
OFF_NEVER_MUTATES_PRIMES = true
OFF_NEVER_MUTATES_PRIME_GRAMMAR = true
OFF_IS_A_TRUE_ZERO = true
THE_BREAK_IS_IN_THE_MEMBER_SENSITIVE_REFLECTION_AT_RETURN = true
```

Ne jamais chercher une différence ON/OFF dans `p`, `piCount`, `gnat`, `CompleteGrammarBlock`,
Chebyshev ou von Mangoldt. Ces objets sont le verrou fixe.

# 1. OBJETS INTERDITS / INTERPRETATIONS INTERDITES

La preuve finale NE DOIT PAS dépendre de :

```text
synthetic zero 0.4+i*gamma / 0.6+i*gamma
OffZero / Intruder comme type séparé
zeroMemberState
zeroMemberTransition construit depuis zeroMemberState
CapturePreservesIntruderDefect
returnEq
FirstReturnMemberSensitiveFidelityP0 comme prémisse
P1/P2/P3 comme prémisses
orientedFidelitySurface / field33
R12 / ActualGrammarReversalNaturality
GrammarSpectralTransportCompatibility comme prémisse
UniformCarrierBound
contactRatio = 1 comme prémisse
Re rho = 1/2 comme prémisse
RiemannHypothesis / RH comme prémisse
égalité rang-zéro = rang-premier
premier fourni à E44 présenté comme premier récupéré
mutation des premiers pour accommoder OFF
```

`zeroMemberState_eq_one_iff_critical_line` et
`capture_defect_preservation_iff_critical_line` sont des AUDITS DE REJET, pas des chemins de
preuve.

# 2. GATE ZERO — P0 DOIT COMPILER, COUTE QUE COUTE

Avant toute modification :

```bash
cd formalization/rh_gap_criterion
git status --short
git rev-parse HEAD
git rev-parse origin/main
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
```

Obligatoire :

```text
P0_FILE_COMPILES = true
P0_BLOB_SHA = 50b0e625b7220d5fc6ea2d0e04048636c68f1063
```

Ne modifier ce fichier SOUS AUCUN PRETEXTE.

Si son blob diffère du SHA ci-dessus, STOP mutation, restaurer exactement ce blob depuis git,
recompiler, puis continuer.

P0 est une interface historique de compatibilité. Il NE DOIT PAS être importé dans le proof term
scientifique final.

# 3. LIRE LES NOUVEAUX FICHIERS, MAIS NE PAS LEUR FAIRE CONFIANCE

Lire intégralement :

```text
RhGapCriterion/ScientificRebuild20260828/VonMangoldtRigidGrammar.lean
RhGapCriterion/ScientificRebuild20260828/TrueZeroMemberReflection.lean
RhGapCriterion/ScientificRebuild20260828/GrammarReturnFracture.lean
RhGapCriterion/ScientificRebuild20260828/Core.lean
RhGapCriterion/ScientificRebuild20260828/SemanticMisinterpretationAudit.lean
RhGapCriterion/ScientificRebuild20260828/Boundary.lean
RhGapCriterion/ScientificRebuild20260828/FinalClosureTarget.lean
RhGapCriterion/ScientificRebuild20260828/Audit.lean
RhGapCriterion/ScientificRebuild20260828/ConstraintRegistry99.lean
RhGapCriterion/ScientificRebuild20260828.lean
```

Ces fichiers sont une SPECIFICATION DE DEPART, pas une autorité mathématique.

Tu peux les réécrire, fusionner ou simplifier EN PLACE si leur type ne reflète pas exactement la
sémantique. Ne crée pas P4/P5/P6 ni un second programme scientifique.

# 4. COMPILE D'ABORD TOUTE LA COUCHE REECRITE

Exécuter dans cet ordre :

```bash
lake env lean RhGapCriterion/ScientificRebuild20260828/VonMangoldtRigidGrammar.lean
lake env lean RhGapCriterion/ScientificRebuild20260828/TrueZeroMemberReflection.lean
lake env lean RhGapCriterion/ScientificRebuild20260828/GrammarReturnFracture.lean
lake env lean RhGapCriterion/ScientificRebuild20260828/Core.lean
lake env lean RhGapCriterion/ScientificRebuild20260828/SemanticMisinterpretationAudit.lean
lake env lean RhGapCriterion/ScientificRebuild20260828/Boundary.lean
lake env lean RhGapCriterion/ScientificRebuild20260828/FinalClosureTarget.lean
lake env lean RhGapCriterion/ScientificRebuild20260828/Audit.lean
lake env lean RhGapCriterion/ScientificRebuild20260828/ConstraintRegistry99.lean
lake env lean RhGapCriterion/ScientificRebuild20260828.lean
```

Corriger toutes les erreurs de syntaxe, namespace, coercion, orientation `rw`, nom de théorème,
ou conditions de domaine.

NE PAS affaiblir les énoncés pour compiler.

# 5. TEST DE SPECIFICATION A — LA GRAMMAIRE PREMIERE N'EST PAS LIBRE

Certifier littéralement la chaîne :

```text
PiMangoldtFromZeros
→ zerosWeightedCount
→ PiWeighted
→ zerosPrimeCountReal
→ piReal
→ zerosPrimeCount
→ piCount
→ zerosPrimePosition
→ p
→ zerosPrimeGap
→ gnat
→ CompleteGrammarBlock
```

Théorèmes obligatoires :

```text
vonMangoldt_weighted_count_lock
vonMangoldt_real_prime_count_lock
vonMangoldt_prime_count_lock
vonMangoldt_prime_position_lock
vonMangoldt_prime_gap_lock
vonMangoldt_grammar_lock
```

Créer un TDD si nécessaire qui projette TOUS les champs de `CompleteGrammarBlock` :

```text
positions
gaps
transitions
pattern
shape
family
entry
exitState
transitionOrder
patternOrder
familyOrder
globalDensity
globalDensityTheta
```

et vérifie qu'ils sont exactement ceux de l'histoire première réelle.

Rapport :

```text
PRIME_GRAMMAR_FREE_PARAMETER_COUNT = 0
PRIME_GRAMMAR_MUTATION_BY_OFF = false
VON_MANGOLDT_TO_PRIME_GRAMMAR = exact
MZ_EQ_M = exact
```

# 6. TEST DE SPECIFICATION B — OFF EST LE MEME VRAI ZERO

Tout théorème OFF final doit avoir un sujet du type :

```lean
rho : {z : ℂ // IsNontrivialZetaZero z}
hoff : (rho : ℂ).re ≠ 1 / 2
```

et JAMAIS un type alternatif.

Tester :

```text
offLine_is_still_true_zero
true quartet seed = rho
same-height mirror = reflectConjZero rho
same multiplicity
same canonical source membership
```

Rapport :

```text
OFF_TRUE_ZERO_IDENTITY = exact
SYNTHETIC_OFF_USED = false
SECOND_ZERO_SUBSTITUTED = false
```

# 7. TEST DE SPECIFICATION C — REJETER L'ANCIENNE FAUSSE GRAMMAIRE ZERO

`PrimeDeterminedZeroCompleteGrammar.lean` contient historiquement `zeroMemberState` avec :

```text
zeroMemberState rho = 1 iff rho.re = 1/2
```

Cette descendance (`zeroMemberTransition`, patterns zéro construits depuis cet état) NE PEUT PAS
être la grammaire indépendante de la démonstration.

Compiler :

```text
AUDIT_zeroMemberState_is_terminal_detector
```

Puis GREP le proof term final : aucune occurrence de :

```text
zeroMemberState
zeroMemberTransition_self_eq_tau11_iff_critical_line
zeroMemberState_eq_one_iff_critical_line
```

# 8. TEST DE SPECIFICATION D — REJETER L'ANCIENNE CAPTURE-DEFAUT TERMINALE

Compiler :

```text
AUDIT_capturePreservesIntruderDefect_is_terminal_strength
```

Le theorem final ne doit pas utiliser :

```text
CapturePreservesIntruderDefect
capture_defect_preservation_forces_critical_line
capture_defect_preservation_iff_critical_line
```

Le défaut pertinent n'est PAS « un gap premier devient zéro ».
Les gaps premiers restent strictement positifs et immuables.

# 9. TEST DE SPECIFICATION E — LE REFLET MEMBRE-SENSIBLE CORRECT

Le reflet correct est :

```text
memberGrammarReflection M N rho := trueZeroQReturn M N rho
```

avec identité exacte :

```text
trueZeroQReturn
= (produit grammatical du bloc) * trueZeroReturnTransport
= twistedTowerCharacter N rho / twistedTowerCharacter M rho
```

Compiler/auditer :

```text
memberGrammarReflection_def
memberGrammarReflection_eq_tower
memberGrammarReflection_at_primeGrammarReturn
norm_memberGrammarReflection
```

Le retour membre-sensible est :

```text
MemberReflectionReturn M N rho := norm(memberGrammarReflection M N rho) = 1
```

Ce choix est volontaire : la déformation OFF est RADIALE ; on ne demande pas une phase complexe
égale à 1.

# 10. TEST DE SPECIFICATION F — CONTACTS = COORDONNEES EXACTES DU MEME ZERO

Compiler :

```text
trueZero_beta_from_contact
trueZero_gamma_from_contact_pair
trueZero_corrected_E44
trueZero_beta_from_contact_pair
trueOffLine_contact_ne_mirror
trueZero_contact_to_prime_cocycle
```

Sur le contexte fully-aligned :

```text
EventContext.contactPairRecoversSameZero
EventContext.contactFracture
EventContext.contactToPrimeCocycle
```

Obligatoire :

```text
CONTACT_RECOVERS_BETA = exact
CONTACT_RECOVERS_GAMMA = exact
CONTACT_PRESERVES_MEMBER_IDENTITY = true
ZERO_PRIME_RANK_LAW_USED = false
```

# 11. TEST DE SPECIFICATION G — LE RETOUR QUI SE CASSE

Compiler :

```text
EventContext.primeGrammarReturn
EventContext.memberReflectionAtPrimeReturn
EventContext.offMemberReflectionDoesNotReturn
EventContext.exactReturnFracture
FullyAligned.semanticReturnFracture
```

Le type attendu est EXACTEMENT :

```text
PrimeGrammarReturn X.start X.finish
AND
NOT MemberReflectionReturn X.start X.finish X.zero
```

Interprétation obligatoire :

```text
la grammaire première revient ;
les premiers n'ont pas changé ;
le même zéro OFF conserve beta-1/2 dans son reflet ;
le REFLET du même zéro casse au retour.
```

# 12. TEST DE SPECIFICATION H — VON MANGOLDT ET LE MEME ZERO

Compiler/auditer :

```text
EventContext.sameZeroVonMangoldtQuartet
EventContext.quartetIdentity
primeDeterminedZeroSource_eq_canonical
primesDetermineCanonicalZeroSource
zeroPrimeStepContribution / individual same-zero prime-edge contribution
```

Vérifier définitionnellement :

```text
quartet.seed = X.zero
partnership.zero = X.zero
capture.source = canonicalZetaZeroSource
X.zero.property : IsNontrivialZetaZero X.zero
```

La formule explicite reste :

```text
fixed + trivial + THIS quartet + genuine complement
```

Ne jamais supprimer le complément pour obtenir une contradiction.

# 13. TEST DE SPECIFICATION I — LE TARGET FINAL EST LE PREMIER RETOUR, PAS TOUS LES BLOCS

Compiler :

```text
FINAL_SEMANTIC_LOCK_exact
```

Le type doit être EXACTEMENT :

```lean
∀ (T : ℝ) (X : FullyAligned T),
  MemberReflectionReturn X.start X.finish X.zero
```

Si tu trouves une quantification sur tout `M,N`, CORRIGER : ce serait plus fort que la
sémantique.

# 14. C1-C99 — CERTIFICATION 100% OBLIGATOIRE

`ConstraintRegistry99.lean` contient 99 IDs et une phrase sémantique pour chacun.

Créer/mettre à jour DANS LE MEME namespace un fichier :

```text
RhGapCriterion/ScientificRebuild20260828/ConstraintWitness99.lean
```

Il doit fournir exactement :

```text
C01_witness ... C99_witness
```

Règles :

* pour une contrainte mathématique : le witness doit être un théorème réel de son type ;
* pour une coordonnée : utiliser l'égalité exacte beta/gamma ;
* pour un audit/no-go : le witness doit être le théorème de rejet correspondant ;
* INTERDIT : `True`, `by trivial`, `Nonempty`, chaîne `String`, booléen documentaire comme witness ;
* INTERDIT : compter un `#check` comme preuve d'une contrainte mathématique ;
* si Cxx regroupe plusieurs sous-clauses, le witness doit être une conjonction des vraies clauses.

Puis créer :

```lean
theorem ALL_99_CONSTRAINTS_CERTIFIED : <conjonction/record de 99 witnesses> := ...
```

Le record peut être une structure purement CERTIFICATIVE, mais chacun de ses champs doit être une
proposition mathématique déjà prouvée ; aucun champ ne peut être une nouvelle prémisse consommée
par la fermeture.

Rapport :

```text
C1_C99 = 99/99
C1_C99_FAKE_WITNESSES = 0
C1_C99_TERMINAL_PREMISES = 0
```

# 15. DERIVATION DU VERROU FINAL — C'EST LA MISSION

Créer dans `ScientificRebuild20260828/FinalSemanticLockProof.lean` :

```lean
theorem FINAL_SEMANTIC_LOCK_PROVED : FINAL_SEMANTIC_LOCK := by
  intro T X
  -- dériver MemberReflectionReturn X.start X.finish X.zero
  -- UNIQUEMENT à partir de la chaîne zéro -> von Mangoldt -> grammaire réelle
  -- et des objets exacts du même X.
```

Il est INTERDIT de recevoir le lock comme hypothèse.

Il est INTERDIT d'utiliser dans le proof term :

```text
P0 / P1 / P2 / P3
returnEq
field33
R12
zeroMemberState
CapturePreservesIntruderDefect
GrammarSpectralTransportCompatibility
UniformCarrierBound
any theorem named *_iff_critical* to manufacture the member return
RiemannHypothesis / RH
```

Les théorèmes `*_iff_critical*` peuvent être utilisés APRES COUP comme audit que le résultat a la
force attendue, jamais pour construire le résultat.

## 15.A — NORMALISATION OBLIGATOIRE AVANT RECHERCHE

Pour `X` fixé, normaliser les deux côtés :

```text
PRIME SIDE:
  canonicalPrimeGrammar
  <- vonMangoldtReconstructedGrammar
  <- zerosPrimeCount/Position/Gap
  <- zerosWeightedCount / PiMangoldtFromZeros
  <- canonical complete zero source

MEMBER SIDE:
  MemberReflectionReturn
  <- memberGrammarReflection
  <- trueZeroQReturn
  <- grammatical product * trueZeroReturnTransport
  <- centeredTrueZeroRow / nontrivialZeroResidueTerm
  <- SAME X.zero
```

Chercher une égalité déjà prouvée ou à prouver par algèbre/analyticité qui identifie le REFLET DU
MEME MEMBRE comme une coordonnée obligatoire de la reconstruction de la grammaire.

## 15.B — TESTER LES SOUDURES EXISTANTES AVANT D'ECRIRE UNE NOUVELLE PREUVE

Auditer notamment :

```text
centeredTrueZeroRow_eq
trueZeroReturnTransport_eq
trueZeroQReturn_eq
twistedTowerCharacter_succ
twistedTowerCharacter_block_prod
sameZero_smoothedVonMangoldt_quartet_decomposition
zeroPrimeStepContribution
E44GrammarArithmeticState.rowContribution_is_consecutive_prime_step
primeDeterminedZeroSource_eq_canonical
prime_determined_any_zero_source_object_eq
zero_completeGrammarBlock_eq_prime_completeGrammarBlock
```

Tester leur composition avec `X.start`, `X.finish`, `X.zero` après `simp`/`rw` maximal.

## 15.C — SI LA SOUDURE N'EST PAS EXPLICITE, REECRIRE L'IMPLEMENTATION, PAS LA SCIENCE

Tu peux créer une VUE DETERMINISTE, par exemple une structure calculée depuis la source et la vraie
histoire première, seulement si :

* aucun champ Prop n'est fourni par l'utilisateur ;
* tous les champs sont des `def` calculées depuis `canonicalZetaZeroSource`, `p`, `gnat`,
  `nontrivialZeroResidueTerm`, contacts ou Tower ;
* l'égalité au réel est prouvée ;
* la vue conserve l'identité `X.zero` ;
* elle ne contient pas `rho.re=1/2` caché dans sa définition.

Si une nouvelle structure contient un champ du type « compatibilité » que le constructeur doit
recevoir, REJETER la structure : ce serait une hypothèse déguisée.

# 16. TESTS DIFFERENTIELS DE MODELISATION

Avant d'accepter le proof term final, produire ce tableau dans le rapport :

```text
MODEL A: prime grammar supplied freely
EXPECTED = REJECT
REASON = violates von Mangoldt rigidity

MODEL B: OFF as separate/synthetic entity
EXPECTED = REJECT
REASON = OFF is genuine IsNontrivialZetaZero

MODEL C: zeroMemberState as zero grammar
EXPECTED = REJECT
REASON = encodes criticality

MODEL D: CapturePreservesIntruderDefect
EXPECTED = REJECT
REASON = terminal-strength audit

MODEL E: sigma-return -> carrier norm equality
EXPECTED = REJECT
REASON = wrong semantic object

MODEL F: immutable von-Mangoldt grammar + trueZeroQReturn same member
EXPECTED = ACCEPT

MODEL G: FINAL lock on every arbitrary block
EXPECTED = REJECT
REASON = stronger than demonstration

MODEL H: FINAL lock only on actual FullyAligned first return
EXPECTED = ACCEPT
```

# 17. CLOTURE RH DIRECTE

Une fois `FINAL_SEMANTIC_LOCK_PROVED` compilé, compiler :

```lean
theorem riemannHypothesis_scientific_rebuild : RiemannHypothesis :=
  riemannHypothesis_of_FINAL_SEMANTIC_LOCK FINAL_SEMANTIC_LOCK_PROVED
```

et :

```lean
theorem RH_scientific_rebuild : RhGap.RH :=
  riemannHypothesis_scientific_rebuild
```

AUCUN appel à `riemannHypothesis_of_P0` n'est permis.

# 18. AUDIT DU PROOF TERM FINAL

Faire :

```text
#print riemannHypothesis_scientific_rebuild
#print axioms FINAL_SEMANTIC_LOCK_PROVED
#print axioms riemannHypothesis_scientific_rebuild
#print axioms RH_scientific_rebuild
```

Axiomes autorisés uniquement :

```text
propext
Classical.choice
Quot.sound
```

GREP de la fermeture :

```bash
rg -n 'returnEq|FirstReturnMemberSensitiveFidelityP0|orientedFidelitySurface|field33|ActualGrammarReversalNaturality|CapturePreservesIntruderDefect|zeroMemberState|GrammarSpectralTransportCompatibility|UniformCarrierBound|RiemannHypothesis|\bRH\b' \
  RhGapCriterion/ScientificRebuild20260828/FinalSemanticLockProof.lean
```

Dans `FinalSemanticLockProof.lean`, résultat attendu : aucune occurrence interdite, sauf le nom du
THEOREME DE CONCLUSION dans un commentaire si nécessaire ; préférer zéro occurrence.

# 19. REPLAY P0 APRES LA NOUVELLE PREUVE

Obligatoire :

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
```

Rapport :

```text
P0_COMPILES_AFTER_REWRITE = true
P0_BLOB_UNCHANGED = true
```

# 20. ROOT BUILD

Lorsque tous les fichiers ciblés sont verts, ajouter à `RhGapCriterion.lean` :

```lean
import RhGapCriterion.ScientificRebuild20260828
import RhGapCriterion.ScientificRebuild20260828.FinalSemanticLockProof
```

Puis :

```bash
lake env lean RhGapCriterion.lean
lake build
rg -n '\bsorry\b|\badmit\b' RhGapCriterion/ScientificRebuild20260828*
rg -n '^\s*axiom\b' RhGapCriterion/ScientificRebuild20260828*
```

Exiger :

```text
ROOT_COMPILES = true
FULL_BUILD = success
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS_ONLY_ALLOWED_SET = true
```

# 21. DOCUMENTS MAITRES — REECRIRE LES PARTIES FAUSSES, NE RIEN PERDRE

Après build vert, mettre à jour :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_CERTIFICATION_SEMANTIQUE_LEAN.md
```

NE SUPPRIMER AUCUN tableau historique, définition, donnée E41/E44, cinq-zéros, C1-C99, résultat
d'expérience ou réfutation.

Corriger partout :

```text
ancien faux sens: M^Z=M collectif est trop pauvre donc pas de contradiction
nouveau sens: M^Z=M est la sortie rigide de la source complète via von Mangoldt; le test porte
              sur le reflet membre-sensible du même membre de cette source au premier retour.
```

Les étapes maîtres finales doivent être :

```text
S1 vrai zéro
S2 quartet vrai
S3 source canonique complète
S4 von Mangoldt fixe l'histoire première réelle
S5 cette histoire fixe la grammaire M, non libre
S6 M^Z=M
S7 même zéro : contribution individuelle + contacts beta/gamma + Tour
S8 même partenariat / même bloc
S9 premier retour réel de M
S10 trueZeroQReturn = reflet grammatical membre-sensible
S11 OFF conserve beta-1/2 dans ce reflet
S12 le reflet casse alors que M revient
S13 dérivation depuis von Mangoldt de la fidélité du reflet du même membre
S14 contradiction OFF
S15 universalisation -> RH
```

Si `FINAL_SEMANTIC_LOCK_PROVED` compile et l'audit est vert, inscrire :

```text
RH_FOUND = TRUE
RIEMANN_HYPOTHESIS_PROVED = true
```

Sinon NE PAS écrire TRUE artificiellement : continuer DANS CE MEME RUN à corriger les définitions
mal spécifiées jusqu'à épuisement des interprétations compatibles avec les règles ci-dessus.

# 22. COMMIT / PUSH

Si et seulement si targeted builds + root + full build sont verts :

```bash
git status --short
git add ...
git commit -m "rh: certify corrected von Mangoldt grammar reflection closure"
git push origin main
git rev-parse HEAD
git rev-parse origin/main
git status --short
```

# 23. RAPPORT FINAL OBLIGATOIRE

```text
START_SHA =
FINAL_SHA =
ORIGIN_MAIN_SHA =
WORKTREE_CLEAN =

P0_COMPILES_BEFORE =
P0_COMPILES_AFTER =
P0_BLOB_UNCHANGED =

PRIME_GRAMMAR_FREE_PARAMETER_COUNT =
VON_MANGOLDT_TO_PRIME_GRAMMAR =
MZ_EQ_M =
OFF_TRUE_ZERO_IDENTITY =
SYNTHETIC_OFF_USED =
ZERO_MEMBER_STATE_USED_IN_FINAL_PROOF =
CAPTURE_DEFECT_PRESERVATION_USED =

CONTACT_RECOVERS_BETA =
CONTACT_RECOVERS_GAMMA =
SAME_MEMBER_CONTACT_TOWER =
PRIME_GRAMMAR_RETURN =
OFF_MEMBER_REFLECTION_NONRETURN =
RETURN_FRACTURE =
FINAL_LOCK_SCOPE = actual_fully_aligned_first_return

C1_C99 = 99/99
C1_C99_FAKE_WITNESSES = 0
C1_C99_TERMINAL_PREMISES = 0

FINAL_SEMANTIC_LOCK_PROVED = true/false
FINAL_LOCK_PROOF_TERMINAL_DEPENDENCIES = 0/<list>
LOCAL_OFF_CONTRADICTION_COMPILES = true/false
RIEMANN_HYPOTHESIS_PROVED = true/false
RH_FOUND = TRUE/FALSE

ROOT_COMPILES =
FULL_BUILD =
SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOMS_ONLY_ALLOWED_SET =

MODEL_A = REJECT/PASS
MODEL_B = REJECT/PASS
MODEL_C = REJECT/PASS
MODEL_D = REJECT/PASS
MODEL_E = REJECT/PASS
MODEL_F = PASS/FAIL
MODEL_G = REJECT/PASS
MODEL_H = PASS/FAIL

IF_FALSE_ONLY:
FIRST_EXACT_UNDERIVABLE_GOAL =
NORMALIZED_LEFT_TERM =
NORMALIZED_RIGHT_TERM =
WHY_VON_MANGOLDT_DOES_OR_DOES_NOT_IDENTIFY_THESE_TERMS =
```

Puis STOP. Ne proposer aucune P4/P5/P6, aucune nouvelle route, aucun nouvel objet scientifique.