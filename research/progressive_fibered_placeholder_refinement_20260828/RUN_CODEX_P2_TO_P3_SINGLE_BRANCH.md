# Codex — progression UNIQUE P2 → P3, branche unique, SI P0 inchangé

## Mission unique

Continuer la seule trajectoire scientifique autorisée :

```text
P0 -> P1 -> P2 -> P3
```

Il n’existe qu’UNE branche et qu’UN seul SI terminal.

```text
ACTIVE_SCIENTIFIC_BRANCH_COUNT = 1
UNIQUE_TERMINAL_IF_COUNT = 1
OPEN_SCIENTIFIC_QUESTIONS = 0
NEW_ROUTE_TO_SEARCH = 0
NEW_CONSTRAINT_TO_SEARCH = 0
ACTIVE_TERMINAL_IF = P0_FIRST_RETURN_MEMBER_RETURN
```

Le seul SI est celui de P0, conservé littéralement dans P1 puis P2 : au premier retour réel, la mémoire individuelle du même vrai zéro retrouve la même lecture entre le début et la fin.

P3 ne doit PAS créer un nouveau SI, un nouveau terminal, une deuxième branche, un sous-problème scientifique, ni réactiver la propriété historique 33 du TDD comme cible parallèle.

P3 doit seulement ENRICHIR le même P2 avec les rigidités déjà démontrées du même partenariat concernant :

- les deux carriers du même membre et de son miroir ;
- les deux lectures de la même fibre de hauteur ;
- la même hauteur du couple miroir ;
- le défaut radial signé du même couple ;
- la Tour / opérateur radial du même bloc ;
- la récupérabilité du défaut radial depuis cet opérateur lorsqu’un théorème exact existe déjà.

Aucun premier-retour/curl/Perron/holonomie supplémentaire : cela appartient au palier P4.
Aucun quartet/von Mangoldt/comptage global supplémentaire : cela appartient au palier P5.

---

# 1. Autorités à lire AVANT tout code

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_CERTIFICATION_SEMANTIQUE_LEAN.md
research/constraint_closure_retroengineering_20260828/AUDIT.md

RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2.lean
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2TDD.lean
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2AdmissibilityAudit.lean
RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedSameEventContext.lean
RhGapCriterion/Round27DLocalizedPartnership.lean
RhGapCriterion/Round27EFiberedPartnershipTDD.lean
RhGapCriterion/Round26CWTowerContactRigidity.lean
RhGapCriterion/Round26DAContactDefectWelding.lean
```

L’audit D1–D22 n’est PAS une liste de tâches. D1–D22 ne sont ni hypothèses, ni questions, ni branches. Ne créer aucun champ nommé D1, D2, etc. Utiliser seulement les théorèmes existants nécessaires au contenu P3 défini ci-dessous.

---

# 2. Baselines à préserver

Baselines historiques :

```text
P1_CLOSURE_SHA = 59383406f7b88e648423103d054759e2e47929d5
P2_IMPLEMENTATION_SHA = 2415a0576248cce58c7c53deb197f9c921d00b10
P2_GATE0_SOURCE_SHA = 808a25d81f44a708a9e872f1e58501e786c6525d
```

Le HEAD courant contient ensuite des corrections documentaires importantes qui restaurent la doctrine branche unique / SI unique. NE PAS reset, revert ou écraser ces commits.

Au démarrage :

```bash
git status --short
git rev-parse HEAD
git fetch origin main
git rev-parse origin/main
```

Règles Git :

- `main` uniquement ;
- aucune branche ;
- aucun `reset --hard` ;
- aucun revert ;
- préserver tous les commits collaborateurs ;
- ne pousser qu’après compilation verte de la totalité des obligations ci-dessous.

---

# 3. PORTE PRÉALABLE OBLIGATOIRE : replay P0/P1/P2 + Gate 0

Avant de créer P3, rejouer EXACTEMENT les modules existants :

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureTDD.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2TDD.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2AdmissibilityAudit.lean
```

Si l’un de ces modules échoue, STOP : ne pas commencer P3, ne pas modifier P0/P1/P2 pour faire passer le replay, retourner l’erreur exacte.

Si tous sont verts, continuer immédiatement vers P3 dans le même run.

---

# 4. Principe architectural P3

Créer un nouveau module, sans réécrire P2 :

```text
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP3.lean
```

Créer son TDD séparé :

```text
RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP3TDD.lean
```

Définir un objet local :

```text
FiberedFirstReturnClosureP3At X
```

avec comme PREMIER champ obligatoire :

```text
p2 : FiberedFirstReturnClosureP2At X
```

C’est crucial : P3 contient P2 ENTIER. Il ne recopie pas P2, ne reconstruit pas P0, et ne redéfinit surtout pas le SI.

Le terminal P3 doit être accessible UNIQUEMENT comme :

```text
h.p2.p1.returnEq
```

ou projection définitionnellement identique.

Il est interdit d’ajouter un champ `returnEq` propre à P3.

---

# 5. Contenu P3 EXACT : faits déjà démontrés, aucune nouvelle prémisse

Les types Lean exacts des champs doivent être COPIÉS depuis les théorèmes existants après inspection. Ne pas inventer de version plus faible, plus forte ou substitutive.

## P3.1 — carrier direct du même membre

Enregistrer l’identité existante du carrier direct du partenariat avec le carrier canonique de SON vrai membre.

Témoin attendu dans `CanonicalLocalizedZeroPrimePartnership` :

```text
X.partnership.directCarrier_eq
```

Le champ doit conserver exactement le même `X.zero` via `X.partnership_zero` lorsque la réécriture est nécessaire.

## P3.2 — carrier réfléchi du même miroir

Enregistrer l’identité existante du carrier réfléchi avec le carrier canonique du miroir DU MÊME défaut.

Témoin attendu :

```text
X.partnership.reflectedCarrier_eq
```

Le miroir doit être littéralement `X.mirror` ou une expression définitionnellement réductible à ce même objet. Aucun autre zéro de même hauteur.

## P3.3 — fibre directe exacte

Enregistrer la lecture directe de la fibre à la hauteur et à la position horizontale du même membre.

Témoin attendu :

```text
X.partnership.directFiber_eq
```

## P3.4 — fibre réfléchie exacte

Enregistrer la lecture miroir de LA MÊME fibre de hauteur à la position horizontale complémentaire.

Témoin attendu :

```text
X.partnership.reflectedFiber_eq
```

## P3.5 — même hauteur du membre et du miroir

Enregistrer explicitement : même hauteur, même partenariat.

Témoin attendu :

```text
X.partnership.same_height
```

ou le théorème already-welded exact disponible sur `X`.

## P3.6 — défaut radial du partenariat = défaut du même membre

Enregistrer l’identité exacte entre le défaut radial stocké dans le partenariat et la déviation horizontale de `X.zero`.

Témoin attendu :

```text
X.partnership.radial_eq
```

## P3.7 — défaut radial miroir opposé

Enregistrer que le miroir porte la déviation radiale opposée du même défaut.

Témoin attendu :

```text
X.partnership.opposite_radial
```

## P3.8 — opérateur du même bloc = lecture radiale du même défaut

Enregistrer le théorème exact qui identifie l’opérateur du partenariat / du bloc au `blockRadialCrossOperator` du même défaut.

Témoins existants à inspecter :

```text
X.partnership.tdd_radialOperator
X.blockOperator_radial
blockCrossOperator_eq_radial
```

Choisir la forme qui porte littéralement le même `X.partnership` / `X.block` / `X.zero`. Ne pas créer un opérateur parallèle.

## P3.9 — récupération injective du défaut depuis l’opérateur

Si le théorème existant exact est déjà instanciable sans nouvelle hypothèse scientifique, enregistrer la récupérabilité du défaut radial depuis le même opérateur sur le même bloc admissible.

Témoins à inspecter :

```text
radial_defect_recovered_from_operator
CanonicalLocalizedZeroPrimePartnership.radial_defect_recovered_from_operator
```

IMPORTANT : ce champ n’est autorisé que si sa preuve est une application directe d’un théorème déjà compilé utilisant uniquement les admissibilités déjà présentes dans `X`/`X.partnership.block`.

S’il n’existe pas sous la forme exacte attendue, NE PAS ouvrir une question et NE PAS créer une hypothèse. Omettre seulement ce champ de P3 et mentionner dans le rapport `P3_RADIAL_RECOVERY_FIELD_INCLUDED = false`. Cela ne crée aucune question ouverte ; P3 reste défini par les autres faits acquis.

## P3.10 — réalisation de la Tour du même membre

Enregistrer au moins une propriété exacte, déjà démontrée, établissant que le transport/carrier utilisé par le partenariat réalise la Tour Harmonique du même `X.zero`.

Témoin à privilégier après inspection :

```text
X.partnership.tdd_harmonicTower
```

ou un théorème plus direct de `CanonicalLocalizedZeroPrimePartnership` qui porte le même membre.

Ne pas inclure les holonomies de bord dans P3 : elles restent réservées à P4.

## P3.11 — phase de hauteur commune non nulle, seulement si déjà directe

La phase de hauteur commune peut être enregistrée si le théorème existant donne simultanément :

- même hauteur pour les deux branches ;
- phase commune ;
- phase non nulle ;
- opérateur obtenu du même transport en retirant cette phase.

Témoin à inspecter :

```text
X.partnership.tdd_commonHeightPhase
```

Ce champ est facultatif si sa forme actuelle entraîne des objets que le plan réserve à P4. Ne pas élargir P3 pour le forcer.

---

# 6. Ce que P3 NE DOIT PAS contenir

Interdictions absolues dans ce tour :

```text
nouveau SI terminal
nouveau returnEq
orientedFidelitySurface
field33 comme prémisse
R12 / internal naturality
Re(X.zero)=1/2
RiemannHypothesis comme prémisse
contact commun membre/miroir
annulation d'un compteur droit
unitarité
normalité
self-adjointness comme condition de fermeture
nouvelle loi de compensation
nouvelle borne de densité
nouvelle loi de contact
nouvelle correspondance rang zéro = rang premier
nouveau premier retour
nouveau bloc
nouveau zéro de même hauteur
nouvelle branche scientifique
```

Ne pas ajouter à P3 :

- curl ;
- Perron ;
- holonomies terminales du premier retour ;
- quartet von Mangoldt ;
- décomposition globale de formule explicite ;
- énergie globale ;
- budget/comptage.

Ces rigidités restent des faits connus de l’unique branche, mais leur absorption est réservée aux paliers P4/P5 déjà définis. Ce découpage n’est PAS une pluralité de branches.

---

# 7. Proposition universelle P3

Définir :

```text
FirstReturnMemberSensitiveFidelityP3 : Prop :=
  ∀ (T : ℝ) (X : FullyAlignedSameEventContext T),
    FiberedFirstReturnClosureP3At X
```

P3 doit être automatiquement constructible à partir de P2, parce que TOUS les champs nouveaux sont déjà des théorèmes du même `X`/`X.partnership`.

Aucune hypothèse supplémentaire n’est permise dans `P3_of_P2`.

---

# 8. Théorèmes de conservation obligatoires

Compiler obligatoirement :

```text
P2_of_P3
P3_of_P2
P3_iff_P2
P1_of_P3
P0_of_P3
P3_iff_P1
P3_iff_P0
riemannHypothesis_of_P3
P3_of_riemannHypothesis
P3_iff_riemannHypothesis
```

La fermeture RH doit passer par projection :

```text
P3 -> P2 -> P1 -> P0 -> RH
```

Ne pas écrire une deuxième démonstration RH parallèle.

Le théorème `P3_of_riemannHypothesis` n’est qu’un FORCE AUDIT hérité des équivalences P0/P1/P2. Il ne doit jamais être utilisé comme producteur des nouveaux champs structurels ; ceux-ci doivent venir des théorèmes inconditionnels du partenariat.

---

# 9. Contradiction locale P3 : même SI P0, aucune conversion

Créer :

```text
FullyAlignedSameEventContext.contradiction_of_P3
```

La preuve autorisée est uniquement de la forme :

```text
X.liftedMemberDoesNotReturn h.p2.p1.returnEq
```

ou projection définitionnellement identique.

Aucun lemme intermédiaire de conversion du carrier n’est permis.

Le TDD doit vérifier littéralement :

```text
P3_TERMINAL_IF_COUNT = 1
P3_TERMINAL_IF_IS_P0 = true
P3_HAS_OWN_RETURN_EQ_FIELD = false
SAME_ZERO_TERMINAL = true
SAME_START_TERMINAL = true
SAME_FINISH_TERMINAL = true
SAME_CARRIER_TERMS_POS_NEG = true
CONVERSION_STEP_IN_FINAL_CONTRADICTION = false
```

---

# 10. TDD P3 obligatoire

Le TDD doit tester, dans cet ordre :

```text
T1   P0/P1/P2 + Gate0 still replay
T2   P3 stores exactly one P2 object
T3   direct carrier is that of the same X.zero
T4   reflected carrier is that of the same X.mirror
T5   direct fiber uses the same height/member
T6   reflected fiber uses the same height/mirror
T7   same-height theorem is exposed
T8   radial defect belongs to same X.zero
T9   mirror radial defect is opposite
T10  same block operator exposes same radial defect
T11  radial recovery from operator, if exact existing theorem is included
T12  harmonic Tower realization uses same X.zero
T13  P3 -> P2
T14  P2 -> P3 with ZERO additional premise
T15  P3 <-> P2
T16  P3 <-> P1
T17  P3 <-> P0
T18  P3 -> RH
T19  P3 <-> RH
T20  local contradiction is literal h.p2.p1.returnEq vs liftedMemberDoesNotReturn
T21  P3 has no own terminal equality
T22  no historical field33/orientedFidelity premise occurs in P3 construction
```

RED tests :

1. exposer le terminal P3 uniquement via `h.p2.p1.returnEq` ;
2. vérifier qu’un constructeur P3 peut être rempli depuis `H : FirstReturnMemberSensitiveFidelityP2` + théorèmes du contexte, sans aucune autre variable propositionnelle ;
3. grep/audit source pour bannir `orientedFidelitySurface`, `field33`, `RiemannHypothesis` dans le corps de `P3_of_P2`.

---

# 11. Porte 0 P3

P3 hérite de toute l’admissibilité P2 via son champ `p2`.

Ajouter dans le TDD P3 quelques projections explicites montrant que le même objet garde :

```text
vrai zéro non trivial
hauteur positive
cutoff réel
bloc start >= 2
bloc non dégénéré
ratio > 1
source canonique
capture complète
même zéro/même miroir
M^Z = M
```

Il est interdit de recopier ces conditions comme nouvelles hypothèses de P3. Elles sont héritées de P2 / du contexte.

---

# 12. Compilation obligatoire

Après création des deux modules P3 :

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosure.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureTDD.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2TDD.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP2AdmissibilityAudit.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP3.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProgressiveFiberedFirstReturnClosureP3TDD.lean
```

Puis seulement si tout est vert, ajouter l’import racine P3 et exécuter :

```bash
lake build RhGapCriterion
```

Audit obligatoire :

```text
sorry = 0
admit = 0
new axioms = 0
allowed axioms only = propext, Classical.choice, Quot.sound
```

---

# 13. Mise à jour documentaire APRÈS build vert seulement

Si P3 compile entièrement, mettre à jour les trois maîtres sans changer la sémantique :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_CERTIFICATION_SEMANTIQUE_LEAN.md
```

Statut :

```text
ACTIVE_SCIENTIFIC_BRANCH_COUNT = 1
UNIQUE_TERMINAL_IF_COUNT = 1
CURRENT_REFINEMENT_STAGE = P3
NEXT_REFINEMENT_STAGE = P4
P3_PRESERVES_P0_IF = true
P3_ADDS_NEW_SCIENTIFIC_PREMISE = false
OPEN_SCIENTIFIC_QUESTIONS = 0
NEW_ROUTE_TO_SEARCH = 0
NEW_CONSTRAINT_TO_SEARCH = 0
```

Ne modifier aucune autre étape S1–S15 et ne reclasser aucune contrainte C comme nouveau SI.

---

# 14. Rapport obligatoire

Retourner exactement :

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

ACTIVE_SCIENTIFIC_BRANCH_COUNT = 1
UNIQUE_TERMINAL_IF_COUNT = 1
ACTIVE_TERMINAL_IF = P0_FIRST_RETURN_MEMBER_RETURN

P0_MODULE_COMPILES =
P1_MODULE_COMPILES =
P1_TDD_COMPILES =
P2_MODULE_COMPILES =
P2_TDD_COMPILES =
P2_GATE0_COMPILES =

P3_MODULE_COMPILES =
P3_TDD_COMPILES =
P3_STORES_P2_AS_WHOLE =
P3_DIRECT_CARRIER_SAME_ZERO =
P3_REFLECTED_CARRIER_SAME_MIRROR =
P3_DIRECT_FIBER_SAME_MEMBER =
P3_REFLECTED_FIBER_SAME_MIRROR =
P3_SAME_HEIGHT =
P3_RADIAL_DEFECT_SAME_ZERO =
P3_MIRROR_RADIAL_OPPOSITE =
P3_OPERATOR_RADIAL_SAME_BLOCK =
P3_RADIAL_RECOVERY_FIELD_INCLUDED =
P3_HARMONIC_TOWER_SAME_ZERO =

P3_TO_P2_COMPILES =
P2_TO_P3_COMPILES =
P3_IFF_P2_COMPILES =
P3_IFF_P1_COMPILES =
P3_IFF_P0_COMPILES =
P3_RH_CLOSURE_COMPILES =
P3_IFF_RH_COMPILES =

P3_HAS_OWN_RETURN_EQ_FIELD = false
P3_RETURN_EQ_IS_LITERAL_P0_FIELD =
SAME_ZERO_TERMINAL =
SAME_START_TERMINAL =
SAME_FINISH_TERMINAL =
SAME_CARRIER_TERMS_POS_NEG =
CONVERSION_STEP_IN_FINAL_CONTRADICTION = false
ORIENTED_FIDELITY_USED_AS_PREMISE = false
HISTORICAL_FIELD33_USED_AS_PREMISE = false
NEW_SCIENTIFIC_PREMISES = 0

ROOT_COMPILES =
FULL_BUILD =
SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOMS_ONLY_ALLOWED_SET =

CURRENT_REFINEMENT_STAGE = P3
NEXT_REFINEMENT_STAGE = P4
P4_IMPLEMENTED_THIS_RUN = false
RH_CLOSED_UNDER_P3 =
UNCONDITIONAL_RH_PROVED = false
COLLABORATOR_CHANGES_PRESERVED =
```

---

# 15. Stop condition absolue

Si tout est vert : pousser sur `origin/main` puis STOP.

NE PAS commencer P4.
NE PAS chercher une nouvelle propriété.
NE PAS ouvrir une nouvelle question.
NE PAS créer une deuxième branche.
NE PAS modifier le SI P0.

Le résultat attendu est uniquement : **le même unique placeholder terminal P0, désormais porté par un P3 plus riche en rigidités déjà démontrées, sans aucune augmentation du nombre de SI.**