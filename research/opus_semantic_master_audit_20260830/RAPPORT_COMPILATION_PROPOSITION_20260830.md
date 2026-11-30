# OPUS — COMPILATION DE LA PROPOSITION LEAN FIDÈLE

Mission : `research/opus_semantic_master_audit_20260830/RUN_OPUS_COMPILE_FAITHFUL_PROPOSAL_20260830.md`

Le maître sémantique `docs/RH_STRATEGIE_SEMANTIQUE.md` **n'a pas été modifié**.
Aucun raisonnement `LEAN → sémantique` n'a été employé : tout ce qui suit est une observation
sur des énoncés Lean écrits par la proposition elle-même, ou sur des théorèmes que le noyau a
vérifiés.

---

## 1. Ce qui a été fait

La racine `RiemannHypothesisProofProposal` a été ajoutée au `lakefile.toml` par glob (piège du
graphe de build) et **compile entièrement**, avec la racine active et la racine historique, en
`sorry = 0`, `admit = 0`, aucun axiome nouveau.

Corrections de compilation (aucune ne touche un énoncé sémantique porteur) :

| fichier | correction | nature |
|---|---|---|
| `TrueZeroContacts.lean` | `1 - beta ≠ 0` par `sub_ne_zero_of_ne` au lieu de `linarith` sur un `Ne` | tactique |
| `CanonicalPrimeFirstReturn.lean` | l'état grammatical extrait du bloc, car `CompleteGrammarBlock n k` est indexé par `n` et deux blocs à deux positions ne vivent pas dans le même type | typage |
| `OfflineContactDeformationContradiction.lean` | `div_le_div_of_nonpos_of_le`, dépliage de `TrueZeroGrammarEvent.gamma` | tactique |

Le seul point non trivial est le second : la comparaison directe demandée était mal typée.
L'état grammatical retenu contient **tous** les champs du bloc sauf le champ de LOCALISATION
`positions` (et ses agrégats cumulés). Ce n'est pas un affaiblissement : le théorème
`canonicalPrimePositions_neverReturn` démontre que `positions` ne peut jamais revenir, donc
l'inclure aurait rendu la notion de premier retour vide.

---

## 2. Résultats nouveaux, tous démontrés sans hypothèse

### Phase A — contacts et Tour propres à la proposition

Compilent tels quels : récupération de Gamma, de la phase et de Beta ; injectivité
membre-sensible de la paire de contacts ; contacts distincts sous OFF ; défaut radial
indépendant de l'étage ; `mirrorCellDilation` ; dilatation exacte des deux contacts ; facteur
égal à un exactement au centre ; persistance à toute branche et tout étage.

### Phase B — reconstruction et grammaires exactes

Compilent tels quels, sous les quatorze noms directs exigés. La couche est **réelle** : la
chaîne remonte à `smoothedZeroFormula`, qui somme la formule explicite sur
`{rho // IsNontrivialZetaZero rho}` **tout entier**, puis à l'inversion de Möbius et à
`posOfCount`. Ce n'est en aucun cas le lemme élémentaire `p ≠ q → max − min > 0`.

### Phase C — la fonction `eventOf` concrète

Nouveau fichier `ContactReconstructedGrammarIndex.lean`. La correspondance est **construite**,
pas postulée, et elle respecte toutes les interdictions : ni sélecteur libre, ni
`if … then … else`, ni moyenne, ni médiane, ni plus proche premier, ni rang de zéro.

```text
membre → ses deux contacts → sa cellule → position grammaticale RECONSTRUITE
contactReconstructedIndex branch stage e = RhGap.zerosPrimeCount ⌊contact droit⌋
```

Elle passe bien par la source des zéros : l'égalité avec `RhGap.piCount` est le **théorème**
`zeroSource_reconstructsCanonicalPrimeCount`, pas la définition.

Démontrés : la lecture est entièrement déterminée par le membre ; deux événements de même paire
de contacts portent le même événement premier ; et
`canonicalPrimeEventRelationIsNull e₁ e₂ ↔ e₁ = e₂` (par stricte croissance de `RhGap.p`).

### Phase F — premier retour

Compile, et deux résultats nouveaux : le premier retour est **unique**, et
`zeroSource_reconstructs_canonicalPrimeFirstReturn` démontre que la source des vrais zéros
produit **exactement les mêmes retours, aux mêmes bords** — ce n'est pas une seconde
classification.

### Phase E — la déformation OFF est bien visible à étage fini, à hauteur positive

C'est l'avancée principale de ce passage.

`offlineMirrorContactDeformation_visibleAtFiniteStage_of_positive_gamma` est **démontré** :
pour tout vrai membre hors centre de hauteur `gamma > 0`, il existe une branche et un étage
fini où les deux cellules lisent des premiers différents. La preuve est exactement la
géométrie de la Tour : les contacts du miroir sont le translaté logarithmique fixe et non nul
`mirrorLogShift` des contacts du membre, l'étage est choisi assez grand pour que le sliver
ouvert tienne dans la cellule, et un premier canonique y tombe.

Elle consomme **une** entrée arithmétique classique nommée,
`CanonicalPrimeSeparatesDilatedGrid` : sur une progression géométrique de pas fixe et pour une
largeur multiplicative fixe, un premier finit par tomber dans le sliver. C'est
l'équidistribution de `log p` modulo un pas fixe, conséquence du théorème des nombres premiers.
**Mathlib v4.31.0 ne la contient pas** : ni le TNP, ni le tauberien de Wiener–Ikehara ;
`Nat.exists_prime_lt_and_le_two_mul` (Bertrand) ne donne que le sliver de rapport 2, ce qui est
insuffisant pour un facteur de dilatation arbitrairement proche de un. La Phase E prévoyait
explicitement cette entrée.

---

## 3. Les trois obligations qui ne sont pas devenues des théorèmes, et leur but Lean exact

Conformément à la mission, chaque but est donné littéralement, et rien n'a été reformulé pour
le faire disparaître.

### 3.1 N2 — `offlineContactDeformation_changesReconstructedPrimeGrammar`

**Démontré :**

```lean
offlineContactDeformation_changesReconstructedPrimeGrammar_iff_allCentral :
  offlineContactDeformation_changesReconstructedPrimeGrammar
    ↔ ∀ e : TrueZeroGrammarEvent, e.beta = 1 / 2
```

N2 n'est pas un lemme vers la conclusion : c'est la conclusion.

La cause est structurelle et compilée, non conjecturale.
`zeroSource_reconstructsCanonicalPrimeGrammar n k` démontre `reconstruit = canonique` pour
**tout** bloc, inconditionnellement, parce que la formule explicite somme sur l'ensemble RÉEL
des zéros non triviaux, quel qu'il soit. Un membre hors centre y est un membre comme un autre.
La conclusion `∃ n k, reconstruit ≠ canonique` est donc réfutée par un théorème déjà compilé.

C'est **exactement §22 du maître** — OFF ne modifie pas la grammaire première — porté par le
noyau. La conséquence est que la déformation, bien que visible dans la lecture d'une cellule
(§ 2 ci-dessus), ne se propage pas au bloc reconstruit :

```lean
contactReadingDifference_leavesReconstructedGrammarUnchanged :
  (lecture miroir ≠ lecture membre) → primeGrammarReconstructedFromZeros n k
                                        = canonicalPrimeGrammar n k
```

C'est le point d'arrêt exact de la seconde route.

### 3.2 N1 — `offlineMirrorContactDeformation_visibleAtFiniteStage`

Sous la forme universelle écrite dans la proposition, N1 est **réfutée à hauteur négative** :

```lean
canonicalPrimeReadingOfContactCell_eq_empty_of_gamma_neg :
  e.gamma < 0 → canonicalPrimeReadingOfContactCell e branch stage = ∅
```

parce que `R / L = exp (stage * pi / gamma) ≤ 1` dès que `gamma < 0` : la cellule est
dégénérée à toute branche et tout étage, pour le membre comme pour le miroir. Or tout vrai
événement possède un partenaire de hauteur strictement négative et de même position radiale —
son conjugué. D'où :

```lean
offlineMirrorContactDeformation_visibleAtFiniteStage_forces_allCentral :
  offlineMirrorContactDeformation_visibleAtFiniteStage
    → ∀ e : TrueZeroGrammarEvent, e.beta = 1 / 2
```

C'est un défaut d'orientation de l'énoncé, pas de la sémantique : la forme corrigée, à hauteur
strictement positive, est démontrée (§ 2). Il suffit de restreindre N1 à `0 < e.gamma`, ce que
la conjugaison permet sans perte.

### 3.3 L1 et L2 — les deux obligations de la Phase C

Elles ne sont pas devenues des théorèmes, et le compilateur dit précisément pourquoi. Sur la
lecture CONCRETE, elles se réduisent à deux énoncés qui portent sur **le même couple** et sur
**la même quantité** :

```lean
mirrorReadsTheSameGrammaticalPosition branch stage :=            -- ce que L2 exige
  ∀ e, RhGap.piCount ⌊e.functionalMirror.rightContact branch stage⌋₊
     = RhGap.piCount ⌊e.rightContact branch stage⌋₊

mirrorReadsADistinctGrammaticalPosition branch stage :=          -- ce que L1 exige
  ∀ e, e.beta ≠ 1/2 →
     RhGap.piCount ⌊e.functionalMirror.rightContact branch stage⌋₊
   ≠ RhGap.piCount ⌊e.rightContact branch stage⌋₊
```

et ces deux exigences sont incompatibles dès qu'un vrai membre hors centre existe :

```lean
contactIndex_obligations_conflictOnTheMirrorPair :
  e.beta ≠ 1/2 →
  contactsPreserveDistinctPrimeEvents (contactCanonicalPrimeEvent branch stage) →
  zeroGrammarNullityIsPreservedInPrimeGrammar (contactCanonicalPrimeEvent branch stage) →
  False
```

Ce n'est pas propre à cette lecture. L'énoncé est quantifié sur **toutes** les
correspondances :

```lean
no_eventOf_satisfiesBothObligations_of_offlineZero :
  e.beta ≠ 1/2 →
  ¬ ∃ eventOf, contactsPreserveDistinctPrimeEvents eventOf
             ∧ zeroGrammarNullityIsPreservedInPrimeGrammar eventOf
```

Une erreur d'encodage ne peut donc pas expliquer la non-clôture : la conclusion vaut
simultanément pour toutes les fonctions `eventOf` possibles, corrigées, améliorées ou
entièrement différentes.

Ce que cela dit, et ne dit pas :

* cela **ne rouvre aucun acquis sémantique** et ne demande **aucune loi nouvelle** au maître ;
* cela dit que, tel qu'écrit dans la proposition, le couple (L1, L2) a la **force exacte** de
  la conclusion cherchée, parce que L1 et L2 se rencontrent sur la paire membre/miroir et y
  demandent la réponse opposée à la même question arithmétique — un premier tombe-t-il, ou non,
  dans le sliver ouvert par `mirrorCellDilation` ;
* le geste manquant est donc la **dérivation** demandée par la Phase C, `contacts → même membre
  → position grammaticale conservée`, dans une forme où la position grammaticale n'est pas lue
  par une quantité que le sliver déplace. Aucune des couches déjà compilées ne fournit une
  telle lecture, parce que la couche de reconstruction est agrégée sur l'ensemble des zéros et
  n'est indexée par aucun membre individuel.

---

## 4. Interdictions respectées

Aucun `Fiber`, `Raccord`, `Carrier`, `Surface`, `Socket`, `Witness`, `DefectColumn`,
`NullEntry`, `NullityTransport` dans la proposition ni dans sa clôture d'imports. Aucune route
`(A)/(B)`. Aucun `CenterPointSeparatesMirror`. Aucun `CenterPrimeEvent := ℂ → ℕ`. Aucun
attachement `if mu = … then p else …`. Aucune règle de centre promue en loi. Aucun paramètre
OFF dans la définition de l'histoire première. Aucune égalité brute hauteur = écart premier.
Aucun rang zéro = rang premier. `sorry = 0`, `admit = 0`, axiomes nouveaux = 0.

---

## 5. Rapport final

```text
HEAD_INITIAL=d9cbd38e
FULL_BUILD=OK (9091 jobs)
PROPOSAL_BUILD=OK
SORRY_COUNT=0
ADMIT_COUNT=0
NEW_AXIOMS=0
AXIOMS=propext, Classical.choice, Quot.sound

TRUE_CONTACTS_COMPILE=OUI
HARMONIC_TOWER_COMPILE=OUI
ZERO_GRAMMAR_COMPLETE=OUI
ZERO_SOURCE_RECONSTRUCTS_CANONICAL_PRIME_GRAMMAR=OUI (14/14 noms)
CANONICAL_PRIME_EVENT_COMPLETE=OUI
CONTACTS_PRESERVE_DISTINCT_PRIME_EVENTS=NON (but exact en 3.3)
ZERO_GRAMMAR_NULLITY_PRESERVED_IN_PRIME_GRAMMAR=NON (but exact en 3.3)
FIRST_OFF_CONTRADICTION_UNCONDITIONAL=NON
FINITE_STAGE_OFF_DEFORMATION_VISIBLE=OUI à gamma>0, sous CanonicalPrimeSeparatesDilatedGrid
                                     NON à gamma<0 : cellule vide, N1 y est réfutée
OFF_DEFORMATION_CHANGES_RECONSTRUCTED_GRAMMAR=NON — démontré équivalent à la conclusion
SECOND_OFF_CONTRADICTION_UNCONDITIONAL=NON
CANONICAL_PRIME_FIRST_RETURN_COMPILE=OUI (+ unicité, + retours reconstruits identiques)
ALL_NONTRIVIAL_ZEROS_ON_CRITICAL_LINE=NON
RIEMANN_HYPOTHESIS_PROVED=false

LEGACY_IMPORTS_REMAINING=1 (RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar,
                            provenance de la couche de reconstruction, comme prévu)
CLASSICAL_INPUTS_NAMED=2 (NoRealZetaZeroInOpenUnitSegment : pont Mathlib, orthogonal ;
                          CanonicalPrimeSeparatesDilatedGrid : TNP, Phase E uniquement)
EXTRA_SEMANTIC_OBJECTS_INTRODUCED=CanonicalPrimeGrammarState (projection sans le champ de
                                  localisation, imposée par le typage ; aucun champ
                                  grammatical perdu)
LEAN_TO_SEMANTIC_REASONING_USED=false
SEMANTIC_MASTER_MODIFIED=false
```
