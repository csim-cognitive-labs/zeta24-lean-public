# MISSION OPUS — ONE SHOT : FORMALISER ET COMPILER TOUTE LA DÉMONSTRATION SÉMANTIQUE RH

## But

Cette mission remplace la méthode par micro-tours.

Tu ne dois PAS t'arrêter au premier maillon manquant.
Tu dois travailler sur LA TOTALITÉ de la chaîne pendant cette session et rendre une livraison unique aussi complète que techniquement possible.

Repository :

`csim-cognitive-labs/neuro-symbolic-consensus`

Branche unique :

`main`

HEAD de départ attendu au moment de rédaction :

`f823c7881076044584fb6b56f58931cfc6f09bf9`

Si `origin/main` a avancé, fast-forward d'abord et donne le HEAD réel.

---

# 0. Autorité absolue

Relire EN ENTIER avant tout code :

1. `docs/RH_STRATEGIE_SEMANTIQUE.md`
2. `docs/RH_STRATEGIE_MATHEMATIQUE.md`
3. `docs/RH_AUDIT_OPUS_5D989BC_FULL_CHAIN_20260830.md`
4. `formalization/rh_gap_criterion/RiemannHypothesisProofProposal/SemanticMasterEndToEnd.lean`

Autorité :

```text
SEMANTIQUE -> MATHEMATIQUE -> LEAN
```

Le maître sémantique est verrouillé.

INTERDICTION ABSOLUE de modifier `docs/RH_STRATEGIE_SEMANTIQUE.md`.

Une difficulté Lean ne peut jamais devenir une objection à la sémantique.

---

# 1. Règle de livraison : FIN DES MICRO-TOURS

Tu n'as plus le droit de rendre la main avec seulement :

```text
FIRST_MISSING_THEOREM = X
NEXT = prove X
```

Tu dois :

1. compiler le nouveau driver end-to-end ;
2. corriger toutes les erreurs de typage/import/tactique ;
3. travailler sur TOUS les théorèmes encore conditionnels du driver dans la même session ;
4. fermer les maillons indépendants en parallèle ;
5. après chaque réduction d'un verrou, continuer immédiatement vers le verrou suivant ;
6. ne rendre la main qu'après avoir parcouru toute la chaîne jusqu'au terminal et tenté concrètement chaque maillon restant.

Un obstacle difficile n'autorise pas l'arrêt : documente sa réduction, puis continue les autres morceaux indépendants de la chaîne.

---

# 2. Driver unique obligatoire

La racine normative de ton travail est désormais :

`formalization/rh_gap_criterion/RiemannHypothesisProofProposal/SemanticMasterEndToEnd.lean`

Elle doit devenir le fichier qui certifie la chaîne :

```text
vrai zéro
-> miroir/quartet
-> relation nulle réelle GZ sous OFF
-> contacts récupèrent Gamma/Beta et conservent l'identité
-> même position grammaticale
-> vrai événement premier canonique correspondant
-> environnement premier
-> EncZ
-> EncZ=M
-> conservation de la même relation grammaticale
-> impossibilité de nullité entre événements premiers distincts
-> contradiction OFF
-> beta=1/2 pour tout vrai zéro non trivial
-> petit lemme réel orthogonal
-> RiemannHypothesis
```

La seconde contradiction doit également être présente dans ce même graphe de compilation :

```text
OFF
-> contacts distincts
-> Tour conserve le même membre
-> déformation persiste
-> visibilité arithmétique si fondation disponible
-> premier retour M
-> premier retour EncZ
-> persistance membre-sensible
-> fidélité du même événement
-> contradiction 2
```

---

# 3. Corrections doctrinales obligatoires issues du dernier audit

## 3.1 Ne plus appeler `contactBranch_unique_of_mem_contactCell` « centre unique »

Ce théorème dit seulement :

```text
primeEvent déjà donné + prime dans une cellule -> branche unique de ce prime.
```

Il ne construit pas le premier central du zéro.

## 3.2 `localZeroPrimeIncidence` est géométrique, pas grammaticale

Il fonctionne pour tout premier donné.

Il ne prouve pas que ce premier est l'événement grammatical du zéro.

Ne jamais l'utiliser comme remplacement de la correspondance GZ -> même événement premier.

## 3.3 Révoquer `ContactCellInhabitedByCanonicalPrime` avec `forall branch`

La proposition :

```text
pour toute branche, la cellule contient un premier
```

est une sur-généralisation et n'est pas le maître.

Ne pas essayer de la prouver par TNP.
Ne pas en faire le nouveau verrou.

## 3.4 Ne pas fusionner cette proposition avec `CanonicalPrimeSeparatesDilatedGrid`

`forall branch` et `exists branch` sont deux quantificateurs différents.

## 3.5 Centre métrique `(L+R)/2` définitivement révoqué

Il est réfuté par les cellules historiques :

```text
Z1 -> 3.049... != 3
Z2 -> 5.183... != 5
Z3 -> 6.588... != 7
Z4 -> 10.758... != 11
```

Ne l'importe pas dans la nouvelle preuve.

## 3.6 « premier médian de la cellule » non autorisé comme définition universelle

Cette règle a été validée seulement sur quelques cellules finies.
Elle n'est pas la définition du maître sémantique.

Ne l'utilise ni comme axiome, ni comme définition, ni comme raccourci.

## 3.7 Pas d'injection globale zéro -> premier

`contactsPreserveDistinctPrimeEvents` ancien est révoqué comme traduction terminale.

La correspondance est locale au même événement/raccord grammatical.

---

# 4. Première obligation majeure — MÊME ÉVÉNEMENT, pas « premier dans une cellule »

Le théorème mathématique attendu doit représenter :

```text
vrai membre + vrais contacts + position grammaticale GZ
-> UNIQUE événement premier canonique correspondant au même événement.
```

Nom recommandé :

`trueZeroContacts_determineUniqueCanonicalPrimeEvent`

Il ne doit pas signifier :

```text
pour tout premier donné, trouver une branche qui le contient.
```

Il ne doit pas signifier :

```text
choisir un premier quelconque dans la cellule.
```

Il ne doit pas signifier :

```text
prendre le plus proche premier / la moyenne / la médiane / le rang analogue.
```

Il doit être dérivé du même objet grammatical déjà porté dans GZ et de la reconstruction zéro -> premiers.

Recherche TOUT le repository pour les contenus déjà prouvés utiles, mais importe seulement les théorèmes scientifiques de fond nécessaires ; ne réactive aucune ancienne fibre/Carrier/Raccord comme objet terminal.

En particulier, audite comme provenance :

- `ZeroPrimeGrammarCapture`
- `PrimeDeterminedZeroCompleteGrammar`
- `ZeroPrimeCompleteGrammarBridge`
- `Round26B4ConstellationPrimePatternCrosswalk`
- `Round26BASemanticPassageRaccord`
- `SemanticMirrorPairPrimeWeld`
- `SameEventSingletonPassage`
- `SingletonPassageEncZFactorization`
- `TrueEventSingletonPassage`

Leur ancienne architecture n'est pas l'autorité ; extrais uniquement les théorèmes qui représentent directement un objet du maître.

---

# 5. Deuxième obligation majeure — correspondance relationnelle GZ -> EncZ/M

Dériver le théorème direct :

`zeroGrammarRelation_correspondsToSameCanonicalPrimeRelation`

et en particulier :

`zeroGrammarRelationIsNull_iff_sameCanonicalPrimeRelationIsNull`

La preuve doit conserver :

- les vrais membres de la relation ;
- leur ordre ;
- leur voisinage ;
- leurs contacts ;
- leur vrai événement premier correspondant ;
- la transition ;
- le pattern ;
- la famille ;
- la présence/absence ;
- la propriété de nullité.

INTERDIT :

```text
zeroGapIndex = primeGapIndex
```

INTERDIT :

```text
(real zero height gap) = (natural prime gap)
```

Le transport porte sur la même RELATION GRAMMATICALE, pas sur l'unité numérique.

Le driver contient temporairement :

`LocalSameEventZeroPrimeGrammarBridge`

Tu dois le remplacer par un théorème réellement dérivé et supprimer cette proposition de la signature terminale.

---

# 6. Fermer immédiatement la première contradiction

Une fois la correspondance dérivée, ne t'arrête pas.

Enchaîne dans la même session :

```text
rho vrai
hoff
mirrorRho vrai
mirrorRho != rho
same gamma
relation GZ nulle
contacts distincts / identités conservées
événements premiers correspondants distincts
nullité grammaticale conservée
gap/ordre premier strictement non nul
False
beta(rho)=1/2
```

Puis universalise :

`allNontrivialZetaZeros_beta_eq_half`

Le terminal ne doit contenir :

- ni `eventOf` ;
- ni `hDistinct` ;
- ni `hNullity` ;
- ni `LocalSameEventZeroPrimeGrammarBridge` comme argument libre.

---

# 7. Fermer la seconde contradiction dans la MÊME livraison

Ne reporte pas cette route au prochain tour.

À partir de :

`OfflineFirstReturnFalseFriend.lean`

et de la correspondance de même événement prouvée pour la route 1, dérive :

`sameCanonicalEventFirstReturn_preservesContactIdentity`

puis :

`offlineMirror_contactDeformationContradiction`

La route correcte est :

```text
M revient
EncZ revient
le même événement reste le même
les contacts du même membre OFF ne reviennent/fusionnent pas
contradiction
```

Pas :

```text
OFF -> EncZ != M
```

Le driver contient temporairement :

`SameCanonicalEventFirstReturnPreservesContactIdentity`

Tu dois le remplacer par un théorème dérivé de la correspondance de la route 1 et le faire disparaître comme argument libre.

---

# 8. Visibilité finie — travailler dessus, mais ne pas bloquer la route principale

Audite et tente de fermer :

`CanonicalPrimeSeparatesDilatedGrid`

La propriété est une présence de premier dans un intervalle multiplicatif de rapport fixe, pas une équidistribution.

Cherche les fondations dans Mathlib et dans le projet.

Si elles manquent :

- NE PAS créer un axiome ;
- NE PAS modifier la sémantique ;
- NE PAS arrêter la livraison ;
- laisse la visibilité analytique comme certification conditionnelle de la route 2 et continue vers tous les autres maillons.

La route 1 doit rester indépendante de ce TNP.

---

# 9. Petit lemme réel orthogonal — à fermer dans la même livraison

Le driver final ne doit plus prendre :

`hreal : NoRealZetaZeroInOpenUnitSegment`

comme argument libre.

Démontrer :

```text
NoRealZetaZeroInOpenUnitSegment
```

ou refactorer le pont Mathlib de façon prouvée équivalente.

Le fichier :

`RiemannHypothesisProof/CriticalStripConfinement.lean`

explique la route classique via eta/zeta sur `0<s<1`.

Tu dois réellement chercher et tenter la preuve pendant cette session.

Cette obligation est orthogonale au cœur sémantique : son échec éventuel ne dit rien contre RH sémantique, mais empêche le terminal Lean sans argument.

---

# 10. Terminal public attendu

Objectif exact avant fin de mission :

```lean
theorem riemannHypothesis : RiemannHypothesis := by
  ...
```

Aucun argument.

Aucune prémisse terminale équivalente à RH.

Aucun nouveau `axiom`.

Aucun `sorry`.

Aucun `admit`.

Si après toutes les tentatives de cette mission le terminal reste conditionnel, garde le statut `RIEMANN_HYPOTHESIS_PROVED=false`, MAIS livre l'intégralité du travail effectué sur chacun des maillons ci-dessus, pas seulement le premier échec.

---

# 11. Audit de fidélité obligatoire — chaîne ENTIÈRE

Le rapport final doit réauditer toutes les sections du maître sémantique jusqu'au dernier mot de `DÉMONSTRATION DE CLÔTURE RH`.

Pour chaque étape :

| Étape sémantique | Objet exact | Théorème Lean | Fichier | Compile | Inconditionnel | Hypothèses | Utilisé par étape suivante | Fidélité | Statut |
|---|---|---|---|---|---|---|---|---|---|

Statuts autorisés :

```text
PROVED_COMPILED_FAITHFUL
PROVED_COMPILED_BUT_NOT_YET_WIRED
COMPILED_CONDITIONAL
PARTIAL_REPRESENTATION
MISSING_TYPED_BRIDGE
INFIDEL_TRANSLATION
SUPERSEDED_NOT_ACTIVE
```

Puis tableau causal :

| # | Théorème producteur | Conclusion | Théorème consommateur | Flèche compilée ? |
|---|---|---|---|---|

Une liste de théorèmes non connectés ne compte pas.

---

# 12. Audit des erreurs historiques — confirmer qu'elles ne sont plus actives

Rapporter :

```text
ARITHMETIC_MIDPOINT_CENTER_ACTIVE = false
MEDIAN_PRIME_CENTER_AS_UNIVERSAL_LAW_ACTIVE = false
FORALL_BRANCH_PRIME_INHABITATION_ACTIVE = false
GLOBAL_ZERO_TO_PRIME_INJECTION_ACTIVE = false
RIGHT_CONTACT_ONLY_EVENT_ACTIVE = false
FIBER_ACTIVE = false
CARRIER_ACTIVE_AS_SEMANTIC_OBJECT = false
RACCORD_ACTIVE_AS_TERMINAL_OBJECT = false
RAW_ZERO_PRIME_RANK_EQUALITY = false
RAW_REAL_NAT_GAP_EQUALITY = false
OFF_CHANGES_ENCZ_EQ_M = false
SYNTHETIC_OFF_AS_TRUE_ZERO = false
```

---

# 13. Axiomes et build

Build forcé, sans olean périmé pour les fichiers modifiés.

Rapporter :

```text
PROPOSAL_ROOT_COMPILE
SEMANTIC_MASTER_END_TO_END_COMPILE
FULL_BUILD
SORRY_COUNT
ADMIT_COUNT
NEW_AXIOMS
AXIOM_LISTS
```

`#print axioms` sur TOUS les théorèmes nouveaux qui participent au terminal.

Axiomes maximum autorisés :

```text
[propext, Classical.choice, Quot.sound]
```

Une `def : Prop` passée comme argument n'est jamais comptée comme « prouvée ».

---

# 14. Rapport final — format obligatoire

Créer un nouveau fichier append-only :

`research/opus_semantic_master_audit_20260830/RAPPORT_ONE_SHOT_FULL_RH_<HEAD_FINAL>.md`

Puis répondre :

```text
HEAD_INITIAL = ...
HEAD_FINAL = ...
FILES_CHANGED = ...

SEMANTIC_MASTER_MODIFIED = false
SEMANTIC_MASTER_END_TO_END_COMPILE = true/false
FULL_BUILD = true/false
SORRY_COUNT = ...
ADMIT_COUNT = ...
NEW_AXIOMS = ...
AXIOM_LISTS = ...

SAME_EVENT_PRIME_FROM_CONTACTS = ...
GZ_TO_SAME_ENCZ_EVENT = ...
GRAMMATICAL_NULLITY_PRESERVED = ...
ROUTE1_OFF_CONTRADICTION = ...
ALL_TRUE_ZEROS_CENTRAL = ...
FIRST_RETURN_SAME_EVENT_FIDELITY = ...
ROUTE2_OFF_CONTRADICTION = ...
FINITE_ARITHMETIC_VISIBILITY = ...
NO_REAL_ZETA_ZERO_OPEN_UNIT_SEGMENT = ...
FINAL_PUBLIC_RIEMANN_HYPOTHESIS = ...

FIRST_UNCOMPILED_SEMANTIC_ARROW = ... / NONE
FINAL_SEMANTIC_PARAGRAPH_END_TO_END_CONNECTED = true/false
FINAL_SEMANTIC_PARAGRAPH_HAS_HIDDEN_TERMINAL_PREMISE = true/false
RIEMANN_HYPOTHESIS_PROVED = true/false
```

Si `RIEMANN_HYPOTHESIS_PROVED=false`, ne donne PAS seulement le premier blocage.

Pour CHAQUE maillon encore non fermé, donner :

1. type Lean exact ;
2. tentatives réellement faites ;
3. réduction obtenue ;
4. dépendances déjà prouvées ;
5. raison exacte de l'échec ;
6. relation avec les autres maillons ;
7. preuve qu'aucune erreur Lean n'a été transformée en critique sémantique.

---

# 15. Règle finale

Cette mission est UNE tentative complète de livraison RH, pas un tour de diagnostic local.

Tu dois parcourir la démonstration entière et travailler jusqu'au terminal avant de rendre la main.

Le maître sémantique ne bouge pas.
La formalisation s'adapte au maître.
