# OPUS — RÉALIGNEMENT TOTAL RH SUR LES DEUX MAÎRES

## Autorités

Lire intégralement, dans cet ordre :

1. `docs/RH_STRATEGIE_SEMANTIQUE.md` — autorité absolue, lecture seule.
2. `docs/RH_STRATEGIE_MATHEMATIQUE.md` — traduction mathématique normative.
3. `CLAUDE.md` et `AGENTS.md` — gouvernance uniquement.
4. ensuite seulement le Lean existant.

Travailler uniquement sur `main`.

Enregistrer le SHA du maître sémantique avant et après et certifier qu'il est strictement inchangé.

# INTERDICTION PRIORITAIRE

Ne créer AUCUNE nouvelle condition de fermeture, aucun verrou C0/C1/C2/C3/C4 ou analogue, aucune hypothèse terminale, aucun `Bridge`, `Raccord`, `Carrier`, `Surface`, `Socket`, `Occurrence`, `Anchor`, `Event` ou `def ... : Prop` servant de substitut à un acquis du maître.

Les §§25–30 du maître sémantique sont des acquis de la stratégie à traduire et à composer fidèlement :

```text
équivalence grammaticale exacte entre lecture zéro et lecture première ;
conservation des événements, voisinages, relations, transitions, patterns, familles, ordre et nullité ;
identité membre-sensible conservée par les contacts ;
aucun degré de liberté indépendant pour les écarts ;
contradiction grammaticale directe du miroir OFF ;
visibilité arithmétique finie de la déformation OFF ;
non-compensation individuelle.
```

Ne pas reclasser ces acquis comme questions ouvertes ou nouvelles prémisses.

# RÈGLE D'ONTOLOGIE

```text
1 objet sémantique = 1 objet mathématique = 1 objet Lean public actif.
```

Retirer de la racine active les duplications conceptuelles historiques, notamment les familles de noms :

```text
True...
CanonicalPrimeEvent...
Occurrence...
Anchor...
Carrier...
Surface...
Socket...
Fiber...
Bridge...
Raccord...
eventOf...
```

Réutiliser les preuves mathématiques valides sous les objets et noms canoniques ; ne pas supprimer une preuve utile uniquement à cause de son ancien emballage.

# CONTACTS

Un seul système public de contacts du même zéro :

```text
LeftContactForZero rho stage
RightContactForZero rho stage
ContactPairForZero rho stage
```

La Tour change la lecture par `stage`; elle ne crée aucun autre système de contacts.

Les contacts doivent prouver directement :

```text
ContactsRecoverGammaForZero
ContactsRecoverBetaForZero
ContactsRecoverZeroIdentity
ContactsPreserveZeroGrammarPosition
ContactsPreserveZeroNeighborhood
ContactsPreserveGapForZero
ContactsPreserveTransitionForZero
ContactsPreservePatternForZero
ContactsPreserveFamilyForZero
ContactsPreserveOrderForZero
```

# CHAÎNE CANONIQUE À FORMALISER

```text
ZeroTrivial / ZeroNonTrivial
→ conjugaison / miroir fonctionnel / quartet / multiplicité
→ contacts uniques du membre
→ récupération Gamma / Beta / identité / position grammaticale
→ cellule / centre / vrai premier central / environnement premier du même événement
→ CompleteNonTrivialZeroSource
→ ZeroGrammar membre-sensible
→ GapForZero / transitions / patterns / familles / ordre
→ HarmonicTower du même membre
→ PrimeHistory canonique
→ ChebyshevRelation / VonMangoldtRelation
→ PrimeHistoryFromZeros = PrimeHistory
→ équivalence grammaticale exacte §§25–26
→ contradiction directe §27
→ contradiction indépendante §§28–30
→ bloc premier / premier retour §§33–34
→ universalisation
→ RiemannHypothesis.
```

# ROUTE 1 — REPRODUIRE EXACTEMENT §27

Hypothèses de contradiction uniquement :

```text
ZeroNonTrivial rho
BetaForZero rho ≠ 1/2
```

Composer :

```text
FunctionalMirrorForZeroIsZeroNonTrivial
FunctionalMirrorPreservesGamma
FunctionalMirrorComplementsBeta
FunctionalMirrorEqualsZeroIffCentral
```

pour obtenir deux vrais membres distincts à la même hauteur.

Dans `ZeroGrammar`, conserver séparément les deux membres et établir la relation réelle :

```text
GapForZero(rho, FunctionalMirrorForZero rho) = 0.
```

NE PAS remplacer cette relation par `GapForPrime = 0` et NE PAS inventer un théorème du type « distinct zero members imply non-null zero gap » : ce n'est pas la contradiction du maître.

Les contacts conservent séparément l'identité des deux membres et leur place grammaticale.

Utiliser ensuite directement l'équivalence grammaticale exacte des §§25–26 : les mêmes événements identifiés par les contacts, dans le même ordre, portent les mêmes relations grammaticales ; événement, voisinage, relation d'écart, transition, pattern, famille, ordre, présence/absence et nullité ne peuvent être substitués pendant la lecture première.

La contradiction est alors exactement celle du §27 : l'histoire première canonique est formée de premiers distincts et ordonnés ; la relation grammaticale nulle portée par deux événements distincts ne peut être absorbée sans identifier deux premiers distincts ou détruire leur ordre ; `PrimeHistoryIsImmutable` et la rigidité Chebyshev/von Mangoldt interdisent ces deux issues.

Produire sans hypothèse supplémentaire :

```lean
theorem NonCentralFunctionalMirrorContradictsPrimeGrammar
    (rho : ℂ)
    (hz : ZeroNonTrivial rho)
    (hoff : BetaForZero rho ≠ 1 / 2) : False
```

puis :

```text
ZeroNonTrivialIsCentralFromPrimeGrammar
```

Aucun transport préalable dans la Tour n'est nécessaire pour cette contradiction.

# ROUTE 2 — REPRODUIRE EXACTEMENT §§28–30

Repartir du même vrai membre et du même miroir, sans appeler la route 1.

Composer directement les acquis :

```text
même Gamma ;
Beta complémentaires et différents sous OFF ;
contacts distincts ;
défaut radial non nul ;
HarmonicTower conserve le même membre, Gamma, Beta, contacts et défaut radial ;
la déformation devient arithmétiquement visible à un étage fini ;
elle modifie la rencontre de la cellule avec l'histoire première : présence d'un événement, écart, transition, pattern ou comptabilité locale ;
la lecture reste membre-sensible ;
compensation collective ≠ effacement individuel ;
PrimeHistoryFromZeros = PrimeHistory ;
PrimeHistory est immuable et rigidifiée par Chebyshev/von Mangoldt.
```

Produire directement :

```lean
theorem NonCentralContactDeformationContradictsPrimeHistory
    (rho : ℂ)
    (hz : ZeroNonTrivial rho)
    (hoff : BetaForZero rho ≠ 1 / 2) : False
```

sans créer une nouvelle condition intermédiaire servant de verrou.

# PREMIER RETOUR

Formaliser directement §§33–34 avec les objets `PrimeBlock` et `FirstReturnForPrime` du maître mathématique.

Le même zéro est relu aux deux bords par ses contacts et la Tour ; Gamma et Beta restent ceux du même membre ; sous OFF le défaut radial persiste ; `PrimeHistory` effectue réellement son premier retour au même état grammatical. Ne pas remplacer la preuve du même membre par un `Prop` à fournir.

# DÉ-DUPLICATION OBLIGATOIRE

Avant modification, dresser un tableau exhaustif :

```text
SEMANTIC_OBJECT
CANONICAL_MATH_OBJECT
CURRENT_LEAN_REPRESENTATIONS
VALID_THEOREMS_TO_REUSE
DUPLICATES_TO_REMOVE_FROM_ACTIVE_GRAPH
```

Aucune ligne de ce tableau ne peut introduire un objet absent des deux maîtres.

# CERTIFICATION

Rapporter :

```text
HEAD_INITIAL
HEAD_FINAL
SEMANTIC_MASTER_SHA_INITIAL
SEMANTIC_MASTER_SHA_FINAL
SEMANTIC_MASTER_CHANGED=false

ACTIVE_SECOND_ONTOLOGY_NAMES
DUPLICATE_SEMANTIC_OBJECTS
SECOND_CONTACT_SYSTEM_PRESENT
INVENTED_CLOSURE_CONDITIONS_PRESENT

SORRY_COUNT
ADMIT_COUNT
NEW_AXIOMS
FULL_BUILD

ROUTE_1_DIRECT_SEMANTIC_CHAIN_STATUS
ROUTE_2_DIRECT_SEMANTIC_CHAIN_STATUS
FIRST_RETURN_STATUS
RIEMANN_HYPOTHESIS_STATUS
```

Axiomes admis uniquement :

```text
[propext, Classical.choice, Quot.sound]
```

Ne jamais modifier le maître sémantique pour faciliter Lean. Ne jamais créer un nouvel obstacle formel absent du maître pour expliquer une non-clôture.
