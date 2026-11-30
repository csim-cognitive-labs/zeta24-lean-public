# Hypothèse architecturale — identité de l'objet 33/33

Date : 2026-08-19
Base auditée : `e6f730a378d805d2b2daac86f67b4be155867be0`
Statut : HYPOTHÈSE ARCHITECTURALE CONFIRMÉE ET INTÉGRÉE PAR LE TOUR 10EM.

## 1. Pourquoi cette note existe

Les Tours 10EK et 10EL ont cherché un producteur non terminal de `orientedFidelitySurface` à partir de plusieurs routes analytiques. Elles ont correctement conclu qu'aucun producteur admissible ne provenait de ces routes. Cependant, le reverse-engineering des 33 propriétés du TDD suggère que le problème a pu être posé à un niveau trop bas : les 33 surfaces ne décrivent pas naturellement 33 faits indépendants, mais les projections attendues d'un seul objet de partenariat.

Cette note conserve l'hypothèse avant toute modification du TDD, de la stratégie mathématique ou de la formalisation.

## 2. Conclusion principale

L'objet recherché n'est vraisemblablement ni `M^Z=M` seul, ni `PrimeHeightCrossPairFiber` seule, ni `canonicalCarrier` seul, ni `TrueZeroReflectedCrossOperator` seul.

Le profil des 33 propriétés pointe vers l'objet sémantique suivant :

> **le partenariat canonique zéros ↔ premiers, fibré au niveau d'un vrai couple miroir individuel, sur le même bloc premier et dans la même tour.**

Autrement dit :

```text
partenariat global : G^Z ↔ M^Z = M
                 |
                 | restriction / instanciation sur un vrai couple miroir
                 v
partenariat fibré individuel
    - vrai zéro rho
    - zéro réfléchi rho*
    - même hauteur
    - même grammaire partenaire M
    - même bloc premier
    - mêmes points d'ancrage
    - même tour harmonique
    - deux orientations tau15 / tau51
    - deux carriers individuels
    - même provenance collective
    - différence radiale opposée
                 |
                 v
cohérence orientée du même partenariat
```

Le représentant mathématique local le plus proche déjà construit est `CanonicalTrueZeroTransformedGrammarCarrier`, mais l'objet sémantique complet doit également porter explicitement son appartenance au `ZeroPrimeGrammarCapture` / à `M^Z=M` de la constellation dont le vrai zéro est membre.

## 3. Ce que les 33 propriétés imposent ensemble

### A. Identité du vrai membre et du couple

1. `zeroCarrierSurface`
2. `individualMemberSurface`
3. `reflectedZeroSurface`
4. `sameHeightSurface`
5. `reflectedRadialSurface`

Ces surfaces imposent un vrai membre individuel, son miroir réel, leur hauteur commune et leur différence radiale opposée.

### B. Grammaire partenaire

6. `grammarRigidSurface`
7. `grammarProjectionSurface`
8. `grammarCompositionSurface`
9. `grammarReturnSurface`
10. `chi3GrammarSurface`

Ces surfaces imposent une grammaire première réelle, rigide et composable. Mais le TDD actuel exprime ces propriétés sur la grammaire canonique `M` en général ; il ne contient pas explicitement la relation disant que ce `M` est précisément le côté premier de la capture de la constellation contenant le vrai zéro considéré.

### C. Orientations locales du même bloc

11. `tau15Surface`
12. `tau51Surface`
13. `inverseTransitionSurface`
14. `crossNonCoboundarySurface`

Ces surfaces imposent deux orientations inverses réelles d'un même graphe grammatical, avec une obstruction orientée non triviale.

### D. Fibre individuelle à hauteur fixée

15. `fiberPairSurface`
16. `tau15FiberSurface`
17. `tau51FiberSurface`

Ces surfaces imposent que le vrai zéro et son miroir soient deux positions radiales de la même fibre de hauteur, et que les deux orientations soient conservées séparément dans cette fibre.

### E. Tour harmonique

18. `harmonicTowerSurface`
19. `towerMultiplierSurface`
20. `grammarTowerSupportSurface`

Ces surfaces imposent que la fibre individuelle soit transportée dans la même tour et que la grammaire sélectionne réellement son support.

### F. Transport du même vrai couple sur le même bloc

21. `trueZeroTransportSurface`
22. `commonTransportSurface`
23. `commonHeightPhaseSurface`

Ces surfaces imposent que les deux lectures soient les transports du vrai zéro et de son miroir sur le même bloc, avec la même phase de hauteur.

### G. Provenance première

24. `primeChannelSurface`
25. `meromorphicSurface`

Ces surfaces imposent que la fibre soit réellement une composante du canal premier et qu'une provenance vrai-zéro subsiste.

### H. Différence propre isolée

26. `radialDefectSurface`
27. `radialOperatorSurface`

Ces surfaces concentrent la différence restante en un défaut radial orienté : une fois grammaire, hauteur, bloc et transport communs retirés, il ne reste que la séparation du couple autour de la ligne critique.

### I. Symétries non terminales

28. `reflectionReciprocitySurface`
29. `involutionSurface`
30. `adjointSurface`
31. `ttStarSurface`
32. `tStarTSurface`

Ces surfaces décrivent la géométrie du couple et de ses deux orientations sans imposer leur égalité.

### J. Fidélité orientée

33. `orientedFidelitySurface`

Le champ terminal dit que les deux réalisations orientées sont cohérentes. Il ne doit pas être posé comme axiome ou comme définition du porteur.

## 4. Anomalie d'architecture du TDD actuel

`GrammarTowerZeroFidelityObject` est une structure dans `Prop` qui agrège des surfaces déjà prouvées. Elle ne contient actuellement aucun champ explicite de type :

```text
THIS_TRUE_ZERO_PAIR
  belongs to THIS zero-side capture
AND THAT capture's prime-side IS THIS M
AND canonicalCarrier rho / canonicalCarrier rho*
  are the two individual fibers of THAT SAME capture.
```

En particulier, le TDD ne contient pas explicitement `ZeroPrimeGrammarCapture`, `canonicalCapture`, `encodeZeroGrammar` ou l'égalité `M^Z=M` comme relation entre le vrai membre individuel et la grammaire utilisée par les champs 6–32.

Cela signifie que les 32 surfaces peuvent être simultanément vraies dans le même `Prop` sans être formellement les propriétés intrinsèques d'un seul objet de données / partenariat.

C'est un candidat sérieux pour expliquer pourquoi le projet obtient `32/33` tout en continuant à chercher un producteur externe : la relation d'identité du porteur commun a pu être omise du TDD lui-même.

## 5. Post-fibre : pourquoi les anciens no-go ne décident plus la question

Les audits antérieurs à la construction de `PrimeHeightCrossPairFiber` et de `CanonicalTrueZeroTransformedGrammarCarrier` restent valides sur les objets qu'ils auditaient. Ils ne peuvent toutefois pas décider ce que l'objet enrichi post-fibre peut transporter.

Le post-fibre apporte au minimum :

- vrai zéro et miroir dans la même fibre de hauteur ;
- orientations tau15/tau51 conservées séparément ;
- carrier de données pures portant vrai zéro, miroir, sources, grammaire, transition signée, tour et cocycle ;
- holonomies du carrier et de son réfléchi identifiées aux deux entrées du transport cross réfléchi ;
- reconstruction complète du transport depuis ces deux holonomies sans donnée externe.

La bonne question post-fibre n'est donc plus « M^Z=M seul transporte-t-il le défaut ? », mais :

> **le carrier individuel post-fibre est-il formellement la fibre du partenariat `G^Z ↔ M^Z=M` correspondant au même cas réel ?**

## 6. Niveau sémantique exact

La stratégie sémantique actuelle contient déjà les ingrédients : partenariat, reconstruction, capture, porteur commun, tour, deux branches, fidélité. Mais elle ne nomme pas explicitement l'objet intermédiaire qui transforme le partenariat global en un partenariat local attaché au vrai couple miroir.

Nom de travail recommandé :

> **partenariat fibré individuel**

Définition sémantique :

> Pour un vrai couple miroir appartenant à une constellation réelle, le partenariat fibré individuel est l'instanciation du partenariat global entre l'histoire des zéros et l'histoire première sur ce couple. Il conserve simultanément l'appartenance du couple à la constellation, la grammaire première reconstruite depuis cette même constellation, le bloc premier considéré, la fibre commune de hauteur, la tour commune et les deux orientations. Les deux branches ne sont donc pas deux constructions juxtaposées : elles sont deux lectures du même partenariat localisé.

Ce niveau est situé conceptuellement entre `Capture / porteur commun` et `Tour / deux branches`.

## 7. Relation avec M^Z=M

`M^Z=M` n'est pas l'objet complet. Il est la base collective / grammaticale du partenariat fibré individuel.

La relation attendue est :

```text
G^Z --capture--> M^Z = M
 |
 | restriction à un vrai couple miroir rho / rho*
 v
fibre individuelle du même partenariat
 |
 +-- canonicalCarrier rho
 +-- canonicalCarrier rho*
 +-- PrimeHeightCrossPairFiber Im(rho)
 +-- même bloc / même tour / deux orientations
```

Le point à auditer est l'existence ou l'absence, dans Lean, d'un théorème direct reliant ces niveaux.

## 8. Hypothèse mathématique prioritaire issue de cette analyse

Avant toute nouvelle route `Corr`, partie régulière, jet ou normalité, auditer et tenter de formaliser la relation :

```text
ZeroPrimeGrammarCapture / M^Z=M
      <->
partenariat fibré individuel du vrai couple
      <->
canonicalCarrier rho + canonicalCarrier rho*
      <->
PrimeHeightCrossPairFiber
      <->
transport orienté du même bloc
```

Le but n'est PAS de postuler `orientedFidelitySurface`. Le but est de vérifier si les deux branches sont déjà deux projections d'un même objet canonique plus riche que les 32 surfaces actuelles.

## 9. Critères de réussite

L'hypothèse architecturale est confirmée seulement si l'on peut construire un objet / une relation canonique qui :

1. dépend d'une vraie constellation ou de sa source canonique ;
2. porte explicitement son `ZeroPrimeGrammarCapture` ;
3. porte un vrai couple miroir individuel de cette même source ;
4. relie la grammaire du carrier au `primeSide` exact de cette capture, pas seulement à une grammaire canonique globale coïncidente ;
5. porte la fibre de hauteur commune ;
6. porte le même bloc et les deux orientations ;
7. projette vers les carriers du membre et du miroir ;
8. projette vers le transport / opérateur déjà compilé ;
9. récupère les 32 surfaces non terminales comme propriétés / projections intrinsèques ;
10. ne contient ni partie réelle = 1/2, ni égalité orientée, ni normalité, ni unitarité comme champ.

Ensuite seulement, il faut réexaminer si la fidélité orientée est une conséquence de l'unicité / cohérence de ce partenariat fibré ou si une propriété supplémentaire indépendante reste réellement nécessaire.

## 10. Conséquence sur le diagnostic 10EL

Le type

```text
∃ Corr : ℂ → ℂ, IsConnectedAdjacentCorrelationContinuation Corr
```

est le premier manque de la sous-route analytique H3/H5 de 10EL. Il ne doit plus être présenté sans qualification comme le premier manque de la stratégie globale tant que l'identité du porteur commun `capture ↔ fibre ↔ carrier` n'a pas été auditée.

## 11. Statut à préserver

```text
ARCHITECTURAL_HYPOTHESIS = FIBERED_CANONICAL_ZERO_PRIME_PARTNERSHIP
SEMANTIC_BASE = G^Z ↔ M^Z=M
INDIVIDUAL_FIBER = TRUE_ZERO_REFLECTED_PAIR
LOCAL_DATA_CARRIER = CanonicalTrueZeroTransformedGrammarCarrier
COMMON_HEIGHT_FIBER = PrimeHeightCrossPairFiber
CURRENT_TDD_COVERAGE = 32 nonterminal surfaces + 1 terminal surface
SUSPECTED_TDD_OMISSION = explicit identity tying the individual carrier fiber to the canonical zero-prime capture of the same real case
CORR_STATUS = SUBROUTE_MISSING_ARROW, not yet established as global first missing arrow
RH_PROVED = false
```

## 12. Certification Tour 10EM

L’hypothèse architecturale est confirmée par
`FiberedCanonicalZeroPrimePartnership` et son certificat croisé. Le résultat ne repose plus
sur les seules égalités définitionnelles du constructeur : les théorèmes établissent
explicitement l’appartenance du vrai couple à la tranche capturée, la localisation des deux
carriers, leur même hauteur, leurs fibres canoniques, `primeSide=M=M^Z`, les projections du
bloc et la reconstruction du transport cross.

Le cutoff arbitraire a été éliminé de la spécialisation utilisée par le TDD :
`canonicalFiberedPartnershipAtZero ρ` emploie `|Im ρ|+1` et le bloc `[2,4)`.

Le TDD a été réparé par raffinement du champ 24 existant. Son type conserve l’ancien théorème
du canal premier et ajoute `CanonicalFiberedPartnershipProvenance` par conjonction. Le nombre
de champs reste 33 et `GrammarTowerZeroFidelityObjectMinusFidelity` reste habité sans
hypothèse.

L’audit terminal distingue désormais clairement porteur et loi :

```text
ARCHITECTURAL_HYPOTHESIS = CONFIRMED
FIBERED_PARTNERSHIP_CERTIFIED = true
TDD_SAME_OBJECT_IDENTITY_REPAIRED = true
ADMISSIBILITY_LAW = NONE
FIRST_MISSING_LEAN_TYPE = CanonicalFiberedPartnershipOrientedCoherence
IS_THIS_TYPE_TERMINAL_EQUIVALENT = true
CORR_STATUS = SUBROUTE_ONLY
RH_PROVED = false
```

`canonicalFiberedPartnershipOrientedCoherence_iff_rh` montre que demander directement
l’égalité des deux holonomies du même partenariat est déjà demander RH. L’identité commune du
porteur ne fournit donc pas, à elle seule, la loi nonterminale d’admissibilité recherchée.
