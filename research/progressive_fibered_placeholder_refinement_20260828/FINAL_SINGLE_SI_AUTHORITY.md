# AUTORITÉ ACTIVE — UN SEUL OBJET SI, UN SEUL TDD, UNE SEULE HYPOTHÈSE

Cette note remplace toute lecture en termes de paliers P4/P5/P6 ou de noyau futur.

## Invariants normatifs

```text
ACTIVE_SCIENTIFIC_BRANCH_COUNT = 1
ACTIVE_SI_OBJECT_COUNT = 1
TDD_COUNT = 1
UNIQUE_TERMINAL_IF_COUNT = 1
PROPERTIES_TO_FIND = 0
OPEN_SCIENTIFIC_QUESTIONS = 0
NEW_OBJECT_TO_SEARCH = 0
NEW_ROUTE_TO_SEARCH = 0
NEW_CONSTRAINT_TO_SEARCH = 0
```

L'objet de référence est le SI actif porté aujourd'hui par `FiberedFirstReturnClosureP3At X` / `FirstReturnMemberSensitiveFidelityP3`. Les noms historiques P0/P1/P2/P3 sont des couches d'implémentation et de provenance déjà compilées ; ils ne définissent pas plusieurs routes scientifiques.

Le SI garde exactement :

1. la provenance déjà portée par `p2`, qui conserve le même zéro, le même partenariat, la même source/capture, le même bloc et le même terminal ;
2. les caractéristiques raffinées non terminales du partenariat du 19 août, sous la forme déjà définie et déjà prouvée :

```lean
RhGap.FiberedPartnershipTDDMinusFidelity X.partnership
```

3. l'unique hypothèse terminale déjà existante, accessible littéralement par :

```lean
h.p2.p1.returnEq
```

## Remplacement autorisé

Les champs ad hoc actuellement placés dans `FiberedFirstReturnClosureP3At` après `p2` doivent être remplacés par UN SEUL paquet :

```lean
refinedProperties : RhGap.FiberedPartnershipTDDMinusFidelity X.partnership
```

Le paquet est construit uniquement par :

```lean
RhGap.fiberedPartnershipTDDMinusFidelity_holds X.partnership
```

Il contient exactement les 32 propriétés non terminales déjà définies le 19 août sur le MÊME `CanonicalLocalizedZeroPrimePartnership`.

Aucune propriété supplémentaire n'est ajoutée au SI.

## Propriété historique 33

`orientedFidelitySurface` appartient au TDD historique complet du 19 août, mais NE DOIT PAS être ajoutée comme second terminal dans le SI actif.

Elle n'est pas inconnue : son type est déjà défini.
Elle n'est pas à chercher : `PROPERTIES_TO_FIND = 0`.
Elle n'est pas le terminal actif du SI.

Le seul terminal actif reste `returnEq`.

## Interdictions

```text
P4 = FORBIDDEN_AS_NEW_STAGE
P5 = FORBIDDEN_AS_NEW_STAGE
P6 = FORBIDDEN_AS_NEW_STAGE
NEW_SATURATED_CORE = forbidden
NEW_TERMINAL_FIELD = forbidden
NEW_TDD = forbidden
NEW_PROPERTY = forbidden
NEW_BRANCH = forbidden
NEW_ROUTE = forbidden
```

Les contacts, E44, von Mangoldt, premier retour, comptage et autres rigidités découvertes restent des théorèmes/audits de cohérence autour du même objet. Ils ne deviennent pas des champs supplémentaires du SI sauf s'ils sont déjà contenus dans les 32 propriétés du 19 août. Ils n'ouvrent aucune route.

## Conservation obligatoire

Après remplacement interne :

```text
SI_REFINED_WITH_AUG19_PROPERTIES = true
SI_SAME_CARRIER = true
SI_SAME_ZERO = true
SI_SAME_PARTNERSHIP = true
SI_SAME_BLOCK = true
SI_SAME_RETURN_EQ = true
TDD_COUNT = 1
UNIQUE_TERMINAL_IF_COUNT = 1
PROPERTIES_TO_FIND = 0
NEW_ROUTE_TO_SEARCH = 0
```

La contradiction locale doit rester littéralement :

```lean
X.liftedMemberDoesNotReturn h.p2.p1.returnEq
```

Aucune conversion terminale et aucune autre propriété n'interviennent.
