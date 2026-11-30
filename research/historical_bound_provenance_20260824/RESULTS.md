# E31 — Résultats : provenance exacte des bornes historiques

Date : 2026-08-24  
Préenregistrement : `research/historical_bound_provenance_20260824/PREREGISTRATION.md`

## Verdict

```text
HISTORICAL_BOUNDS_EXIST=true
OFF_QUARTET_RADIAL_DEFORMATION_PROVED=true
TOWER_PERSISTENCE_AND_AMPLIFICATION_PROVED=true
INDEPENDENT_SAME_OBJECT_PRIME_CEILING_FOUND=false
NONCANCELLATION_PROVED=false
CONTRADICTION_CLOSED=false
RH_PROVED=false
```

Les bornes signalées par l'historique sont bien prouvées. Le point qui ne l'est pas est leur capacité à borner, indépendamment de RH, le même porteur premier non agrégé que celui où le quartet OFF est conservé.

## 1. Chaîne sémantique désormais acquise

Sous l'hypothèse d'un zéro hors ligne, le quartet garde quatre membres distincts. Les deux branches radiales de chaque tranche de hauteur portent des écarts opposés à la ligne critique. La tour transporte ces écarts sans les effacer : dans une orientation la branche dominante grandit, la branche réfléchie décroît, et dans l'orientation inverse leurs rôles s'échangent. Le défaut reste donc détectable à chaque tour et sa séparation augmente.

La formule explicite de von Mangoldt relie la constellation complète à la fonction arithmétique des puissances premières. Elle consomme cependant le canal total des zéros. Une annulation exacte déjà présente dans ce canal reste une annulation après tout transport linéaire exact du canal total. Appliquer séparément une transformation non linéaire aux membres avant de les recomposer préserverait leurs énergies, mais ce nouvel objet ne serait plus automatiquement le membre zéro de la formule explicite : il lui faut une loi première propre.

Ainsi, la persistance et l'amplification individuelles sont acquises ; l'interdiction arithmétique de leur compensation ne l'est pas.

## 2. Qualification des bornes prouvées

| Borne historique | Statut formel | Ce qu'elle borne réellement | Peut fermer OFF ? |
|---|---|---|---|
| `strictRightHalfBarycentricBound` | prouvée | le défaut pondéré strictement positif par la moitié du compteur des zéros du même support hors ligne | non : le plafond croît avec le support qui cause le défaut |
| `interfaceBand_of_trueZero` | prouvée | une bande issue du strip critique classique | non : elle autorise tout écart strict entre les deux bords |
| `normalizedRWindowEnergy_nonneg` | prouvée | une énergie de fenêtre arithmétique agrégée | non : non-négativité sans coercivité sur un membre zéro |
| `normalizedRWindowEnergy_bound_of_power_bound` | prouvée conditionnellement à `hbound` | la fenêtre, si une borne ponctuelle préalable du reste arithmétique est fournie | non : la source critique n'est pas produite |
| `normalizedRChebyshevCorrectionEnergy_le` | prouvée | la seule correction de bord Chebyshev | non : objet différent du canal zéro total |
| `primeChannelEnergyBounded_iff_critical` | prouvée | détecteur radial uniforme | non comme prémisse : cette borne est équivalente à la criticalité du zéro |
| `towerTransportBounded_iff_critical` | prouvée | bornitude uniforme du transport de tour | non comme prémisse : même équivalence à la criticalité |
| pont Chebyshev–Mellin | prouvé | transforme un exposant de Chebyshev fourni en région sans zéro | non seul : la famille source est la forme classique équivalente à RH |
| croissance du mode OFF | prouvée | mode isolé d'un zéro hors ligne | non seule : le reste total n'est pas indépendamment majoré |
| borne de non-compensation du reste | non prouvée | séparation du mode OFF et du reste total | oui si prouvée, mais elle est identifiée comme RH-strength |

## 3. Pourquoi la borne barycentrique ne contredit pas l'amplification

La borne barycentrique mesure la position moyenne pondérée des zéros strictement à droite dans un rectangle fini. Son plafond est construit avec leur propre multiplicité. Quand un zéro OFF existe, elle affirme simultanément que le défaut est positif et qu'il reste inférieur à la moitié du nombre de membres droits.

La tour agit sur une autre direction : elle répète le rapport radial d'un membre au membre réfléchi le long des premiers. Faire tourner la tour peut rendre ce rapport arbitrairement séparé sans violer la borne barycentrique, car celle-ci ne majore ni ce rapport, ni le nombre de tours, ni une grandeur arithmétique première après transport.

Il n'y a donc pas deux inégalités opposées sur le même objet.

## 4. Test des hypothèses préenregistrées

- **H31-A confirmée.** C8 est indépendante mais son membre droit n'est pas un budget premier indépendant.
- **H31-B confirmée.** Les théorèmes de fenêtre sont exacts ; le maillon coercif explicitement annoncé dans le fichier reste absent.
- **H31-C réfutée comme route indépendante.** Les deux bornitudes uniformes sont compilées équivalentes à la criticalité.
- **H31-D confirmée.** Le pont est fermé, la source ne l'est pas.
- **H31-E confirmée.** Croissance et persistance ne suffisent pas sans loi de non-compensation sur le canal consommé par les premiers.
- **H31-F confirmée.** Les bornes de bande, locales et de correction ne portent pas sur le même objet terminal.

## 5. Route exacte restante, sans somme destructive

Le prochain porteur admissible doit être une structure ordonnée, et non un scalaire :

1. quatre cases pour les membres du quartet ;
2. multiplicité et partie principale dans chaque case ;
3. deux orientations de hauteur conservées ;
4. deux rapports radiaux réciproques conservés séparément ;
5. un transport de tour injectif case par case ;
6. une application première définie directement sur cette structure ;
7. une loi première indépendante imposant une neutralité ou une borne critique à cette image structurée.

La contradiction serait alors finie et directe : le quartet OFF force un rapport radial strictement différent de l'unité ; l'itération le sépare davantage ; la loi première structurée l'interdit sur exactement la même image. Aucune compensation n'est possible parce qu'aucune case n'est additionnée à une autre.

Le maillon 6–7 n'existe pas encore dans le dépôt. L'appeler `PrimeChannelEnergyBounded`, `TowerTransportBounded`, `WindowRemainderNonCancellation` ou `ChebyshevExponentFamily` ne le prouve pas : chacun de ces noms réintroduit précisément la conclusion ou une forme équivalente.

## Conclusion scientifique

Oui, les bornes historiques ont été prouvées. Non, elles ne constituent pas encore la borne terminale nécessaire. Le raisonnement valide s'arrête après la persistance amplifiée du quartet OFF, juste avant l'affirmation qu'une loi des premiers interdit cette image structurée. Cette dernière affirmation est le seul verrou restant ; la contradiction et RH ne sont donc pas closes.
