# Proposition de patch sémantique — À VALIDER AVANT APPLICATION

## Règle de conservation

Ce fichier ne modifie pas `docs/RH_STRATEGIE_SEMANTIQUE.md`.

Le maître sémantique courant a été restauré exactement au blob certifié :

```text
b6d105b1d98b50b2e5867dd31dd06545d4d38374
```

Aucune section historique ne doit être supprimée, résumée ou remplacée sans validation explicite.

## Bilan de perte

```text
CONTENU_SÉMANTIQUE_SUPPRIMÉ_DU_MAÎTRE = AUCUN
CONTENU_SÉMANTIQUE_RÉSUMÉ_DANS_LE_MAÎTRE = AUCUN
SECTIONS_HISTORIQUES_CONSERVÉES = TOUTES
```

Les modifications proposées ci-dessous sont des **remplacements terminologiques localisés** et des **ajouts de précision logique**. Elles ne changent ni l'objectif, ni la contradiction, ni les objets historiques.

---

# Modifications proposées

## A. Conserver intégralement les sections sur les deux histoires et la grammaire

Conserver sans perte les sections consacrées à :

- histoire première ;
- membre ;
- état grammatical ;
- passage ;
- orientation grammaticale ;
- écart ;
- famille ;
- alternance ;
- pattern ;
- occurrence ;
- famille de patterns ;
- succession ;
- entrée/sortie ;
- assemblage ;
- méta-pattern ;
- densité globale ;
- grammaire première ;
- rigidité grammaticale.

Aucune de ces notions n'est retirée parce que l'implémentation Lean actuelle ne les charge pas toutes au même degré. La sémantique reste l'autorité.

## B. Conserver intégralement la constellation et le trouble collectif

Conserver sans perte :

- histoire des zéros ;
- constellation ;
- hauteur ;
- multiplicité ;
- membre hors ligne ;
- membre miroir ;
- couple miroir ;
- collision de hauteur ;
- répétition de hauteur ;
- écart interne nul ;
- trouble collectif ;
- différence propre ;
- persistance.

Ajouter une précision à `Trouble collectif` :

> Le trouble collectif actif est **ordonné** : il inclut la présence d'un passage successif réel d'écart vertical nul et la fenêtre locale qui le porte. Une simple cardinalité supérieure ou égale à deux dans une fibre de hauteur n'en est qu'une projection plus faible.

Ajouter une précision à `Différence propre` :

> La séparation horizontale signée du couple est une différence intrinsèque du couple. La coordonnée radiale de la tour est une lecture mathématique dérivée de cette séparation. L'écart vertical nul et le défaut radial ne sont jamais identifiés numériquement.

## C. Renommer le porteur sans changer son sens

Nom actuel : `partenariat fibré individuel`.

Nom proposé pour le vocabulaire actif :

> **partenariat zéro–premier localisé sur le couple miroir**

Motivation : `fibré individuel` est correct techniquement mais moins explicite sur la force logique. Le nouveau nom dit immédiatement :

- quelle relation est localisée ;
- sur quel objet elle est localisée ;
- qu'il ne s'agit pas d'un nouveau partenariat.

L'expression historique `partenariat fibré individuel` peut rester entre parenthèses comme ancien nom pendant une période de transition.

## D. Distinguer trois notions auparavant appelées « orientation »

Ajouter une section immédiatement avant la Tour Harmonique :

### Distinction obligatoire des orientations

1. **orientation grammaticale** : sens des passages de la grammaire première (`1→5` et `5→1`) ;
2. **branche miroir** : lecture portée par le vrai membre ou par son partenaire miroir ;
3. **direction du transport** : lecture `(0,1)` ou `(1,0)` de la représentation matricielle.

Ces notions peuvent être reliées par le même porteur mais ne sont pas identiques par définition. Toute implication entre elles doit être un raccord démontré.

Cette précision corrige l'ambiguïté de l'expression historique « fidélité orientée ».

## E. Conserver intégralement la Tour Harmonique

Conserver sans perte les sections :

- définition sémantique de la tour ;
- étages ;
- points d'ancrage ;
- bloc ;
- pivot ;
- retour grammatical ;
- deux branches ;
- hauteur commune et différence latérale ;
- circulation des contraintes.

Modifier seulement le vocabulaire lorsque le mot « orientation » désigne en réalité une branche miroir ou une direction matricielle.

## F. Remplacer « fidélité orientée » lorsqu'elle désigne la propriété terminale

Nom proposé :

> **coïncidence terminale des branches miroir**

Définition sémantique :

> Après normalisation de la phase commune de hauteur, les deux directions du transport associées au membre et à son miroir coïncident.

Précision obligatoire :

> Cette coïncidence est une **lecture terminale de la criticité**, pas la loi scientifique qui l'explique. La formalisation prouve qu'elle est exactement équivalente à l'annulation de la séparation radiale, donc à `Re ρ = 1/2`.

Conséquence : le document ne doit plus appeler cette propriété « le verrou ».

## G. Renommer le verrou scientifique

Anciennes formulations :

- « trente-troisième caractéristique » ;
- « fidélité orientée » ;
- « loi d'admissibilité du partenariat » ;
- `field33`.

Nom proposé :

> **contrainte localisée du trouble ordonné vers le partenariat premier**

Formulation sémantique proposée :

> Pour un même vrai couple miroir hors ligne, le trouble collectif ordonné de la constellation et la différence propre non nulle sont deux manifestations du même cas réel. Il faut démontrer quelle contrainte issue de l'histoire première reconstruite et localisée sur ce même cas rend leur coexistence impossible.

La relation recherchée doit donc suivre la chaîne :

```text
trouble collectif ordonné du couple
    ↓
provenance zéro réelle du même cas
    ↓
partenariat zéro–premier localisé
    ↓
quantité première locale conservant membre + bloc + orientation grammaticale
    ↓
contrainte incompatible avec la différence propre non nulle
```

Cette relation est le verrou scientifique unique.

## H. Retirer le comptage numérique du vocabulaire logique

Les expressions suivantes doivent disparaître du vocabulaire actif :

```text
33e propriété
field33
32/33
32 surfaces contre 33e
Q1, Q2, ...
H1, H2, ...
```

Le TDD historique reste compilé comme outil de couverture. Dans la sémantique, on parlera désormais de :

- **couverture nonterminale du partenariat localisé** ;
- **coïncidence terminale des branches miroir** ;
- **contrainte scientifique manquante**.

Le nombre historique des champs n'a aucune force logique.

## I. Corriger la lecture du méta-théorème

Remplacer tout vocabulaire du type « méta-no-go », « impossibilité de produire », « classe close par théorème » par :

> **équivalence de force de l'implication terminale**

Sens exact : si une proposition `Q` est déjà démontrée inconditionnellement, alors prouver `Q → coïncidence terminale des branches miroir` porte nécessairement toute la force restante de RH.

Cette équivalence ne prouve pas :

- que `Q ↔ RH` ;
- que l'espace des lois est épuisé ;
- qu'une preuve modulaire est impossible ;
- que le verrou scientifique est la coïncidence terminale.

## J. Reclasser la loi de pôles aux deux positions miroir

Nom descriptif uniquement :

> **loi de pôle simultané aux deux positions miroir**

Statut proposé :

```text
RESSOURCE_ANALYTIQUE_DE_PROVENANCE
SENSIBLE_AU_VRAI_ZERO = oui
SENSIBLE_A_LA_BRANCHE_MIROIR = symétriquement
SENSIBLE_A_L_ORIENTATION_GRAMMATICALE = non établi
LIEN_VERS_LA_CONTRAINTE_SCIENTIFIQUE = non établi
```

Elle ne doit ni être appelée « prochaine hypothèse », ni être prioritaire par numérotation.

---

# Nouvelle chaîne de preuve proposée — sans suppression de l'ancienne

Cette chaîne doit être ajoutée comme clarification de la chaîne historique, pas comme remplacement destructif :

```text
vrai zéro non trivial ρ
    ↓ supposition hors ligne
vrai couple miroir distinct à même hauteur
    ↓
trouble collectif ordonné
    +
séparation intrinsèque non nulle du même couple
    ↓
partenariat global zéro ↔ premier
    ↓ localisation sans appariement de rang
partenariat zéro–premier localisé sur le couple miroir
    ↓
même bloc, mêmes ancrages, même grammaire, même tour
    ↓
persistance injective de la séparation dans le transport
    ↓
[CONTRAINTE LOCALISÉE DU TROUBLE ORDONNÉ VERS LE PARTENARIAT PREMIER]
    ↓
impossibilité de conserver une séparation non nulle
    ↓
Re ρ = 1/2
    ↓
coïncidence terminale des branches miroir
    ↓
universalisation
    ↓
RH
```

Le point entre crochets est la seule relation scientifique manquante.

---

# Tableau explicite des pertes si ce patch est appliqué

| Élément du maître actuel | Action proposée | Perte de sens |
|---|---|---|
| deux histoires | conserver intégralement | AUCUNE |
| grammaire complète et tous ses niveaux | conserver intégralement | AUCUNE |
| famille de patterns | conserver | AUCUNE |
| méta-pattern | conserver | AUCUNE |
| densité globale | conserver | AUCUNE |
| constellation / multiplicité / ordre | conserver | AUCUNE |
| trouble collectif | conserver + renforcer par « ordonné » | AUCUNE, précision ajoutée |
| différence propre | conserver + distinguer séparation/radial | AUCUNE, précision ajoutée |
| partenariat global | conserver | AUCUNE |
| capture | conserver | AUCUNE |
| porteur commun | conserver | AUCUNE |
| partenariat fibré individuel | renommer explicitement | AUCUNE |
| Tour Harmonique | conserver intégralement | AUCUNE |
| orientations grammaticales | conserver | AUCUNE |
| branches miroir | nommer séparément | AUCUNE |
| fidélité de grammaire / constellation / tour | conserver | AUCUNE |
| « fidélité orientée » terminale | renommer `coïncidence terminale des branches miroir` | ambiguïté supprimée |
| « 33e propriété » | retirer comme vocabulaire logique | aucun concept supprimé |
| « loi d'admissibilité » | remplacer par un nom causal plus précis | ambiguïté supprimée |
| méta-no-go | renommer force-accounting | surinterprétation supprimée |
| H6 | renommer par son contenu | numérotation supprimée |

```text
TOTAL_CONCEPTS_SUPPRIMÉS = 0
TOTAL_AMBIGUÏTÉS_CIBLÉES = orientation / fidélité terminale / comptage TDD / méta-no-go / routes numérotées
```
