# Pré-enregistrement E478 : intégration de la preuve externe de RH (2026-11-30)

Écrit avant toute compilation.

## Source externe

* Preuve de **Levent Alpöge, avec Claude** (note du 20 novembre 2026, https://alpo.ge/remark.pdf).
* Version courte compilée : https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, dossier `grh-compact/`, Apache 2.0,
  « Copyright 2026 Anthropic, PBC ». Lean v4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* Elle n'est pas notre travail. Aucune ligne n'en est copiée dans ce dépôt à cette étape.

## Hypothèses et seuils

| # | Énoncé testé | Réussite | Échec |
|---|---|---|---|
| H1 | Le dossier `grh-compact` compile sur notre machine | `lake build` EXIT=0 | arrêt, rien n'est intégré |
| H2 | Les cinq théorèmes ne dépendent que de `propext`, `Classical.choice`, `Quot.sound`, et `riemannHypothesis` a le type Mathlib `RiemannHypothesis` | sortie réelle de `scripts/PrintAxioms.lean` | arrêt |
| H3 | Chaque énoncé du corpus prouvé équivalent à RH (`… ↔ RiemannHypothesis`) donne un corollaire sous l'argument explicite `h : RiemannHypothesis` | module isolé vert, axiomes standard, toolchain v4.33.0-rc2 | liste des échecs avec erreurs exactes |
| H4 | Composition dans un seul noyau : nos modules compilent sous v4.35.0 et reçoivent `riemannHypothesis` comme argument | build vert, `#print axioms` des corollaires finaux = les trois standards | consigner le nombre et la nature des erreurs de portage |

## Règles de lecture (écrites d'avance)

* Tant que H4 n'est pas réussie : écrire « corollaires conditionnels compilés ; composition avec la preuve
  externe non compilée dans un même noyau ». Rien de plus.
* Si H4 réussit : les énoncés fermés le sont **par la preuve d'Alpöge et Claude**. Notre apport se limite
  aux équivalences et à leurs conséquences dans notre langage (Tours, contacts, écarts).
* Un corollaire n'améliore pas la preuve externe. Le mot « amélioration » exige un théorème compilé qui
  raccourcit, généralise ou renforce un de ses énoncés. Aucun n'est visé par E478.
* `h : RiemannHypothesis` n'est pas une prémisse admise : c'est un argument, déchargé seulement par H4.
  `DemonstrationChain.lean` n'est pas modifié ; les modules nouveaux restent isolés.
* Publication publique : seulement après H1 à H3 au moins, avec attribution et licence Apache 2.0 de la
  source, sans revendication de propriété sur leur travail.

## Complément H4, écrit avant compilation (2026-11-30)

Paquet séparé `formalization/RHClosure/` (Lean v4.35.0, Mathlib et preuve externe réutilisés depuis le clone local),
copies de nos fichiers, sources d'origine inchangées. Trois paliers, chacun réussi seulement si le théorème final
compile **sans** l'argument `RiemannHypothesis` et avec les trois axiomes standard :
H4a `RiemannHypothesisDefinition` (21 fichiers) ; H4b `ExactMeetingAudit` (346 fichiers, absence de Tour OFF) ;
H4c les 560 fichiers (corollaires de H3). À chaque palier : nombre et nature des erreurs avant correction.
Une correction ne change aucun énoncé ; tout énoncé qu'il faudrait changer est signalé et compté comme échec.
