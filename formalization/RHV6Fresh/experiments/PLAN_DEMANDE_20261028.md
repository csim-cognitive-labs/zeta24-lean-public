> **CORRECTIF (2026-10-28, après la révision exhaustive `INVENTAIRE_REVISION_20261028.md`)** — deux erreurs de ce plan :
> 1. Le lemme B « identifiabilité depuis les seuls écarts premiers discrets = verrou ouvert » est **faux dans cette forme** :
>    `prime_gap_contributions_determine_point` (`Terminal/FixedGapRaccords.lean`) est compilé et identifie un point par ses
>    contributions sur les écarts premiers discrets (il identifie sans contraindre β). Le vrai verrou est l'alignement forcé des
>    fractions de TOUS les zéros sous total fixé, pas l'identification d'un zéro isolé.
> 2. Le lemme C faisait **lire la hauteur sur le résidu** : interdit par l'auteur. Ordre imposé : obligation de rencontre des fractions
>    d'écart → fréquence de l'arrivant → hauteur comme seule conséquence. Les lettres A/B/C de ce plan sont à reformuler en ce sens.
> 3. La règle de synchronisation (tous les zéros contribuent à chaque écart, localement et globalement) est COMPILÉE et inconditionnelle
>    (`prime_gap_joint_synchronization`, `memberJoint_gap_step`, `imposed_joint_gap`, `row_identity`) : ce n'est pas le maillon manquant,
>    c'est la prémisse. Seules ses formes renforcées (amplitude commune, aucun réajustement) sont équivalentes à RH.
> Le reste du texte ci-dessous est conservé tel que déposé (`ac46b92d`) pour la traçabilité.

# Plan §9.3 point 1 — démontrer la demande (soumis avant toute modification Lean)

Statut : plan seul. Aucune modification de la chaîne. Lean intact (`1c2ef553`, `825c6446`).

## Éléments confirmés (relus sur main)
- But terminal = `ExpectedFrequencyRises` (`DemonstrationChain.lean`), équivalente à `∀ p, 0 < interTowerExcess p` (`interTowerExcess_eq`, `interTowerExcess_pos_iff`).
- Les deux voies de service d'un écart sont compilées (T : `vertical_change_contracts_spacing` ; β : `window_drift_telescopes`, `horizontal_change_shifts_and_drifts`).
- En-tête de `CoupleLock.lean` : « Aucun énoncé compilé ne va des écarts exacts vers les points de passage obligés. » C'est le chaînon manquant.
- `local_contribution_rigidity` exige un continu de bornes b ; son docstring (audit E301) dit que l'identifiabilité depuis les seuls écarts premiers n'est PAS démontrée.

## Décomposition du chaînon (trois lemmes, aucun ne contient RH)
- A. Résidu : sur l'écart [log p_n, log p_{n+1}], reste de la demande après retrait des contributions des membres antérieurs (historique sur la droite, `hHist`, `localSynchronization`). Définition + identité, premiers seuls.
- B. Identifiabilité discrète : un résidu de la forme « contribution d'un seul zéro » sur les SEULS écarts premiers fixe son couple (T, β). Ouvert : la rigidité compilée suppose un continu de bornes. C'est le vrai verrou.
- C. Forme : le pas lu sur le résidu est celui d'un pas contracté (T_l > T_e), non celui d'une translation rigide à fréquence fixe (J = 0). Se déduit de B + `gap_reading_height_only` + `couple_locked`.
- Puis (point 2) : un zéro hors ligne sert l'écart par β seul (J = 0) ; contradiction avec C.

## Honnêteté
A est faisable. B est ouvert (aucun théorème, aucune donnée : aucun zéro hors ligne n'existe dans les 2 M zéros). C dépend de B. Je ne prétends pas fermer B en une séance.

## Prochaine action proposée (à valider)
Formaliser A seul dans un nouveau fichier isolé (aucune importation par la chaîne), puis énoncer B comme but nommé sans hypothèse ajoutée. Pas de calcul numérique long ; contrôle par identités seulement.
