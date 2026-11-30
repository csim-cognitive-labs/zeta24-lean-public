# E364–E370 — audit mathématique final

## Exécution

Les 100 fenêtres E355–E363 sont conservées, avec exactement 5 000 écarts chacune. Les expériences ont été exécutées depuis les premiers reconstruits localement. Les signaux utilisent les 36 premières hauteurs fixes, avec sous-ensembles de 12, 24 et 36 ; aucune hauteur n’est ajustée d’une fenêtre à l’autre.

## Résultats par expérience

* **E364.** Le signal renormalisé fini est déterminé par ses fréquences, ses coefficients et ses phases fixes. Les phases parcourues varient avec la longueur logarithmique des fenêtres ; cela ne constitue pas une nouvelle loi arithmétique.
* **E365.** `psi` est calculé exactement sur l’intervalle fini par les poids de von Mangoldt, donc avec les puissances de premiers. Le résidu `psi-x` est comparé séparément aux sommes finies de zéros. La somme finie n’est pas identifiée au reste exact.
* **E366.** Une projection harmonique aveugle détecte des pics de fréquences, mais ceux-ci sont affectés par la fenêtre finie, l’échantillonnage de l’escalier et les composantes omises. `beta` n’est pas identifiable depuis un signal ON renormalisé seul.
* **E367.** L’inversion directe des contacts retrouve `T` et `beta` avec erreur numérique nulle à la précision de calcul. La construction de contacts depuis les premiers seuls n’est pas démontrée et n’est pas fournie par la grammaire Lean actuelle.
* **E368.** L’alignement famille/signal est descriptif. Aucune corrélation observée ne devient une contrainte de phase ou d’amplitude.
* **E369.** Un contrôle OFF synthétique modifie l’enveloppe, mais ne représente pas une constellation authentique de zêta et ne contrôle pas son complément infini.
* **E370.** Les trois TDD compilés formalisent : signal fini fixé, inversion de largeur de contact, et composition télescopique du reste.

## Ce qui est démontré

Les identités Lean existantes pour le reste, le découpage paquet/complément, les contacts consécutifs et le télescopage sont conservées. Les nouveaux TDD n’utilisent ni RH, ni `sorryAx`, ni prémisse cachée.

## Ce qui reste ouvert

La flèche recherchée

`événements premiers → contrainte uniforme sur le reste collectif → theta_* ≤ 1/2`

n’est pas obtenue. Les expériences finies n’établissent ni une borne uniforme du reste, ni une construction indépendante des contacts, ni une restriction démontrée sur `beta`. RH n’est donc pas déclarée démontrée.

Le verrou historique `DemonstrationChain.lean:854` est documenté séparément et ne doit pas être masqué par les TDD expérimentaux.
