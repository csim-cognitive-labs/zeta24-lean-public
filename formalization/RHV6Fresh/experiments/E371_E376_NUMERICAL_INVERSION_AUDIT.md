# Audit E371–E376

## Convention

Les hauteurs publiées sont des références d’évaluation. Les fréquences sont
estimées aveuglément à partir d’un échantillonnage fini du reste exact de
von Mangoldt. Les puissances de premiers sont incluses par marquage de chaque
puissance `p^m`, et non par marquage de tous les multiples.

La longueur logarithmique disponible est finie. La résolution indicative est
`2*pi/(u_max-u_min)` ; elle ne constitue pas une borne rigoureuse d’erreur.
Les maxima proches sont regroupés avant l’optimisation multi-fréquences.

## Classement

| Objet | Statut |
|---|---|
| Signal fini à fréquences et coefficients fixés | identité Lean |
| Fréquences produites par E371 | estimation numérique calibrée |
| Appariement E372 | appariement un-à-un avec non-appariés conservés |
| Tolérance fréquentielle | seuil diagnostic, non certification |
| Beta | non identifiable par le signal ON renormalisé seul |
| Contacts | inversion exacte sous hypothèses de contacts authentiques |
| Quartet OFF | scénario synthétique, pas un zéro authentifié |
| Complément spectral infini | non contrôlé |

Une estimation beta n’est compatible ON que si un intervalle justifié contient
un demi. Les scripts ne disposent pas d’une telle borne rigoureuse et
n’émettent donc aucun verdict OFF.
