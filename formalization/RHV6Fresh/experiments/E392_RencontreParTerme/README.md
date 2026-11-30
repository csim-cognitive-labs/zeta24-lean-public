# E392 — rencontre par terme aux fins d'écarts (2026-10-28)

Question : l'obligation de rencontre peut-elle être posée en Lean sous la forme « chaque terme de zéro, seul, a une contribution réelle à la fin de chaque écart » ? Si oui, `shared_frequency_no_common_meeting` (MeetingPoint.lean, compilé) exclurait tout passage à fréquence partagée.

## Réel (premier zéro, hauteur d'Odlyzko)
- Fin du premier écart (3) : fraction de pas 0,988, c'est-à-dire une rencontre à un centième de pas près. Lu selon la règle des arrondis : rencontre.
- Fins d'écarts suivantes (5 à 47) : fractions de 0,15 à 0,83, loin de 0 ou 1. Pas de rencontre par terme.

## Jumeau déterministe
- Fréquence choisie pour rencontrer exactement en 3 : fraction 0,03. La mesure détecte bien une rencontre exacte.

## Conclusion
La forme « par terme » n'est pas universelle : elle tient au premier écart pour le premier zéro et échoue ensuite. L'obligation de rencontre à la fin de l'écart porte sur la somme de tous les zéros (compilé : `localSynchronization`, `imposed_joint_gap`), pas sur chaque terme. Elle ne peut pas être posée par terme comme prémisse. Aucune conclusion sur RH.
