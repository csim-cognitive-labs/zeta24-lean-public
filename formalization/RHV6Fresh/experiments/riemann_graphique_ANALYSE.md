# Analyse de `riemann_graphique.png` (déposé au commit 8c655ef7, analysé le 2026-10-31)

Audit complet : `../AUDIT_FIDELITE_RENCONTRE_EXACTE_20261031.md` ; décision : maître §19.21.

| Élément | Verdict | Appui compilé |
|---|---|---|
| Panneau 1 : rencontre exacte, défaut nul à chaque premier | Fidèle sur le principe | `localSynchronization`, `exactness_is_a_demand` |
| Panneau 1 : escalier sans puissances de premiers, contact « au coin », axe dit logarithmique | Lecture à corriger | `gap_demand_eq_break_add_rest` ; canal lissé seul formalisé |
| Panneau 2 : « paire OFF diverge vers plus l'infini » | Déformé | `pairRelativeAmplitude_unbounded` : non bornée en amplitude relative le long des rencontres, en norme, sans limite |
| Panneau 2 : « total fixe » | Non compilé | `DemandBoundedAtMeetings` est une hypothèse nommée ; « bornée partout » ⟺ RH |
| Panneau 2 : « plafond physique, somme des amplitudes finie » | Non compilé comme plafond | `totalLineWeight` fini en poids lissés ; ne plafonne le reste que sous `RestNotRight`, hypothèse ; le miroir est à droite |
| Panneau 2 : « zone inaccessible, OFF impossible » | Circulaire | `not_low_of_bounded_demand_and_restNotRight` ; ses hypothèses réunies ⟺ RH |
| Panneau 3 : pas horizontal gelé | Fidèle | `outgoing_frozen`, `single_frozen_step_of_mirror` |
| Panneau 3 : « régime ON, montée stricte » | Cible, pas fait | `strict_frequency_cascade_iff_riemannHypothesis` |
| Encart point 4 : « l'égalité exacte interdit une paire OFF ; conséquence formelle un demi » | Non établi, contredit le texte 1 de l'auteur et §19.13.2 | aucun |

Ce qui est à retirer si le graphique est refait : le panneau 2 et le point 4 de l'encart. Ce qui est à ajouter : la mention
que la cascade stricte du panneau 3 est la cible, et que la reconstruction exacte du panneau 1 vaut pour toute famille de
zéros, OFF compris.
