# Contrôles à zéros fabriqués — ARCHIVÉS, hors des résultats validés (étape 1 du plan fusionné, 2026-10-20)

Règle de l'auteur (2026-10-15) : toute expérience à zéros fabriqués est un faux comme énoncé sur zêta. Les deux blocs
suivants de la reconstruction sont retirés de la base « résultats validés » et conservés ici comme contrôles de méthode
(ils vérifient des identités, ils ne démontrent rien sur les vrais zéros) :

- `recompute_e345.py` §9 `hypothetical_replacement_defect` : remplacement d'un vrai zéro par un point à `0,3 + i(T₂ + 0,7)`
  (hauteur hors de toute hauteur publiée) ; valeurs ON-ON-ON 0, ON-OFF-ON 0,1471, ON-OFF-miroir 0,4199. Portée : défaut de
  remplacement (`replacement_not_reconstruct`, compilé), jamais une exclusion d'un OFF authentique.
- `recompute_e346.py` §F `F_mirror_pair_stable_objects`, `F_mirror_pair_exact_contributions_differ` : neuf paires
  `(β + iT, 1 − β + iT)` à `T ∈ {17,5 ; 30,3 ; 44,4}` ; `off_pairs.csv` déplacé ici. Portée : vérification que le mode
  normalisé a module 1 et même fréquence pour les deux membres (déjà compilé, `mirror_modes_same_frequency`) ; aucune mesure
  sur zêta.

Les scripts ne sont pas réécrits (leurs sorties restent reproductibles) ; les lignes de journal correspondantes sont à lire
comme ARCHIVE, pas comme résultat.
