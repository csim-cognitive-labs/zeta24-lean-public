# E352 — Projection des reconstructions d'E345 à E350 sur les zéros connus (règle de l'auteur, 2026-10-21)

* `e352_projection.py` (27 s, premiers seuls pour le canal ; zéros publiés pour la projection) : collecte toutes les
  reconstructions brutes (T̂, β̂) d'E345 (128 écarts, canal de comptage), d'E349 (5000 écarts, canal lissé, douze modes,
  runs de convergence, témoin) et d'E350 (projections spectrales, horizons, variantes, témoin), projette chacune sur le zéro
  connu le plus proche, l'arrondit à (T_n, β_n = 1/2), refait les reconstructions avec les familles projetées et produit
  cinq figures.
* `projection_table.csv` : les 226 reconstructions zêta et 18 témoin, avec rang, T_n, ΔT, Δβ, résolution π/L, doublon.
* `e352_results.json` : tous les nombres ; `E352_REPORT.md` : résultats et conclusions.
* Aucun Lean modifié ; chaîne `Terminal/DemonstrationChain.lean` inchangée (erreur `:854`).
