# E346 — Raccordement harmonique bilatéral des Tours (2026-10-20)

- `e346_bilateral_raccord.py` : producteur unique (33 s) ; consomme les sept CSV, `results.json` et les fonctions d'E345
  (`../E345_HarmonicCollaborationFiveZeros/`), non-régression à 5e−10 ; produit les tables, `results.json`, `run_log.txt`
  et quatre figures synchronisées (A champ des cinq contributions, B matrice de collaboration avec phase et sensibilité
  radiale, C domaine admissible `(β, T)` sous trois régimes, D complément spectral par fenêtre et par troncature).
- Tables : `sensitivity_table.csv` (640 lignes : `∂d/∂β`, `∂d/∂T`, décomposition amplitude / phase / contacts),
  `triplet_register.csv` (384), `contact_margins.csv` (220 marges `k ≥ 1`), `complement_windows.csv`, `admissibility.csv`
  (régimes I, II, III écarts et niveaux, avec et sans contraintes), `off_pairs.csv` (9 paires miroirs hors hauteurs
  certifiées), `candidate_laws.csv` (statut de chaque régularité).
- `E346_REPORT.md` : rapport scientifique ; `lean_hypothesis_audit.md` : contrats Lean mobilisés et leurs hypothèses exactes.
- Statuts : identité / théorème compilé / mesure / contre-exemple / conjecture ouverte. Verdict CORRIGÉ le 2026-10-20
  (`CORRECTION_VERDICT_20261020.md`) : résultat négatif sur des tests déterminés (régression linéaire, marges de contacts,
  ajustement fini) ; aucune inégalité indépendante contre le gel produite ; ni l'admissibilité des continuations OFF
  authentiques ni l'impossibilité d'une loi collective ne sont établies ; `off_pairs.csv` = zéros fabriqués, hors résultats
  validés. L'ancienne phrase « aucune contrainte ne réduit les continuations » est retirée.
- Règles : contributions authentiques d'E345 immuables ; aucun OFF à une hauteur ON ; insertions et remplacements =
  contrôles de non-correction, jamais des exclusions ; aucune normalisation ; `li(x^ρ)` lu par `Ei(ρ log x)` seulement.
- Aucun Lean modifié ; `lake build RHV6Fresh` : une erreur, `DemonstrationChain.lean:854`, `⊢ False`.
