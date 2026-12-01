# Pièces de vérification de l'audit

Sources auditées : `5c479d06f7635f7024a69119f352ca18476ef3e9`.
Les fichiers de ce dossier sont des diagnostics ; ils ne font pas partie de la
bibliothèque mathématique et ne doivent pas être importés dans la chaîne de RH.

- `source_inventory.json` : inventaire lexical des déclarations, commentaires
  imbriqués et chaînes exclus, noms locaux et lignes sources.
- `module_inventory.tsv` : dénombrement par module.
- `theorem_axioms.tsv` : dépendances transitives aux axiomes des théorèmes des
  objets compilés, relevées avec `Lean.collectAxioms` (mécanisme de `#print axioms`).
  Inclut les déclarations auxiliaires produites par Lean : ce compte peut différer
  du nombre de déclarations nommées dans les sources.
- `kernel_summary.json`, `kernel_axioms_0.log`, `kernel_axioms_1.log` : résultats
  des deux environnements nécessaires pour éviter la collision de projections.
- `KernelInventory0.lean`, `KernelInventory1.lean` : sondes générées reproductibles.
- `KernelInventory.lean`, `kernel_axioms.log` : première tentative d'import de
  tous les modules ensemble, conservée comme témoin du conflit découvert.
- `ImportCollision.lean`, `import_collision.log` : reproduction minimale du conflit.
  **Son échec est attendu** et ne constitue pas un nouveau théorème ouvert.
- `global_build.log` : build global exécuté ; échec du but historique.
- `terminal_goal.log` : contexte complet de ce but, extrait du même build.
- `all_modules_build.log` : build réussi des 511 modules autres que le module
  terminal inachevé. Réussite séparée des modules, pas import simultané de tous.
- `tdd_results.json`, `TDD_*.log` : compilations individuelles des 14 fichiers TDD.

Depuis `formalization/RHV6Fresh`, reproduire l'inventaire et les axiomes par :

```sh
python3 experiments/project_audit_inventory.py
lake build RHV6Fresh
lake env lean experiments/project_audit/ImportCollision.lean
```

Les deux dernières commandes sont attendues en échec à ce commit. Les signatures
et hypothèses restent à lire dans les sources : la liste des axiomes standard
ne signifie pas l'absence d'hypothèses explicites.

La vérification des objets compilés ne remplace pas une revue humaine de chaque
preuve, et les expériences historiques n'ont pas toutes été réexécutées ici.
