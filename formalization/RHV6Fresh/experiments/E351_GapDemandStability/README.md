# E351 — Demande des écarts premiers et stabilité du régime engagé (2026-10-21)

* `E351_PLAN.md` : analyse, cinq hypothèses de fermeture positive, théorèmes, buts résiduels, proposition de changement de forme.
* `lean/ProbeE351_GapDemand.lean` : sonde HORS graphe de build (cinq tentatives directes + contrôle TDD) ;
  `lean/probe_output.txt` : sortie de `lake env lean` (cinq `unsolved goals`, contrôle fermé).
* Module compilé, importé : `RHV6Fresh/Terminal/GapDemandStability.lean` (35 théorèmes, 6 objets, axiomes standard).
* Chaîne `Terminal/DemonstrationChain.lean` non modifiée ; erreur `:854` inchangée.
