# Validation Astra — 25 octobre 2026

Base Lean : d1012a717fccaea02cac3c471c41931260192b1d. Aucune source Lean modifiée.

`lake build RHV6Fresh` : EXIT=1, but ouvert à DemonstrationChain.lean:856:39 ; sorryAx affiché dans les conclusions terminales.

`lake env lean RHV6Fresh/Terminal/<module>.lean` : EXIT=0 pour ZeroFreeRegionBand, OnRegimeStabilityPackage, GrammarDwellDecomposition, GrammarWeightedG4, FiniteRadialRigidity. Aucun sorryAx ni erreur dans leurs sorties ; les commandes #print axioms affichent les axiomes standards.

Journaux complets compressés en gzip, sans suppression de lignes. Validation utilisant les dépendances disponibles, pas un clean build. Les sondes E372 n'ont pas été relancées. Aucun recalcul E371/E373.

Le correctif Python E373 a été vérifié par parsing AST et inspection du support complet des premiers ; aucune nouvelle donnée expérimentale produite.
