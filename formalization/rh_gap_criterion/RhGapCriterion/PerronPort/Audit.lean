/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.PerronPort.PerronFormula

/-!
# Tour 23-B — itération P2 : audit d'axiomes du port Perron

Audit des théorèmes clefs de la chaîne portée depuis
`AlexKontorovich/PrimeNumberTheoremAnd` (Apache 2.0,
commit 6739793850d3eaa031e3543ed72d7f026f8080f5), compilée sous le pin Mathlib
de ce projet. La formule de Perron LISSÉE prouvée ici porte sur le noyau
`x^s/(s(s+1))` : pour `x > 1`, `(1/2πi)∫_(σ) x^s/(s(s+1)) ds = 1 − 1/x` ;
pour `0 < x < 1`, l'intégrale est nulle. C'est une quantité lissée — jamais
la formule brute pour ψ(x).
-/

-- Chaîne rectangle / résidus
#print axioms RectangleIntegral
#print axioms RectanglePullToNhdOfPole
#print axioms HolomorphicOn.vanishesOnRectangle
#print axioms verticalIntegral_split_three

-- Formule de Perron lissée (namespace Perron)
#print axioms Perron.isHolomorphicOn
#print axioms Perron.isIntegrable
#print axioms Perron.vertIntBound
#print axioms Perron.vertIntBoundLeft
#print axioms Perron.residueAtZero
#print axioms Perron.residueAtNegOne
#print axioms Perron.residuePull1
#print axioms Perron.residuePull2
#print axioms Perron.formulaLtOne
#print axioms Perron.formulaGtOne
