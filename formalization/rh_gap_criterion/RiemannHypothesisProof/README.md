# Racine RH active — réalignée sur le maître mathématique (2026-08-31)

Autorité : `docs/RH_STRATEGIE_SEMANTIQUE.md` → `docs/RH_STRATEGIE_MATHEMATIQUE.md` → ce Lean.

Règle absolue appliquée : `1 objet sémantique = 1 objet mathématique = 1 objet Lean public actif`.

## Un seul système de contacts

L'unique objet public est `ContactPairForZero rho stage`, de composantes
`LeftContactForZero rho stage` et `RightContactForZero rho stage`. `HarmonicTower rho stage`
est **par définition** la lecture de cette même paire ; il n'existe pas de
`ContactPairInHarmonicTower`. L'indice périodique de la paramétrisation tangentielle directe
n'apparaît dans aucune signature.

## Modules (ordre de reconstruction du maître)

| Module | Maître mathématique |
|---|---|
| `ZeroObjects.lean` | §2 — `ZeroZeta`, `ZeroTrivial`, `ZeroNonTrivial`, `BetaForZero`, `GammaForZero`, `MultiplicityForZero` |
| `ZetaReflection.lean`, `CompletedZetaZeroBound.lean`, `CriticalStripConfinement.lean`, `RealSegmentNonvanishing.lean` | primitives analytiques Mathlib, sous le capot |
| `ZeroSymmetries.lean` | §3 — conjugaison, miroir fonctionnel, quartet, multiplicité |
| `ContactGeometry.lean` | §4 — contacts uniques, `GammaFromContacts`, `BetaFromContacts`, `ZeroFromContacts` |
| `ZeroGrammar.lean` | §5–§6 — source complète, `ZeroGrammar` et ses projections |
| `PrimeHistory.lean` | §8 — axe algébrique, `PrimeHistory` immuable |
| `HarmonicTower.lean` | §7, §15 — Tour, `RadialDeformationForZero` |
| `PrimeEnvironment.lean` | §9 — cellule, `CentralPrimeForZeroAtStage`, environnement |
| `ChebyshevVonMangoldt.lean` | §10 — `ChebyshevRelation`, `VonMangoldtRelation` |
| `PrimeNullityOrder.lean` | §13 — **C0, démontré** |
| `PrimeBlockFirstReturn.lean` | §20–§21 — `PrimeBlock`, `GrammarStateForPrime`, `FirstReturnForPrime` |
| `NonCompensation.lean` | §16 — non-compensation au niveau des contacts et de `ZeroGrammar` |
| `CriticalObligations.lean` | §11–§12, §17–§18 — réduction arithmétique de C2, audit de force, buts exacts NOT_PROVED |
| `Universalisation.lean` | §27 — conjugaison, pont `ZeroNonTrivialIsCentral ↔ RiemannHypothesis` |
| `Audit/PrintAxioms.lean` | audit d'axiomes |

## État

```text
C0 = PROVED
C1 = NOT_PROVED     (PrimeHistoryFromZeros non défini fidèlement)
C2 = NOT_PROVED     (réduit à un premier dans une fente multiplicative)
C3 = NOT_PROVED     (même verrou arithmétique)
C4 = NOT_PROVED     (bloqué en amont par C3 et par §11)
CONTRADICTION_1 = NOT_PROVED
CONTRADICTION_2 = NOT_PROVED
RIEMANN_HYPOTHESIS_PROVED = false
sorry = 0, admit = 0, axiomes = [propext, Classical.choice, Quot.sound]
```
