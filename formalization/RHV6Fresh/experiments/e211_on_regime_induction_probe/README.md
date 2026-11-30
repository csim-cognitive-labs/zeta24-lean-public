# E211 — Le compilateur comme instrument de découverte : trois sondes d'induction du régime ON

- `OnRegimeInductionProbe.lean` : module EXPÉRIMENTAL, hors du graphe de build (non importé par `RHV6Fresh.lean`, non couvert par le
  glob du lakefile) ; compilé seul par `lake env lean experiments/e211_on_regime_induction_probe/OnRegimeInductionProbe.lean`.
  Il contient volontairement trois buts non résolus (`unsolved goals`), aucun `sorry`, aucun `admit`, aucun axiome. Il ne modifie
  aucun théorème validé.
- `probe_raw.log` : sortie brute de Lean (contexte complet et but de chaque sonde).
- `e211_journal_compilateur.md` : journal (étapes A–G de la mission : ancrage réutilisé, hypothèses d'induction, réduction, buts
  résiduels, comparaison, extraction de la propriété manquante).
- Théorèmes effectivement prouvés : module permanent `RHV6Fresh/Terminal/OnRegimeInduction.lean` (17 théorèmes, 2 objets, axiomes
  standard), importé par la bibliothèque et composé dans la transmission.

| Sonde | But | Dernier but non fermé |
|---|---|---|
| 1 conservation radiale | `β_{n+1} = 1/2` | `False` sous `β_l < 1/2` avec toutes les conséquences acquises en contexte |
| 2 conservation du comptage | `ΔN = ΔN₀` (`lineDefect T_e T_l = 0`) | `∀ z, T_z = T_l → β_z = 1/2` (fibre d'arrivée entièrement ON) |
| 3 conservation du miroir | `mirror(z_{n+1}) = z_{n+1}` | `ρ_l = 1 − ρ̄_l` |

Les trois buts sont équivalents sous les hypothèses exactes de l'induction (`regime_probes_equivalent`, démontré) ; aucun n'exige de
condition supplémentaire de multiplicité ou de classement. Le pas de comptage `N(T_l) < N(T_e) + 2` est strictement plus fort
(simplicité et unicité). La plus faible proposition suffisante trouvée, `ΔD(T_e, T_l) = 0`, est équivalente à RH une fois quantifiée
(`lineDefect_invariant_iff_riemannHypothesis`). Contre-modèle du système réduit : `β = 1/4` (`reducedContactSystem_not_identifying`).
