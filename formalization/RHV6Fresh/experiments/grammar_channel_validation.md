# Vérification du complément grammaire/canaux — 23 octobre 2026

Base examinée : e023ae385d087dde72a80cb0dc23bb03f2af8c92, main.
Ajouts uniquement ; aucun module de production modifié.

* `python3 experiments/grammar_channel_diagnostics.py` : sortie 0,
  quatre fenêtres de 5000 écarts, identités testées ; erreur flottante observée
  de sommation par parties 0.0 dans ces quatre calculs (pas une certification).
* `lake env lean experiments/TDD_GrammarChannelObstructions.lean` : sortie 0.
  Sept résultats ; leurs sept sorties `#print axioms` sont dans
  `grammar_channel_tdd.log`. Seulement propext, Classical.choice et Quot.sound,
  ou un sous-ensemble. Aucun sorryAx.
* Première élaboration du nouveau TDD : trois tactiques `ring` superflues après
  `simp` avaient produit « No goals to be solved ». Elles ont été retirées,
  puis le fichier complet a été recompilé avec succès.
* `lake build RHV6Fresh` : sortie 1. Journal complet :
  `grammar_channel_global_build.log`. But historique non résolu à
  `DemonstrationChain.lean:854:39`, cible False. Le journal affiche toujours
  sorryAx pour `riemannHypothesis_terminal` et pour
  `mirror_domination_premise_iff_riemannHypothesis` élaborés après l'erreur.
  Ils ne sont pas utilisés par le nouveau TDD.
* Le conflit d'import des deux `windowProjection` signalé dans l'audit précédent
  n'a pas été retesté ici ; le build s'arrête sur DemonstrationChain.

Les résultats anciens sont relus dans leurs sources et rapports. Cette
itération ne prétend pas recompiler tout l'ancien projet rh_gap_criterion ni
reproduire toutes les expériences E130–E376. Aucune nouvelle borne d'exposant
inférieur à un n'a été obtenue pour le reste lissé.
