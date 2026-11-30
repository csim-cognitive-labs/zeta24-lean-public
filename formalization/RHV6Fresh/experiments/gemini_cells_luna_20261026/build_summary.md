# Compilation de vérification — 2026-10-26

- Dépôt : `/opt/zeta24-lean`, HEAD `71163d33e94265477adc53b99df4fa7ac971cfcf`.
- Commande exécutée : `lake build RHV6Fresh`, depuis `formalization/RHV6Fresh`.
- Code de sortie observé : **1**.
- Erreurs localisées `.lean` : **1**.
- Erreur reproduite : `RHV6Fresh/Terminal/DemonstrationChain.lean:856:39: unsolved goals`, but `False`.
- `riemannHypothesis_terminal` dépend de `[propext, sorryAx, Classical.choice, Quot.sound]`.
- Aucun fichier Lean modifié pour cet audit.
- Journal complet compressé : [lake_build.log.gz](lake_build.log.gz).
- Contexte du but : [terminal_error.txt](terminal_error.txt).
- SHA-256 du journal décompressé : `4f2acde559746479903469cec1dcc1d275ca098a4c096dacefa246fca290c6b5`.

Le build reproduit le verrou documenté ; il ne s’agit pas d’une erreur de syntaxe. Les sondes de `probe.py` ont terminé avec succès (18 configurations miroir, 3 comparaisons d’écarts). Elles ne déchargent pas le raccord arithmétique.
