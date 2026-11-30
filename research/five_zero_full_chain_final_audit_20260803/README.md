# Audit final de chaîne — Tour 10C, Partie III

Dossier expérimental `INFORMATIF ET EXPLORATOIRE`, `NON NORMATIF`, `AUCUNE PRÉMISSE DE PREUVE`.
Voir `PREREGISTRATION.md` pour la définition exacte de chaque test AVANT exécution.

## Contenu

* `PREREGISTRATION.md` — préenregistrement, rédigé avant toute exécution.
* `run_full_chain_audit.py` — script unique, mono-processus, déterministe, `mpmath` (`mp.dps`
  configurable par étage). Réutilise EXACTEMENT les définitions Lean (`p`, `g`, `aT`, `phiOf`,
  `innovationJ`, `blockKernelWeight`, `scaleBlockPairEnergy`, bords canoniques `my(x)`/`mx(x)`) —
  aucune redéfinition ad hoc.
* `inputs/real_zeros_reference.txt` — les 5 premiers zéros non triviaux (`mpmath.zetazero`),
  `mp.dps=100`.
* `inputs/synthetic_seeds.md` — description des germes synthétiques adversariaux (campagne S).
* `results/*.csv`, `results/summary.json` — sorties déterministes, exécutées 3 fois (stages 1–3),
  déterminisme vérifié octet pour octet sur deux exécutions du stage 1 et deux du stage 3.
* `FINAL_REPORT.md` — synthèse des résultats, contradictions (aucune trouvée), prochaines étapes.

## Reproduire

```bash
cd /opt/NeuroSymbolicModel/research/five_zero_full_chain_final_audit_20260803
../../venv/bin/python run_full_chain_audit.py --stage 1   # x <= 1e4, dps=80
../../venv/bin/python run_full_chain_audit.py --stage 2   # x <= 1e5, dps=100
../../venv/bin/python run_full_chain_audit.py --stage 3   # x <= 1e6, dps=100
```

Chaque étage régénère TOUS les CSV `results/` avec la plage `x` cumulative de son étage (et des
étages précédents). Les CSV publiés dans ce dossier correspondent à la dernière exécution du
Stage 3.
