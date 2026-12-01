#!/usr/bin/env bash
# E342 — reproduction complète. Producteur (premiers seuls) puis gel, non-circularité, validateur, tables, Lean.
set -euo pipefail
cd "$(dirname "$0")"
python3 -E producer/grammar_windows.py
for c in 28 30; do
  python3 -E -u producer/inverse_e342.py $c | tee producer_out/inverse_log_cut$c.txt
  python3 -E -u producer/weighted_fit_correction.py $c | tee producer_out/weighted_fit_cut${c}_log.txt
  python3 -E -u producer/weighted_enclosure.py $c | tee producer_out/weighted_enclosure_cut${c}_log.txt
done
python3 -E -u producer/single_mode_rule.py 28 | tee producer_out/single_mode_rule_cut28_log.txt
python3 -E -u producer/admissible_slices.py 28 | tee producer_out/admissible_slices_log.txt
python3 -E -u producer/admissible_slices.py 28 weighted | tee producer_out/admissible_slices_weighted_log.txt
python3 -E -u producer/ghost_check.py | tee producer_out/ghost_check_log.txt
python3 -E -u noncircularity_check.py | tee producer_out/noncircularity_stdout.txt
python3 -E -u validator/validate_e342.py | tee validator_out/validation_stdout.txt
python3 -E validator/diag_rho3_leakage.py
python3 -E validator/figures_e342.py
python3 -E make_tables.py
cd ../.. && python3 experiments/e196_zeta_box_height_generator.py 30 3 120 && lake build RHV6Fresh.Terminal.ZetaBox30.Final \
  && lake env lean experiments/E342_PrimeInversionThreeZeros/lean/E342PrimeBand.lean
