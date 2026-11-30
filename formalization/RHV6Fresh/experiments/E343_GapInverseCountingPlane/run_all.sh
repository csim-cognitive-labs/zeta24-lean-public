#!/usr/bin/env bash
# E343 — reproduction complète : producteur (premiers seuls), non-circularité, validateur (zéros certifiés), tables.
set -euo pipefail
cd "$(dirname "$0")"
python3 -E -u producer/inverse_gaps.py 12 | tee producer_out/inverse_log.txt
python3 -E -u noncircularity_check.py | tee producer_out/noncircularity_stdout.txt
python3 -E -u validator/validate_e343.py | tee validator_out/validation_stdout.txt
python3 -E make_tables.py
