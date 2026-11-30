#!/usr/bin/env bash
# E341 — reproduction complète : producteur, non-circularité, validateur (après), Lean.
set -euo pipefail
cd "$(dirname "$0")"
python3 -E producer/grammar_windows.py
python3 -E -u producer/inverse_prime_functional.py | tee producer_out/inverse_log.txt
python3 -E noncircularity_check.py
python3 -E -u validator/validate.py | tee validator_out/validation_stdout.txt
python3 -E make_journal.py
cd ../.. && lake env lean experiments/E341_GrammarWindowQualification/lean/E341Qualification.lean
