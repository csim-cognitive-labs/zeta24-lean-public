"""Check the supplemental kernel exports; run from formalization/RHV6Fresh.

lake env lean --run experiments/constraint_correlation_20261026/DumpConstraints.lean RHV6Fresh RHV3Lean experiments/constraint_correlation_20261026/review_metadata experiments/constraint_correlation_20261026/review_modules.txt
lake env lean --run experiments/constraint_correlation_20261026/DumpEdges.lean experiments/constraint_correlation_20261026/review_modules.txt experiments/constraint_correlation_20261026/review_edges.jsonl
python3 experiments/constraint_correlation_20261026/review_check.py
"""
import json
from pathlib import Path

out = Path(__file__).parent
prefix = "RHV6Fresh.ConstraintCorrelation."
edges = {r["name"]: r for r in map(json.loads, (out / "review_edges.jsonl").read_text().splitlines())}
metadata = {r["full_name"]: r for r in map(json.loads, (out / "review_metadata.jsonl").read_text().splitlines())}
assert len(metadata) == 18, "Incomplete export: wait for DumpConstraints to finish"
for name, row in metadata.items():
    assert set(row["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}, name
expected = {
    "pivot_log_contact_ratio": ["RHV6Fresh.pivotPair_lastRayContact"],
    "pivot_reading_iff_residual": [prefix + "pivot_log_contact_ratio"],
    "pivot_reading_excluded_of_residual_gap": [prefix + "pivot_reading_iff_residual"],
    "pivotResidual_bounds": [prefix + "pivotResidual"],
    "pivot_gemini_boundary": ["RHV6Fresh.pivotCoordinate", prefix + "pivotResidual"],
    "passage_reading_excluded_of_residual_gap": [prefix + "pivot_reading_excluded_of_residual_gap", "RHV6Fresh.expectedMinimumPrime_eq_laterOccurrence"],
    "expected_reading_excluded_of_magnitude_gap": [prefix + "pivot_reading_excluded_of_residual_gap", "RHV6Fresh.primeGapLogRatio_eq_log_one_add"],
}
checks = []
for name, required in expected.items():
    row = edges[prefix + name]
    used = {d["name"] for d in row["body_dependencies"]}
    assert set(required) <= used, (name, set(required) - used)
    axioms = metadata[prefix + name]["axioms"]
    assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, (name, axioms)
    checks.append({"theorem": name, "required_body_dependencies": required,
                   "axioms": axioms, "verified": True})
(out / "review_checks.json").write_text(json.dumps(checks, indent=2) + "\n")
print(f"{len(checks)} supplemental checks; {len(metadata)} theorem axiom lists checked")
