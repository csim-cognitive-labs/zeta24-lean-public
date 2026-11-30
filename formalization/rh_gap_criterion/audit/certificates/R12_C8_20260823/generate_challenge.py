#!/usr/bin/env python3
"""Reconstruct the exact R12/C8 comparator inputs byte for byte.

The generated Challenge.lean contains comparator placeholders and must only be
written to an external temporary replay directory.  It is not part of the
active RhGapCriterion Lean library.
"""

from __future__ import annotations

import argparse
import hashlib
from pathlib import Path


FILES = {
    "Challenge.lean": """import RhGapCriterion.Audit.TrustedNativeZeta

theorem trustedR12PartitionWrapper (T : ℝ) :
    RhGapTrusted.R12PartitionStatement T := by
  sorry

theorem trustedC8BarycentricWrapper (T : ℝ) :
    RhGapTrusted.C8BarycentricStatement T := by
  sorry
""",
    "Solution.lean": """import RhGapCriterion.Audit.TrustedNativeBridge

theorem trustedR12PartitionWrapper (T : ℝ) :
    RhGapTrusted.R12PartitionStatement T :=
  RhGap.SemanticTransportClosure20260821.trustedR12Partition T

theorem trustedC8BarycentricWrapper (T : ℝ) :
    RhGapTrusted.C8BarycentricStatement T :=
  RhGap.SemanticTransportClosure20260821.trustedC8Barycentric T
""",
    "config.json": """{
  "challenge_module": "Challenge",
  "solution_module": "Solution",
  "theorem_names": [
    "trustedR12PartitionWrapper",
    "trustedC8BarycentricWrapper"
  ],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "enable_nanoda": true
}
""",
}

EXPECTED_SHA256 = {
    "Challenge.lean": "c94391e2cd46a02226842c54114aa0bfa7be83cc51e17af6fbe5d5f2619b22bf",
    "Solution.lean": "f1f33d56a930c73a38f14c6c87f884a17b85cba8e9b859a625bb6bdd4088dc74",
    "config.json": "64d6766dde57d3db1263bd8ab74538821cf4f47a6b0c0c5b11933b2ab4fd866a",
}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("output_dir", type=Path)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)

    for name, text in FILES.items():
        data = text.encode("utf-8")
        actual = digest(data)
        expected = EXPECTED_SHA256[name]
        if actual != expected:
            raise SystemExit(f"embedded {name} hash mismatch: {actual} != {expected}")
        path = args.output_dir / name
        path.write_bytes(data)
        reread = digest(path.read_bytes())
        if reread != expected:
            raise SystemExit(f"written {name} hash mismatch: {reread} != {expected}")
        print(f"{expected}  {name}")


if __name__ == "__main__":
    main()
