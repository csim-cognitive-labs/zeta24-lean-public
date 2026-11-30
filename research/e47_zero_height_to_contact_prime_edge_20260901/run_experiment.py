from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
E45 = ROOT / "research/e45_corrected_tower_three_prime_gap_audit_20260901/RESULTS.json"
OUT = Path(__file__).resolve().parent / "RESULTS.json"


def main() -> None:
    data = json.loads(E45.read_text(encoding="utf-8"))
    rows = data["rows"]
    assert len(rows) == 15

    passages = []
    for i in range(14):
        a = rows[i]
        b = rows[i + 1]
        zero_gap = float(a["zero_height_gap_next"])
        pivot_gap = int(b["pivot"]) - int(a["pivot"])
        contact_gap = int(a["contact_prime_gaps"][0])
        passages.append({
            "zero_passage": [i + 1, i + 2],
            "zero_height_gap": a["zero_height_gap_next"],
            "pivot_passage": [a["pivot"], b["pivot"]],
            "pivot_prime_gap": pivot_gap,
            "contact_first_prime_gap": contact_gap,
            "contact_gap_equals_pivot_gap": contact_gap == pivot_gap,
            "raw_zero_height_gap_equals_prime_gap": abs(zero_gap - pivot_gap) < 1e-12,
        })

    out = {
        "experiment": "E47 zero-height passage to contact-read canonical prime-edge audit",
        "date": "2026-09-01",
        "source": "E45 corrected 15-zero tower audit",
        "passages": passages,
        "summary": {
            "zero_passage_count": len(passages),
            "contact_gap_equals_consecutive_pivot_gap_count": sum(
                p["contact_gap_equals_pivot_gap"] for p in passages
            ),
            "raw_numeric_zero_gap_equals_prime_gap_count": sum(
                p["raw_zero_height_gap_equals_prime_gap"] for p in passages
            ),
            "experimental_conclusion": (
                "For all 14 adjacent zero passages, the first prime gap read by the true-contact "
                "tower of the left zero is exactly the gap between its pivot and the next zero's "
                "pivot. This certifies adjacency alignment on the sample, not equality of the "
                "real zero-height gap with the integer prime gap."
            ),
        },
    }

    assert out["summary"]["contact_gap_equals_consecutive_pivot_gap_count"] == 14
    assert out["summary"]["raw_numeric_zero_gap_equals_prime_gap_count"] == 0
    OUT.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(out["summary"], indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
