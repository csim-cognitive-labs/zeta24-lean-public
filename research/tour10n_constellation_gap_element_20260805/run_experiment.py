#!/usr/bin/env python3
"""Tour 10N — minimal experiment on the GAP element of the constellation.

Single local proposition (H-GAP): the proper difference imposed by the presence of a
member off the critical line is carried by the GAP element of the constellation, and
it takes there the EXACT value 0.

Everything is exact rational arithmetic. No score, no correlation, no threshold, no
fitted parameter. Every verdict is a first exact difference.

The fabricated alterations are negative / specificity controls only. They are never a
premise of a proof and they say nothing about the true zeros.
"""
from __future__ import annotations

import json
import time
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
ZERO_MANIFEST = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"

ZERO_SAMPLE = 100                                   # certified manifest depth
PLACEMENTS = [Fraction(1, 4), Fraction(2, 5), Fraction(49, 100)]
COLLISION_POSITIONS = [0, 1, 7, 42, 99]             # ordered positions probed
HALF = Fraction(1, 2)


# --------------------------------------------------------------------------- #
# The constellation, its ordered heights, and its gaps.
# --------------------------------------------------------------------------- #

def load_heights(count: int) -> list[Fraction]:
    """Exact heights of the certified manifest, in their real order."""
    data = json.loads(ZERO_MANIFEST.read_text())
    zeros = sorted(data["zeros"], key=lambda z: z["zero_index"])[:count]
    return [Fraction(Decimal(z["gamma"])) for z in zeros]


def ordered_members(members: list[tuple[Fraction, Fraction]]) -> list[tuple[Fraction, Fraction]]:
    """Order the constellation by height, then by real part.

    This is the ordering carried by `orderedPositiveRepresentatives`: heights
    increase, and the real part only breaks a height equality.
    """
    return sorted(members, key=lambda m: (m[1], m[0]))


def constellation_gaps(members: list[tuple[Fraction, Fraction]]) -> list[Fraction]:
    """Consecutive differences of the ordered heights."""
    heights = [m[1] for m in ordered_members(members)]
    return [heights[i + 1] - heights[i] for i in range(len(heights) - 1)]


def real_constellation(heights: list[Fraction]) -> list[tuple[Fraction, Fraction]]:
    """Every member on the critical line: real part exactly 1/2."""
    return [(HALF, g) for g in heights]


def offline_constellation(
    heights: list[Fraction], position: int, beta: Fraction
) -> list[tuple[Fraction, Fraction]]:
    """The member at `position` is off the line, so its reflected-conjugate is there too.

    The symmetry is not optional: if `beta + i*gamma` is a member, then
    `(1 - beta) + i*gamma` is a distinct member of the SAME height.
    """
    members: list[tuple[Fraction, Fraction]] = []
    for index, gamma in enumerate(heights):
        if index == position:
            members.append((beta, gamma))
            members.append((Fraction(1) - beta, gamma))
        else:
            members.append((HALF, gamma))
    return members


def online_shifted_constellation(
    heights: list[Fraction], position: int, shift: Fraction
) -> list[tuple[Fraction, Fraction]]:
    """Specificity control: one height is moved, every member stays on the line."""
    moved = list(heights)
    moved[position] = moved[position] + shift
    return [(HALF, g) for g in moved]


# --------------------------------------------------------------------------- #
# Exact decisions.
# --------------------------------------------------------------------------- #

def first_zero_gap(gaps: list[Fraction]) -> int | None:
    """First ordered position carrying an exactly null gap."""
    for index, gap in enumerate(gaps):
        if gap == 0:
            return index
    return None


def first_gap_difference(
    reference: list[Fraction], altered: list[Fraction]
) -> dict[str, Any] | None:
    """First ordered position where the two gap sequences differ exactly."""
    for index in range(min(len(reference), len(altered))):
        if reference[index] != altered[index]:
            return {
                "position": index,
                "reference_gap": str(reference[index]),
                "altered_gap": str(altered[index]),
                "altered_gap_is_exactly_zero": altered[index] == 0,
            }
    if len(reference) != len(altered):
        return {
            "position": min(len(reference), len(altered)),
            "reference_gap": None,
            "altered_gap": None,
            "altered_gap_is_exactly_zero": False,
            "note": "sequences differ only in length",
        }
    return None


def safe_online_shift(heights: list[Fraction], position: int) -> Fraction:
    """A rational shift that keeps every height distinct and keeps the order.

    Half of the smaller neighbouring gap: the moved height cannot reach a neighbour.
    """
    candidates: list[Fraction] = []
    if position > 0:
        candidates.append(heights[position] - heights[position - 1])
    if position + 1 < len(heights):
        candidates.append(heights[position + 1] - heights[position])
    return min(candidates) / 2


def main() -> int:
    started = time.time()
    heights = load_heights(ZERO_SAMPLE)

    real_members = real_constellation(heights)
    real_gaps = constellation_gaps(real_members)

    # ---- The real constellation, unperturbed. --------------------------------
    real_zero_gap = first_zero_gap(real_gaps)
    real_min_gap = min(real_gaps)
    real_block: dict[str, Any] = {
        "member_count": len(real_members),
        "gap_count": len(real_gaps),
        "first_exactly_null_gap_position": real_zero_gap,
        "every_gap_strictly_positive": real_zero_gap is None,
        "smallest_gap_exact": str(real_min_gap),
        "smallest_gap_is_strictly_positive": real_min_gap > 0,
    }

    # ---- Control A: a member off the critical line. --------------------------
    offline_runs: list[dict[str, Any]] = []
    for position in COLLISION_POSITIONS:
        for beta in PLACEMENTS:
            members = offline_constellation(heights, position, beta)
            gaps = constellation_gaps(members)
            null_at = first_zero_gap(gaps)
            offline_runs.append(
                {
                    "collision_position": position,
                    "placement_re": str(beta),
                    "member_count": len(members),
                    "first_exactly_null_gap_position": null_at,
                    "carries_an_exactly_null_gap": null_at is not None,
                    "first_gap_difference_from_real": first_gap_difference(real_gaps, gaps),
                }
            )

    # ---- Control B: specificity, an alteration that stays on the line. -------
    online_runs: list[dict[str, Any]] = []
    for position in COLLISION_POSITIONS:
        shift = safe_online_shift(heights, position)
        members = online_shifted_constellation(heights, position, shift)
        gaps = constellation_gaps(members)
        null_at = first_zero_gap(gaps)
        online_runs.append(
            {
                "moved_position": position,
                "shift_exact": str(shift),
                "member_count": len(members),
                "first_exactly_null_gap_position": null_at,
                "carries_an_exactly_null_gap": null_at is not None,
                "first_gap_difference_from_real": first_gap_difference(real_gaps, gaps),
            }
        )

    # ---- Pre-registered decision. -------------------------------------------
    offline_all_null = all(run["carries_an_exactly_null_gap"] for run in offline_runs)
    online_none_null = all(not run["carries_an_exactly_null_gap"] for run in online_runs)
    real_none_null = real_block["every_gap_strictly_positive"]

    if offline_all_null and online_none_null and real_none_null:
        decision = "A_HYPOTHESIS_SUPPORTED"
    elif offline_all_null and not online_none_null:
        decision = "B_HYPOTHESIS_PARTIALLY_SUPPORTED"
    elif not offline_all_null:
        decision = "C_HYPOTHESIS_REFUTED_AT_EXACT_SCOPE"
    else:
        decision = "D_EXPERIMENT_NOT_DECISIVE"

    summary = {
        "experiment": "tour10n_constellation_gap_element",
        "local_proposition": (
            "the proper difference imposed by a member off the critical line is carried "
            "by the GAP element of the constellation, where it takes the exact value 0"
        ),
        "arithmetic": "exact rational, no floating point in any decision",
        "zero_sample": ZERO_SAMPLE,
        "real_constellation": real_block,
        "offline_controls": offline_runs,
        "online_specificity_controls": online_runs,
        "offline_controls_all_carry_a_null_gap": offline_all_null,
        "online_controls_never_carry_a_null_gap": online_none_null,
        "decision": decision,
        "elapsed_seconds": round(time.time() - started, 3),
    }

    (HERE / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
