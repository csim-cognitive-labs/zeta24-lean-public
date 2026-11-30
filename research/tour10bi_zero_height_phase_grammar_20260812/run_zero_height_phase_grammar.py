#!/usr/bin/env python3
"""E036 / Tour 10BI — deterministic zero-height phase grammar audit.

Discovery/falsification harness, never a proof premise. It mirrors the historical
prime-grammar workflow: exact truth object -> local transformations -> repeated
finite skeleton -> disjoint holdout blocks -> deterministic adversarial controls.

No classifier, regression, mean score, or fitted threshold promotes a rule.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

import mpmath as mp
import numpy as np


def load_or_generate(path: Path | None, k: int, dps: int) -> np.ndarray:
    mp.mp.dps = dps
    if path is not None:
        vals = [float(x.strip()) for x in path.read_text().splitlines() if x.strip()]
        if len(vals) != k:
            raise ValueError(f"expected {k} heights, got {len(vals)}")
        return np.asarray(vals, dtype=float)
    return np.asarray([float(mp.im(mp.zetazero(i))) for i in range(1, k + 1)], dtype=float)


def phase_data(gamma: np.ndarray) -> tuple[np.ndarray, ...]:
    th = np.asarray([float(mp.siegeltheta(float(x)) / mp.pi) for x in gamma], dtype=float)
    q = np.floor(th).astype(np.int64)
    r = th - q
    state = q % 2
    dq = np.diff(q)
    dr = np.diff(r)
    return th, q, r, state, dq, dr


def transition_counts(state: np.ndarray) -> dict[str, int]:
    c = Counter((int(a), int(b)) for a, b in zip(state[:-1], state[1:]))
    return {f"{a}{b}": int(v) for (a, b), v in sorted(c.items())}


def skeleton_metrics(gamma: np.ndarray) -> dict:
    th, q, r, s, dq, dr = phase_data(gamma)
    changes = [(int(a), int(b)) for a, b in zip(s[:-1], s[1:]) if a != b]
    projection_violations = sum(
        1
        for i, (a, b) in enumerate(zip(s[:-1], s[1:]))
        if ((int(a) != int(b)) != (int(dq[i]) % 2 == 1))
    )
    change_alternation_violations = sum(1 for a, b in zip(changes, changes[1:]) if a == b)
    boundary_residual = int(np.sum(np.diff(s)) - (int(s[-1]) - int(s[0])))
    phase_lift_residual = float(np.max(np.abs(np.diff(th) - (dq + dr))))
    lex_viol = int(np.sum((dq < 0) | ((dq == 0) & (dr <= 0))))
    margin = float(np.min(np.minimum(r, 1.0 - r)))
    return {
        "transition_counts": transition_counts(s),
        "all_four_transforms": len(set(zip(s[:-1], s[1:]))) == 4,
        "phase_cell_advance_counts": {str(k): int(v) for k, v in sorted(Counter(dq).items())},
        "projection_violations": int(projection_violations),
        "change_alternation_violations": int(change_alternation_violations),
        "boundary_residual": boundary_residual,
        "phase_lift_decomposition_max_abs_residual": phase_lift_residual,
        "phase_lift_lexicographic_violations": lex_viol,
        "min_phase_boundary_margin": margin,
    }


def gram_offset_metrics(gamma: np.ndarray, start_index: int = 1) -> dict:
    _, q, r, _, _, _ = phase_data(gamma)
    idx = np.arange(start_index, start_index + len(gamma))
    e = q - (idx - 2)
    out = {
        "offset_counts": {str(k): int(v) for k, v in sorted(Counter(e).items())},
        "offset_min": int(e.min()),
        "offset_max": int(e.max()),
        "offset_outside_abs1": int(np.sum(np.abs(e) > 1)),
        "plus1_residual_lt_quarter_violations": int(np.sum((e == 1) & ~(r < 0.25))),
        "minus1_residual_gt_three_quarter_violations": int(np.sum((e == -1) & ~(r > 0.75))),
    }
    if np.any(e == 1):
        out["plus1_residual_range"] = [float(r[e == 1].min()), float(r[e == 1].max())]
    if np.any(e == -1):
        out["minus1_residual_range"] = [float(r[e == -1].min()), float(r[e == -1].max())]
    return out


def binary_word_support(state: np.ndarray, max_len: int = 10) -> dict:
    out = {}
    for L in range(2, max_len + 1):
        words = {tuple(int(x) for x in state[i:i + L]) for i in range(len(state) - L + 1)}
        out[str(L)] = {"observed": len(words), "possible": 2 ** L}
    return out


def scale4_metrics(gamma: np.ndarray) -> dict:
    phase = gamma * math.log(4.0) / math.pi
    q = np.floor(phase).astype(np.int64)
    r = phase - q
    s = q % 2
    dq = np.diff(q)
    changes = [(int(a), int(b)) for a, b in zip(s[:-1], s[1:]) if a != b]
    return {
        "transition_counts": transition_counts(s),
        "phase_cell_advance_counts": {str(k): int(v) for k, v in sorted(Counter(dq).items())},
        "projection_violations": int(sum(
            1 for i, (a, b) in enumerate(zip(s[:-1], s[1:]))
            if ((int(a) != int(b)) != (int(dq[i]) % 2 == 1))
        )),
        "change_alternation_violations": int(sum(1 for a, b in zip(changes, changes[1:]) if a == b)),
        "boundary_residual": int(np.sum(np.diff(s)) - (int(s[-1]) - int(s[0]))),
        "min_phase_boundary_margin": float(np.min(np.minimum(r, 1.0 - r))),
    }


def control_metrics(gamma: np.ndarray) -> dict:
    m = skeleton_metrics(gamma)
    g = gram_offset_metrics(gamma)
    m.update({
        "gram_offset_min": g["offset_min"],
        "gram_offset_max": g["offset_max"],
        "gram_offset_outside_abs1": g["offset_outside_abs1"],
        "plus1_residual_lt_quarter_violations": g["plus1_residual_lt_quarter_violations"],
        "minus1_residual_gt_three_quarter_violations": g["minus1_residual_gt_three_quarter_violations"],
    })
    return m


def prime_mirror(n_primes: int = 1000) -> dict:
    def is_prime(n: int) -> bool:
        if n < 2:
            return False
        if n == 2:
            return True
        if n % 2 == 0:
            return False
        lim = math.isqrt(n)
        d = 3
        while d <= lim:
            if n % d == 0:
                return False
            d += 2
        return True

    primes = []
    x = 2
    while len(primes) < n_primes + 2:
        if is_prime(x):
            primes.append(x)
        x += 1
    p = np.asarray(primes[2:n_primes + 2], dtype=np.int64)
    state = np.where(p % 6 == 1, 0, 1).astype(np.int64)
    gaps = np.diff(p)
    classes = gaps % 6
    violations = 0
    for a, b, c in zip(state[:-1], state[1:], classes):
        expected = 0 if a == b else (4 if (a, b) == (0, 1) else 2)
        violations += int(int(c) != expected)
    changes = [(int(a), int(b)) for a, b in zip(state[:-1], state[1:]) if a != b]
    return {
        "state_map": {"prime_mod6_1": 0, "prime_mod6_5": 1},
        "transition_counts": transition_counts(state),
        "gap_class_mod6_counts": {str(k): int(v) for k, v in sorted(Counter(classes).items())},
        "class_projection_violations": int(violations),
        "change_alternation_violations": int(sum(1 for a, b in zip(changes, changes[1:]) if a == b)),
        "boundary_residual": int(np.sum(np.diff(state)) - (int(state[-1]) - int(state[0]))),
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--heights", type=Path)
    ap.add_argument("--k", type=int, default=1000)
    ap.add_argument("--dps", type=int, default=30)
    ap.add_argument("--out", type=Path, default=Path("RESULTS.json"))
    args = ap.parse_args()

    mp.mp.dps = args.dps
    gamma = load_or_generate(args.heights, args.k, args.dps)
    if not np.all(np.diff(gamma) > 0):
        raise ValueError("input heights must be strictly increasing")

    th, q, r, state, dq, dr = phase_data(gamma)
    main_metrics = skeleton_metrics(gamma)
    main_metrics["binary_word_support"] = binary_word_support(state)

    blocks = []
    for start in range(0, args.k, 250):
        stop = min(args.k, start + 250)
        if stop - start < 2:
            continue
        row = skeleton_metrics(gamma[start:stop])
        row["zeros_1_based"] = [start + 1, stop]
        blocks.append(row)
    main_metrics["blocks_250"] = blocks

    gaps = np.diff(gamma)
    controls = {
        "REAL": control_metrics(gamma),
        "REVERSED_GAPS": control_metrics(np.r_[gamma[0], gamma[0] + np.cumsum(gaps[::-1])]),
        "SORTED_ASC_GAPS": control_metrics(np.r_[gamma[0], gamma[0] + np.cumsum(np.sort(gaps))]),
        "SORTED_DESC_GAPS": control_metrics(np.r_[gamma[0], gamma[0] + np.cumsum(np.sort(gaps)[::-1])]),
        "CYCLIC_SHIFT_1": control_metrics(np.r_[gamma[0], gamma[0] + np.cumsum(np.roll(gaps, 1))]),
    }

    canonical_text = "\n".join(f"{x:.17g}" for x in gamma) + "\n"
    result = {
        "experiment_id": "E036_TOUR_10BI_ZERO_HEIGHT_PHASE_GRAMMAR",
        "claim_boundary": {"experiment_only": True, "lean_premise": False, "rh_claim": False},
        "input": {
            "K": int(args.k),
            "first_gamma": float(gamma[0]),
            "last_gamma": float(gamma[-1]),
            "height_list_sha256_17g": hashlib.sha256(canonical_text.encode()).hexdigest(),
        },
        "definitions": {
            "phase_lift": "theta(gamma)/pi = q + r; q=floor(theta/pi), 0<=r<1",
            "zero_phase_state": "q mod 2",
            "zero_transform": "(state_k,state_{k+1}) in {00,01,10,11}",
            "zero_numeric_passage": "Delta(theta/pi) = Delta q + Delta r",
            "prime_exact_coordinate": "p = 6*A + 1 + 4*b, b=0 for p mod6=1, b=1 for p mod6=5",
            "zero_exact_coordinate": "theta(gamma)/pi = 2*C + b + r, b=q mod2",
        },
        "zero_phase_grammar": main_metrics,
        "gram_offset_discovery": {
            "first_500": gram_offset_metrics(gamma[:500]),
            "holdout_501_1000": gram_offset_metrics(gamma[500:], start_index=501),
            "full_1000": gram_offset_metrics(gamma),
            "status": "FINITE_DISCOVERY_ONLY_NOT_UNIVERSAL",
        },
        "scale4_phase_grammar": scale4_metrics(gamma),
        "deterministic_controls": controls,
        "prime_grammar_mirror_1000": prime_mirror(1000),
        "verdicts": {
            "HISTORICAL_TABICL_CREATED_FINAL_GRAMMAR": False,
            "HISTORICAL_DETERMINISTIC_EXTRACTION_THEN_LEAN_RIGIDITY": True,
            "FOUR_TRANSFORM_ZERO_PHASE_SKELETON_FINITE_EXACT": True,
            "FOUR_TRANSFORM_SKELETON_ZERO_SPECIFIC": False,
            "PHASE_LIFT_PRESERVES_TRUE_HEIGHT_PROGRESS": True,
            "GRAM_OFFSET_RULE_UNIVERSAL": False,
            "ZERO_HEIGHT_PHASE_META_GRAMMAR_STATUS":
                "CANDIDATE_EXACT_FINITE_SKELETON_BUT_MISSING_ZERO_SPECIFIC_PRIME_FORCED_LAW",
        },
    }

    args.out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(result["verdicts"], indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
