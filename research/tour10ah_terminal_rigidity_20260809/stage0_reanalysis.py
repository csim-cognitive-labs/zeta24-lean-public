#!/usr/bin/env python3
"""Tour 10AH — STAGE_0 reanalysis.

Deterministic reanalysis of the existing Tour 10K / Tour 10L artefacts under the
pre-registered AMPLITUDE LAW (PREREGISTRATION.md §2). No new heavy computation, no
randomness, no statistical inference, no holdout read.
"""

from __future__ import annotations

import csv
import json
import math
from collections import defaultdict
from decimal import Decimal
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TOUR10K = ROOT / "research" / "tour10k_exact_correspondence_intruder_20260804"
TOUR10L = ROOT / "research" / "tour10l_effet_ligne_critique_20260804"

# Frozen in PREREGISTRATION.md §2 before any computation.
X_BASELINE_BREAK = 53.0
DETECTION_THRESHOLD = 0.5
PASS_MIN_AGREEMENT = 22
GRID_SIZE = 25


def amplitude(members: list[tuple[float, float]], x: float) -> float:
    """A(x) = sum_m x^{beta_m} / (|rho_m| * log x)  — pre-registered §2."""
    log_x = math.log(x)
    return sum(x**beta / (math.hypot(beta, gamma) * log_x) for beta, gamma in members)


def members_for(beta: float, gamma: float) -> list[tuple[float, float]]:
    """Exactly the injection rule of Tour 10K's `intruder_members`."""
    if beta == 0.50:
        return [(0.5, gamma), (0.5, -gamma)]
    return [(beta, gamma), (beta, -gamma), (1 - beta, gamma), (1 - beta, -gamma)]


def run_p1() -> dict:
    """P1 — does the amplitude law alone reproduce Tour 10K's detection outcomes?"""
    rows = list(csv.DictReader(open(TOUR10K / "intruder_first_differences.csv")))
    out, agree = [], 0
    for r in rows:
        if not r["INTRUDER_BETA"]:
            continue  # the control row (member_count = 0), not an intruder config
        beta, gamma = float(r["INTRUDER_BETA"]), float(r["INTRUDER_GAMMA"])
        a = amplitude(members_for(beta, gamma), X_BASELINE_BREAK)
        predicted = a >= DETECTION_THRESHOLD
        observed = r["DETECTED_BEFORE_BASELINE_BREAK"] == "True"
        ok = predicted == observed
        agree += ok
        out.append({
            "beta": beta, "gamma": gamma,
            "amplitude_at_53": round(a, 6),
            "predicted_detected": predicted,
            "observed_detected": observed,
            "agreement": ok,
        })
    return {
        "configurations": len(out),
        "agreement_count": agree,
        "agreement_rate": round(agree / len(out), 4),
        "pass_criterion": f">= {PASS_MIN_AGREEMENT} / {GRID_SIZE}",
        "verdict": "PASS" if agree >= PASS_MIN_AGREEMENT else "FAIL",
        "rows": out,
    }


def run_p1_posthoc_separability(p1: dict) -> dict:
    """POST-HOC descriptive statistic — NOT a pre-registered test.

    The pre-registered P1 fixed both the functional form A(x) and the threshold 0.5.
    The threshold failed. This block asks the strictly weaker, threshold-free
    question: does A alone ORDER the observed outcomes, i.e. does ANY threshold
    separate detected from undetected? Reported as description only; the threshold is
    read off the data, so this can never count as a passed test.
    """
    det = [r["amplitude_at_53"] for r in p1["rows"] if r["observed_detected"]]
    und = [r["amplitude_at_53"] for r in p1["rows"] if not r["observed_detected"]]
    separable = max(und) < min(det)
    return {
        "STATUS": "POST_HOC_DESCRIPTIVE_NOT_A_PREREGISTERED_TEST",
        "max_amplitude_among_undetected": round(max(und), 6),
        "min_amplitude_among_detected": round(min(det), 6),
        "single_threshold_separates_all_25": separable,
        "separating_interval": [round(max(und), 6), round(min(det), 6)] if separable else None,
        "undetected_configurations": [
            {"beta": r["beta"], "gamma": r["gamma"], "amplitude_at_53": r["amplitude_at_53"]}
            for r in p1["rows"] if not r["observed_detected"]],
        "note": "Threshold read off the data. Requires independent confirmation.",
    }


def run_p2() -> dict:
    """P2 — line-specific discrimination on Tour 10L's matched ON/OFF pairs."""
    rows = [r for r in csv.DictReader(open(TOUR10L / "premieres_differences.csv"))
            if r["statut"] == "RECEVABLE"]
    by = defaultdict(lambda: {"off_earlier": 0, "same": 0, "on_earlier": 0})

    def val(s: str) -> int | None:
        return int(s) if s not in ("", "None") else None

    for r in rows:
        d = str(abs(Decimal(r["placement_gauche"]) - Decimal("0.5")))
        on = val(r["premiere_difference_ligne_critique"])
        off = val(r["premiere_difference_hors_ligne_critique"])
        if on is None or off is None:
            continue
        key = "off_earlier" if off < on else ("same" if off == on else "on_earlier")
        by[d][key] += 1

    table, zero_bins = [], []
    for d in sorted(by, key=Decimal):
        c = by[d]
        n = c["off_earlier"] + c["same"] + c["on_earlier"]
        lsd = (c["off_earlier"] - c["on_earlier"]) / n
        if lsd == 0.0:
            zero_bins.append(d)
        table.append({"distance": d, **c, "n": n, "LSD": round(lsd, 4)})

    d0 = max((Decimal(d) for d in zero_bins), default=Decimal("0"))
    return {
        "pairs_analysed": sum(t["n"] for t in table),
        "table": table,
        "zero_discrimination_bins": zero_bins,
        "largest_distance_with_zero_discrimination": str(d0),
        "rigidity_pass_criterion": "LSD(d) > 0 for every d > 0",
        "verdict": "PASS" if d0 == 0 else "FAIL",
        "on_control_ever_earlier": any(t["on_earlier"] > 0 for t in table),
    }


def main() -> int:
    p1, p2 = run_p1(), run_p2()
    p1post = run_p1_posthoc_separability(p1)
    result = {
        "P1_POSTHOC_SEPARABILITY": p1post,
        "STARTING_MAIN_SHA": "b13ee51a911c6ed46ec7fe13e230669b6504f1a4",
        "STAGE": "STAGE_0_REANALYSIS_ONLY",
        "EXACT_EVALUABLE_DOMAIN_5_ZEROS": "x <= 53",
        "EXACT_EVALUABLE_DOMAIN_100_ZEROS": "x <= 211",
        "STAGE_1_2_3_STATUS": "NOT_EXECUTABLE_FOR_RECONSTRUCTION_OBSERVABLES",
        "P1_AMPLITUDE_LAW": p1,
        "P2_LINE_SPECIFIC_DISCRIMINATION": p2,
        "EXPERIMENT_IS_PROOF_PREMISE": False,
    }
    (HERE / "stage0_results.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    print(f"P1 amplitude law : {p1['agreement_count']}/{p1['configurations']} "
          f"({p1['agreement_rate']:.0%})  verdict={p1['verdict']}")
    print(f"{'beta':>6} {'gamma':>10} {'A(53)':>12} {'pred':>6} {'obs':>6}  ok")
    for r in p1["rows"]:
        print(f"{r['beta']:>6} {r['gamma']:>10} {r['amplitude_at_53']:>12.6f} "
              f"{str(r['predicted_detected']):>6} {str(r['observed_detected']):>6}  "
              f"{'.' if r['agreement'] else 'X'}")

    print(f"\n[POST-HOC, not a passed test] max A among undetected = "
          f"{p1post['max_amplitude_among_undetected']:.6f} < min A among detected = "
          f"{p1post['min_amplitude_among_detected']:.6f} : "
          f"separable={p1post['single_threshold_separates_all_25']}")

    print(f"\nP2 line specificity ({p2['pairs_analysed']} matched pairs)  "
          f"verdict={p2['verdict']}")
    print(f"{'|b-1/2|':>8} {'OFF_first':>10} {'SAME':>6} {'ON_first':>9} {'n':>4} {'LSD':>7}")
    for t in p2["table"]:
        print(f"{t['distance']:>8} {t['off_earlier']:>10} {t['same']:>6} "
              f"{t['on_earlier']:>9} {t['n']:>4} {t['LSD']:>7.3f}")
    print(f"\nLSD = 0 up to |b-1/2| = "
          f"{p2['largest_distance_with_zero_discrimination']}")
    print(f"ON control ever breaks earlier: {p2['on_control_ever_earlier']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
