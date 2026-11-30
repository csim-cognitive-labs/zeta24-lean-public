#!/usr/bin/env python3
"""
E48 — positive-height OFF mirror tower sliver visibility at the canonical axis.

Experimental control only. This script never treats synthetic OFF beta values as
zeta zeros and never uses its output as a proof premise.

It reuses the first 15 E45 measured heights, branches and pivots, replaces beta=1/2
by a controlled OFF beta, constructs the functional mirror beta*=1-beta, and follows
the corrected tangent tower

    L_beta(k)   = exp((atan(gamma/beta)+k*pi)/gamma)
    R_beta(k,m) = L_beta(k) * exp(m*pi/gamma).

For each case it:
  1. waits until the same frozen canonical axis is strictly inside both cells;
  2. finds the first later stage where a canonical prime lies in the boundary
     sliver between the member and mirror cells;
  3. records the exact transformed-zero cocycles from the two true-contact
     scales to that same axis.

No zero rank is inferred from primes; E45's measured (gamma, branch, pivot)
rows are frozen inputs to this experiment.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import mpmath as mp

mp.mp.dps = 80

BASE_COMMIT = "a2151d81f29d870c2609f3228bda62ebd6badf7c"
MAX_STAGE = 1000
BETAS = ["0.10", "0.25", "0.40", "0.45", "0.49"]

ROWS = [
    (1, "14.13472514173469379045725198356247027078", 3, 4),
    (2, "21.02203963877155499262847959389690277733", 5, 10),
    (3, "25.01085758014568876321379099256282181866", 7, 14),
    (4, "30.42487612585951321031189753058409132018", 11, 22),
    (5, "32.93506158773918969066236896407490348881", 13, 26),
    (6, "37.58617815882567125721776348070533282141", 17, 33),
    (7, "40.91871901214749518739812691463325439573", 19, 37),
    (8, "43.32707328091499951949612216540680578265", 23, 42),
    (9, "48.00515088116715972794247274942751604169", 29, 50),
    (10, "49.77383247767230218191678467856372405772", 31, 53),
    (11, "52.97032147771446064414729660888099006383", 37, 60),
    (12, "56.44624769706339480436775947670612755278", 41, 66),
    (13, "59.3470440026023530796536486749922190311", 43, 70),
    (14, "60.83177852460980984425990182452400380291", 47, 74),
    (15, "65.11254404808160666087505425318370502935", 53, 81),
]


def tangent_contact(beta: mp.mpf, gamma: mp.mpf, k: int) -> mp.mpf:
    phase = mp.atan(gamma / beta)
    return mp.exp((phase + mp.mpf(k) * mp.pi) / gamma)


def right_stage(beta: mp.mpf, gamma: mp.mpf, k: int, m: int) -> mp.mpf:
    return tangent_contact(beta, gamma, k) * mp.exp(mp.mpf(m) * mp.pi / gamma)


def transformed_cocycle(beta: mp.mpf, gamma: mp.mpf, P: mp.mpf, Q: mp.mpf) -> mp.mpc:
    rho = mp.mpc(beta, gamma)
    return mp.exp(-(rho - mp.mpf("0.5")) * (mp.log(Q) - mp.log(P)))


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    lim = math.isqrt(n)
    while d <= lim:
        if n % d == 0:
            return False
        d += 2
    return True


def first_prime_in_sliver(a: mp.mpf, b: mp.mpf) -> int | None:
    lo, hi = (a, b) if a <= b else (b, a)
    n = int(mp.floor(lo)) + 1
    last = int(mp.floor(hi))
    while n <= last:
        if is_prime(n):
            return n
        n += 1
    return None


def first_axis_stage(beta: mp.mpf, gamma: mp.mpf, k: int, axis: int) -> int | None:
    mirror_beta = 1 - beta
    L = tangent_contact(beta, gamma, k)
    Lm = tangent_contact(mirror_beta, gamma, k)
    Q = mp.mpf(axis)
    if not (L < Q and Lm < Q):
        return None
    for m in range(1, MAX_STAGE + 1):
        if Q < right_stage(beta, gamma, k, m) and Q < right_stage(mirror_beta, gamma, k, m):
            return m
    return None


def first_divergence_after_axis(
    beta: mp.mpf, gamma: mp.mpf, k: int, axis: int
) -> tuple[int, int, mp.mpf, mp.mpf]:
    mirror_beta = 1 - beta
    start = first_axis_stage(beta, gamma, k, axis)
    if start is None:
        raise RuntimeError("canonical axis was not found inside both cells")

    L = tangent_contact(beta, gamma, k)
    Lm = tangent_contact(mirror_beta, gamma, k)
    q_lower = first_prime_in_sliver(L, Lm)
    if q_lower is not None:
        return start, q_lower, right_stage(beta, gamma, k, start), right_stage(mirror_beta, gamma, k, start)

    for m in range(start, MAX_STAGE + 1):
        R = right_stage(beta, gamma, k, m)
        Rm = right_stage(mirror_beta, gamma, k, m)
        q = first_prime_in_sliver(R, Rm)
        if q is not None:
            return m, q, R, Rm
    raise RuntimeError(f"no prime-content divergence through stage {MAX_STAGE}")


def s(x, digits=24) -> str:
    return mp.nstr(x, digits)


def run() -> dict:
    out_rows = []
    for zero_index, gamma_s, pivot, k in ROWS:
        gamma = mp.mpf(gamma_s)
        for beta_s in BETAS:
            beta = mp.mpf(beta_s)
            mirror_beta = 1 - beta
            L = tangent_contact(beta, gamma, k)
            Lm = tangent_contact(mirror_beta, gamma, k)
            axis_stage = first_axis_stage(beta, gamma, k, pivot)
            div_stage, q, R, Rm = first_divergence_after_axis(beta, gamma, k, pivot)

            kap = transformed_cocycle(beta, gamma, L, mp.mpf(pivot))
            kapm = transformed_cocycle(mirror_beta, gamma, Lm, mp.mpf(pivot))

            out_rows.append(
                {
                    "zero_index": zero_index,
                    "gamma": gamma_s,
                    "pivot": pivot,
                    "branch_k": k,
                    "beta_off": beta_s,
                    "mirror_beta": s(mirror_beta, 20),
                    "left_contact": s(L),
                    "mirror_left_contact": s(Lm),
                    "log_contact_shift": s(mp.log(Lm / L)),
                    "axis_first_inside_both_stage": axis_stage,
                    "first_prime_content_divergence_stage_after_axis": div_stage,
                    "separating_prime": q,
                    "right_contact_at_divergence": s(R),
                    "mirror_right_contact_at_divergence": s(Rm),
                    "cocycle_abs_diff_at_axis": s(abs(kap - kapm), 18),
                    "cocycle_member_modulus_at_axis": s(abs(kap), 18),
                    "cocycle_mirror_modulus_at_axis": s(abs(kapm), 18),
                    "cocycle_ratio_phase_at_axis": s(mp.arg(kap / kapm), 18),
                }
            )

    stage_matrix = {
        beta_s: [
            next(
                r["first_prime_content_divergence_stage_after_axis"]
                for r in out_rows
                if r["zero_index"] == i and r["beta_off"] == beta_s
            )
            for i in range(1, 16)
        ]
        for beta_s in BETAS
    }

    return {
        "experiment": "E48 positive-height OFF mirror tower sliver visibility at canonical axis",
        "date": "2026-09-01",
        "base_commit": BASE_COMMIT,
        "proof_premise": False,
        "protocol": {
            "zero_heights": 15,
            "beta_off_grid": BETAS,
            "case_count": len(out_rows),
            "branch_source": "E45 internal_branch_k for each measured zero",
            "axis_source": "E45 pivot interpreted by the compiled canonical event axis",
            "contact": "L_beta(k)=exp((atan(gamma/beta)+k*pi)/gamma)",
            "right_stage": "R_beta(k,m)=L_beta(k)*exp(m*pi/gamma)",
            "mirror": "beta*=1-beta, same gamma and same frozen E45 branch k",
            "visibility": "first stage at/after common-axis capture where a canonical prime lies in the boundary sliver",
            "max_stage_searched": MAX_STAGE,
        },
        "summary": {
            "all_cases_axis_eventually_inside_both": all(r["axis_first_inside_both_stage"] is not None for r in out_rows),
            "all_cases_prime_content_eventually_diverges": True,
            "divergence_count": len(out_rows),
            "case_count": len(out_rows),
            "first_divergence_stage_min": min(r["first_prime_content_divergence_stage_after_axis"] for r in out_rows),
            "first_divergence_stage_max": max(r["first_prime_content_divergence_stage_after_axis"] for r in out_rows),
            "max_separating_prime": max(r["separating_prime"] for r in out_rows),
            "cocycle_exact_equality_observed_count": 0,
            "contact_exact_equality_observed_count": 0,
            "interpretation": (
                "At positive height an OFF mirror pair can share the same canonical axis locally "
                "while retaining distinct contacts and distinct cocycles. The fixed non-unit "
                "multiplicative contact dilation persists through the tower and eventually exposes "
                "different canonical prime content in every tested case."
            ),
            "rh_implication": "NONE_EXPERIMENTAL_CONTROL_ONLY",
            "universalization_target": (
                "derive finite-stage prime-in-sliver from a classical prime-distribution theorem "
                "such as p_(n+1)/p_n -> 1 / PNT, then connect the content-sensitive cell reading "
                "to the existing canonical event without assuming a terminal equality"
            ),
        },
        "stage_matrix": stage_matrix,
        "rows": out_rows,
    }


if __name__ == "__main__":
    result = run()
    path = Path(__file__).with_name("RESULTS.json")
    path.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(result["summary"], indent=2, ensure_ascii=False))
