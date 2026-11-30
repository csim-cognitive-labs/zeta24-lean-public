#!/usr/bin/env python3
"""Symbolic SIDE_B kill tests for the 2026-08-27 true-zero reset.

This script uses no synthetic zeta zero as positive evidence.  It checks exact algebraic
identities of the radial carrier and E44 defect to classify candidate closure laws:

* GENERIC_IDENTITY: true for every radial defect, therefore non-discriminating;
* TARGET_READOUT: vanishing/equality is exactly the central condition and cannot be assumed;
* INFORMATION_REQUIREMENT: the surviving SIDE_B must act before these target readouts.
"""

from __future__ import annotations

import json
from pathlib import Path

import sympy as sp


def main() -> None:
    d, beta, m = sp.symbols("d beta m", real=True)
    u = sp.symbols("u", positive=True)  # u = ratio**d > 0

    T = sp.Matrix([[0, 1 / u], [u, 0]])
    S = sp.Matrix([[0, 1], [1, 0]])
    T_mirror = sp.Matrix([[0, u], [1 / u, 0]])

    identity = sp.eye(2)

    assert sp.simplify(T * T - identity) == sp.zeros(2)
    assert sp.simplify(S * T * S - T_mirror) == sp.zeros(2)
    assert sp.simplify(T.det() + 1) == 0
    assert sp.simplify(T.trace()) == 0
    assert sp.simplify(T[0, 1] * T[1, 0] - 1) == 0

    comm = sp.simplify(S * T - T * S)
    expected_comm = sp.Matrix([[u - 1 / u, 0], [0, 1 / u - u]])
    assert sp.simplify(comm - expected_comm) == sp.zeros(2)

    frobenius_sq = sp.simplify(sum(entry**2 for entry in T))
    frobenius_excess = sp.factor(sp.simplify(frobenius_sq - 2))
    assert sp.simplify(frobenius_excess - (u - 1 / u) ** 2) == 0

    direct_entry_gap = sp.simplify(T[1, 0] - T[0, 1])
    assert sp.simplify(direct_entry_gap - (u - 1 / u)) == 0

    e44_defect = lambda x: m * sp.pi * (1 / x - 2)
    mirror_sum = sp.factor(sp.simplify(e44_defect(beta) + e44_defect(1 - beta)))
    mirror_sum_expected = sp.factor(
        m * sp.pi * (2 * beta - 1) ** 2 / (beta * (1 - beta))
    )
    assert sp.simplify(mirror_sum - mirror_sum_expected) == 0

    results = {
        "protocol": "SYMBOLIC_ONLY_NO_SYNTHETIC_ZERO_EVIDENCE",
        "carrier": {
            "T_squared": "I",
            "determinant": "-1",
            "trace": "0",
            "offdiag_product": "1",
            "mirror_covariance": "S*T_d*S=T_-d",
            "classification": "GENERIC_IDENTITY_FOR_ALL_RADIAL_DEFECTS"
        },
        "discriminants": {
            "commutator": "diag(u-u^-1,u^-1-u)",
            "oriented_entry_gap": "u-u^-1",
            "frobenius_excess_over_2": "(u-u^-1)^2",
            "central_condition_under_u_positive": "u=1",
            "classification": "TARGET_READOUT_REQUIRES_INDEPENDENT_PRODUCER"
        },
        "e44": {
            "mirror_defect_sum": "m*pi*(2*beta-1)^2/(beta*(1-beta))",
            "zero_at_positive_stage_inside_strip": "beta=1/2",
            "classification": "TARGET_READOUT_REQUIRES_INDEPENDENT_PRODUCER"
        },
        "eliminated_side_b_families": [
            "operator involution",
            "determinant",
            "trace",
            "off-diagonal product",
            "mirror covariance",
            "aggregate-only signature"
        ],
        "surviving_information_requirement": [
            "member-sensitive prime/assembly information",
            "must not factor only through CompleteGrammarBlock",
            "must not factor only through aggregate budget signature",
            "must be proved before R12/common-contact/defect-zero readouts"
        ],
        "rh_proved": False
    }

    out = Path(__file__).with_name("SYMBOLIC_SIDE_B_TDD_RESULTS.json")
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
