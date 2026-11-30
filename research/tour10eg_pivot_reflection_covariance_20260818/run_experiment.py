#!/usr/bin/env python3
"""Repository-only controls for the Tour 10EG pivot/reflection audit."""

from __future__ import annotations

import cmath
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
HEIGHTS_PATH = ROOT / "research/tour10q_li_coefficient_audit_20260806/zeta_zeros_100_dps40.json"
OUTPUT_PATH = Path(__file__).with_name("results.json")

PRIMES = (5, 7, 11)
SIGMA = (-1, 1, -1)
TRANSITIONS = ("tau51", "tau15")
TERMINAL_BASE = 11.0 / 5.0
LOCAL_DEFECT_BASE = {2: 7.0 / 25.0, 3: 11.0 / 49.0}


def tower_character(base: float, beta: float, gamma: float) -> complex:
    return cmath.exp(-complex(beta - 0.5, gamma) * math.log(base))


def prime_weight(s: complex, prime: int) -> complex:
    return math.log(prime) * cmath.exp(-s * math.log(prime))


def state(beta: float, gamma: float) -> dict[str, object]:
    reflected_beta = 1.0 - beta
    d = beta - 0.5
    incoming = TERMINAL_BASE ** (-d)
    outgoing = TERMINAL_BASE ** d
    reflected_incoming = TERMINAL_BASE ** d
    reflected_outgoing = TERMINAL_BASE ** (-d)

    q7 = tower_character(7.0, beta, gamma)
    defect2 = tower_character(LOCAL_DEFECT_BASE[2], beta, gamma)
    defect3 = tower_character(LOCAL_DEFECT_BASE[3], beta, gamma)
    reflected_defect2 = tower_character(LOCAL_DEFECT_BASE[2], reflected_beta, gamma)

    translated_s = -complex(d, gamma)
    incoming_residual = prime_weight(translated_s, PRIMES[0])
    outgoing_residual = defect3 * prime_weight(0j, PRIMES[1])

    path_a = (outgoing, incoming)
    path_b = (reflected_incoming, reflected_outgoing)
    return {
        "rho": {"beta": beta, "gamma": gamma, "defect": d},
        "reflection": {"beta": reflected_beta, "gamma": gamma, "defect": -d},
        "pivot": {
            "primes": list(PRIMES),
            "sigma": list(SIGMA),
            "transitions": list(TRANSITIONS),
            "incoming_edge_index": 2,
            "outgoing_edge_index": 3,
            "pivot_prime_index": 3,
            "pivot_prime": 7,
        },
        "central_factor_normalized_by_source": {
            "value": [q7.real, q7.imag],
            "norm": abs(q7),
            "source_norm_included": False,
        },
        "local_edge": {
            "defect_index_2": [defect2.real, defect2.imag],
            "defect_index_3": [defect3.real, defect3.imag],
            "incoming_residual_index_2": [incoming_residual.real, incoming_residual.imag],
            "outgoing_residual_index_3": [outgoing_residual.real, outgoing_residual.imag],
            "reflected_defect_index_2": [reflected_defect2.real, reflected_defect2.imag],
            "residual_zero_blind_error": abs(defect2 - reflected_defect2),
        },
        "labelled_theta_contributions": {
            "deltaLEFT": None,
            "deltaRIGHT": None,
            "deltaREST": None,
            "reason": "No theorem identifies the Abel-Mobius real outputs with local carrier edge terms.",
        },
        "terminal_operator": {
            "incoming_01": incoming,
            "outgoing_10": outgoing,
            "product": incoming * outgoing,
            "oriented_gap": abs(incoming - outgoing),
        },
        "paths": {
            "path_a_grammar_reversal": list(path_a),
            "path_b_zero_reflection": list(path_b),
            "max_abs_difference": max(abs(a - b) for a, b in zip(path_a, path_b)),
            "scope": "generic terminal radial matrix only; not a P3-to-carrier provenance cell",
        },
    }


def main() -> None:
    heights_raw = json.loads(HEIGHTS_PATH.read_text(encoding="utf-8"))
    heights = [float(x) for x in heights_raw]
    synthetic = [
        state(0.6, 14.0),
        state(0.4, 14.0),
        state(0.7, 21.0),
        state(0.3, 21.0),
    ]
    height_controls = [state(0.5, gamma) for gamma in heights]

    result = {
        "head_input_policy": "repository-only",
        "canonical_block": {
            "primes": list(PRIMES),
            "sigma": list(SIGMA),
            "transitions": list(TRANSITIONS),
            "shared_central_prime": 7,
            "edge_indices_preserved": [2, 3],
        },
        "synthetic_offline_states": synthetic,
        "countermodel_summary": {
            "count": len(synthetic),
            "terminal_path_covariance_max_error": max(
                row["paths"]["max_abs_difference"] for row in synthetic
            ),
            "terminal_product_max_error": max(
                abs(row["terminal_operator"]["product"] - 1.0) for row in synthetic
            ),
            "oriented_fidelity_holds_count": sum(
                row["terminal_operator"]["oriented_gap"] < 1e-14 for row in synthetic
            ),
            "residual_zero_blind_holds_count": sum(
                row["local_edge"]["residual_zero_blind_error"] < 1e-14 for row in synthetic
            ),
            "classification": {
                "path_covariance": "GENERIC_IDENTITY",
                "terminal_oriented_equality": "TARGET_STRENGTH_CONDITION",
                "residual_zero_blindness": "TARGET_STRENGTH_CONDITION",
                "p3_to_carrier": "MISSING_THEOREM",
            },
        },
        "known_height_control": {
            "source": str(HEIGHTS_PATH.relative_to(ROOT)),
            "count": len(height_controls),
            "first": heights[0],
            "last": heights[-1],
            "critical_terminal_path_covariance_max_error": max(
                row["paths"]["max_abs_difference"] for row in height_controls
            ),
            "critical_terminal_oriented_gap_max": max(
                row["terminal_operator"]["oriented_gap"] for row in height_controls
            ),
        },
        "pivot_relation": {
            "terminal_radial_projection": "INVOLUTIVE_AND_COVARIANT_GENERIC_IDENTITY",
            "full_pivot_provenance_cell": "UNKNOWN_MISSING_LEFT_RIGHT_TO_CARRIER_BRIDGE",
            "linear_claimed": False,
            "affine_claimed": False,
            "multiplicative_claimed": False,
        },
        "dynamic_plan_b_used": False,
    }
    OUTPUT_PATH.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
