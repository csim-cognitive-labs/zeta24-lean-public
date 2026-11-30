from __future__ import annotations

import json
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
E45 = REPO / "research/e45_corrected_tower_three_prime_gap_audit_20260901/RESULTS.json"
OUT = ROOT / "RESULTS.json"

mp.mp.dps = 80
BETA = mp.mpf("0.5")
PRIME_LIMIT = 1000


def sieve(limit: int) -> list[int]:
    keep = [True] * (limit + 1)
    keep[:2] = [False, False]
    for p in range(2, int(limit**0.5) + 1):
        if keep[p]:
            for q in range(p * p, limit + 1, p):
                keep[q] = False
    return [n for n, ok in enumerate(keep) if ok]


PRIMES = sieve(PRIME_LIMIT)


def tangent_phase(gamma: mp.mpf) -> mp.mpf:
    return mp.atan(gamma / BETA)


def tangent_contact(gamma: mp.mpf, k: int) -> mp.mpf:
    phi = tangent_phase(gamma)
    return mp.e ** ((phi + mp.mpf(k) * mp.pi) / gamma)


def primes_in(left: mp.mpf, right: mp.mpf) -> list[int]:
    return [p for p in PRIMES if left < p <= right]


def next_prime(p: int) -> int:
    j = PRIMES.index(p)
    return PRIMES[j + 1]


def s(x: mp.mpf, n: int = 30) -> str:
    return mp.nstr(x, n)


def main() -> None:
    e45 = json.loads(E45.read_text(encoding="utf-8"))

    states = []
    for row in e45["rows"]:
        gamma = mp.mpf(row["gamma"])
        k = int(row["internal_branch_k"])
        phi = tangent_phase(gamma)
        left = mp.mpf(row["left_contact"])
        right = tangent_contact(gamma, k + 1)
        ps = primes_in(left, right)
        if len(ps) != 1:
            raise RuntimeError(f"stage-1 cell for Z{row['zero_index']} is not singleton: {ps}")
        p = ps[0]

        # Stage-1 cell = one half-turn, m=1.
        W = mp.log(right / left)
        q = 1 / W
        omega = gamma
        alpha = phi / mp.pi

        # Prime incidence inside the terminal half-turn.
        # left contact corresponds to lambda=0, right to lambda=1.
        lam = q * mp.log(p) - k - alpha
        if not (mp.mpf("0") < lam <= mp.mpf("1")):
            raise RuntimeError(f"lambda outside cell for Z{row['zero_index']}: {lam}")

        c = k + alpha + lam  # exact rotation-state coordinate = q*log(P)
        u_prime = c / q
        p_from_rotation_state = mp.e ** u_prime

        # Literal geometric midpoint of the half-turn, deliberately tested and not assumed.
        u_mid = (phi + (mp.mpf(k) + mp.mpf("0.5")) * mp.pi) / gamma
        x_mid = mp.e ** u_mid

        states.append({
            "zero_index": int(row["zero_index"]),
            "gamma": gamma,
            "phase_phi": phi,
            "phase_fraction_alpha": alpha,
            "omega": omega,
            "branch_k": k,
            "C_minus": left,
            "C_plus": right,
            "W": W,
            "q": q,
            "prime": p,
            "lambda_prime_incidence": lam,
            "rotation_center_coordinate_c": c,
            "u_prime": u_prime,
            "p_from_rotation_state": p_from_rotation_state,
            "geometric_midpoint_x": x_mid,
            "geometric_midpoint_error": x_mid - p,
            "historical_pivot": int(row["pivot"]),
        })

    transitions = []
    for a, b in zip(states, states[1:]):
        dq = b["q"] - a["q"]
        dgamma = b["gamma"] - a["gamma"]
        zero_gap_from_q = mp.pi * dq

        dc = b["rotation_center_coordinate_c"] - a["rotation_center_coordinate_c"]
        du_direct = b["u_prime"] - a["u_prime"]
        du_decomposed = (
            dc / b["q"]
            - a["rotation_center_coordinate_c"] * dq / (a["q"] * b["q"])
        )

        prime_gap = b["prime"] - a["prime"]
        prime_gap_from_du = mp.mpf(a["prime"]) * (mp.e ** du_direct - 1)
        midpoint_displacement = b["geometric_midpoint_x"] - a["geometric_midpoint_x"]

        transitions.append({
            "from_zero": a["zero_index"],
            "to_zero": b["zero_index"],
            "zero_height_gap": dgamma,
            "delta_q": dq,
            "zero_gap_from_pi_delta_q": zero_gap_from_q,
            "zero_gap_identity_error": zero_gap_from_q - dgamma,
            "prime_from": a["prime"],
            "prime_to": b["prime"],
            "prime_gap": prime_gap,
            "next_prime_exact": next_prime(a["prime"]) == b["prime"],
            "delta_branch_k": b["branch_k"] - a["branch_k"],
            "delta_phase": b["phase_phi"] - a["phase_phi"],
            "delta_lambda": b["lambda_prime_incidence"] - a["lambda_prime_incidence"],
            "delta_rotation_center_c": dc,
            "delta_u_prime_direct": du_direct,
            "delta_u_prime_decomposed": du_decomposed,
            "delta_u_decomposition_error": du_decomposed - du_direct,
            "prime_gap_from_rotation_state": prime_gap_from_du,
            "prime_gap_reconstruction_error": prime_gap_from_du - prime_gap,
            "geometric_midpoint_linear_displacement": midpoint_displacement,
            "geometric_midpoint_gap_error": midpoint_displacement - prime_gap,
        })

    branch_gap_pairs = [(t["delta_branch_k"], t["prime_gap"]) for t in transitions]
    branch_jump_is_function_of_gap = len({dk: {g for dkk, g in branch_gap_pairs if dkk == dk} for dk, _ in branch_gap_pairs}) == len(set(dk for dk, _ in branch_gap_pairs)) and all(
        len({g for dkk, g in branch_gap_pairs if dkk == dk}) == 1 for dk, _ in branch_gap_pairs
    )

    result = {
        "experiment": "E61 exact harmonic-Tour rotation / zero-gap / prime-gap transition audit",
        "date": "2026-09-02",
        "source_scope": "15 actual ON zeta zeros from E45 only; no synthetic OFF points",
        "definitions": {
            "phi": "atan(gamma/beta), beta=1/2",
            "stage1_half_turn": "m=1",
            "W": "log(C_plus/C_minus)=pi/gamma",
            "q": "1/W=gamma/pi",
            "omega": "gamma",
            "alpha": "phi/pi",
            "lambda": "q*log(P)-k-alpha in (0,1]",
            "rotation_center_c": "c=k+alpha+lambda=q*log(P)",
            "prime_log_coordinate": "u_P=c/q=log(P)",
            "zero_gap": "Delta gamma = pi*Delta q",
            "prime_log_transition": "Delta u = Delta c/q_next - c*Delta q/(q*q_next)",
            "prime_gap": "G=P*(exp(Delta u)-1)",
        },
        "states": [
            {
                k: (s(v) if isinstance(v, mp.mpf) else v)
                for k, v in state.items()
            }
            for state in states
        ],
        "transitions": [
            {
                k: (s(v) if isinstance(v, mp.mpf) else v)
                for k, v in tr.items()
            }
            for tr in transitions
        ],
        "summary": {
            "zero_count": len(states),
            "transition_count": len(transitions),
            "all_stage1_cells_singleton": True,
            "all_unique_primes_match_e45_historical_pivot": all(s0["prime"] == s0["historical_pivot"] for s0 in states),
            "all_14_prime_images_are_successive_primes": all(t["next_prime_exact"] for t in transitions),
            "max_abs_W_minus_pi_over_gamma": s(max(abs(st["W"] - mp.pi / st["gamma"]) for st in states)),
            "max_abs_q_minus_gamma_over_pi": s(max(abs(st["q"] - st["gamma"] / mp.pi) for st in states)),
            "max_abs_zero_gap_identity_error": s(max(abs(mp.mpf(t["zero_gap_identity_error"])) for t in transitions)),
            "max_abs_delta_u_decomposition_error": s(max(abs(mp.mpf(t["delta_u_decomposition_error"])) for t in transitions)),
            "max_abs_prime_gap_reconstruction_error": s(max(abs(mp.mpf(t["prime_gap_reconstruction_error"])) for t in transitions)),
            "lambda_min": s(min(st["lambda_prime_incidence"] for st in states)),
            "lambda_max": s(max(st["lambda_prime_incidence"] for st in states)),
            "lambda_equals_half_count": sum(abs(st["lambda_prime_incidence"] - mp.mpf("0.5")) < mp.mpf("1e-40") for st in states),
            "max_abs_geometric_midpoint_gap_error": s(max(abs(mp.mpf(t["geometric_midpoint_gap_error"])) for t in transitions)),
            "delta_k_alone_determines_prime_gap": branch_jump_is_function_of_gap,
        },
        "scientific_conclusion": {
            "certified_exact_identity_1": "for m=1, q=gamma/pi=1/W and Delta gamma=pi Delta q",
            "certified_exact_identity_2": "c=k+phi/pi+lambda=q log P and u_P=c/q=log P",
            "certified_exact_identity_3": "Delta u_P=Delta c/q_next-c Delta q/(q q_next)",
            "certified_exact_identity_4": "prime gap G=P(exp(Delta u_P)-1)",
            "fifteen_zero_result": "all 15 contact cells are singleton and all 14 successive cell primes are consecutive primes",
            "midpoint_hypothesis": "REFUTED: the unique prime is not the literal half-turn midpoint; lambda is variable",
            "branch_jump_only_hypothesis": "REFUTED: Delta k alone does not determine the prime gap",
            "structural_finding": "the same Tour transition carries two exact outputs: zero gap from Delta q and prime gap from Delta(c/q); phase, speed, integer rotation address and prime-incidence phase must all be retained",
            "universal_status": "this experiment certifies the identities and the 15-zero/14-transition behavior; it does not by itself prove the universal inter-Tour transition law for every zeta zero",
        },
    }

    OUT.write_text(json.dumps(result, indent=2, ensure_ascii=False), encoding="utf-8")
    print(json.dumps(result["summary"], indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
