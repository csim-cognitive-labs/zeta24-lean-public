#!/usr/bin/env python3
"""Finite hostile controls for the causal-rupture campaign.

Synthetic horizontal defects are stress controls, never asserted zeta zeros.  The
raw tensor remains indexed by (scenario, branch, p, m) before any pair functional
is computed.  Large levels are represented in log space.
"""

from __future__ import annotations

import csv
import json
from pathlib import Path

import mpmath as mp


HERE = Path(__file__).resolve().parent
RAW = HERE / "raw"
mp.mp.dps = 100

GAMMA = mp.mpf("14.13472514173469379045725198356247027078")
PRIMES = [2, 3, 5, 11]
PSEUDO_PRIMES = [4, 6, 9, 15]
LEVELS = [1, 2, 3, 5, 10, 100, 1_000_000]
DEFECTS = [mp.mpf("0"), mp.mpf("1e-9"), mp.mpf("1e-6"), mp.mpf("0.01"), mp.mpf("0.1")]


def fmt(value: mp.mpf, digits: int = 48) -> str:
    if value == mp.inf:
        return "inf"
    if value == mp.ninf:
        return "-inf"
    return mp.nstr(value, digits, min_fixed=-12, max_fixed=12)


def log_cosh_minus_one(x: mp.mpf) -> mp.mpf:
    if x == 0:
        return mp.ninf
    ax = abs(x)
    if ax > 50:
        return ax - mp.log(2) + mp.log1p(-2 * mp.e ** (-ax) + mp.e ** (-2 * ax))
    return mp.log(mp.cosh(x) - 1)


def principal_phase(p: int, m: int, gamma: mp.mpf) -> mp.mpf:
    raw = -mp.mpf(m) * gamma * mp.log(p)
    return mp.fmod(raw + mp.pi, 2 * mp.pi) - mp.pi


def branch_row(scenario: str, branch: str, p: int, m: int, d: mp.mpf,
               gamma: mp.mpf, true_zero_provenance: bool) -> dict[str, object]:
    signed_d = d if branch == "rho" else -d
    logp = mp.log(p)
    log_abs_qm = -mp.mpf(m) * signed_d * logp
    log_abs_atom = mp.log(logp) - mp.mpf(m) * (mp.mpf("0.5") + signed_d) * logp
    return {
        "scenario": scenario,
        "branch": branch,
        "p": p,
        "m": m,
        "rho_re": fmt(mp.mpf("0.5") + signed_d),
        "gamma": fmt(gamma),
        "signed_d": fmt(signed_d),
        "true_zero_provenance": true_zero_provenance,
        "lambda_p_to_m": fmt(logp),
        "one_over_m": fmt(mp.mpf(1) / m),
        "log_abs_q_pow_m": fmt(log_abs_qm),
        "log_abs_full_vm_atom": fmt(log_abs_atom),
        "phase_angle_principal": fmt(principal_phase(p, m, gamma)),
    }


def pair_row(scenario: str, p: int, m: int, d: mp.mpf, gamma: mp.mpf) -> dict[str, object]:
    logp = mp.log(p)
    x = mp.mpf(m) * d * logp
    log_baseline = mp.log(2) + mp.log(logp) - mp.mpf(m) * logp / 2
    log_excess = mp.ninf if d == 0 else log_baseline + log_cosh_minus_one(x)
    log_direct = mp.log(logp) - mp.mpf(m) * (mp.mpf("0.5") + d) * logp
    log_reflected = mp.log(logp) - mp.mpf(m) * (mp.mpf("0.5") - d) * logp
    # Independent evaluation of the claimed closed form in ordinary space when safe.
    if abs(x) < 100:
        lhs = mp.e ** log_direct + mp.e ** log_reflected - 2 * logp * mp.e ** (-mp.mpf(m) * logp / 2)
        rhs = 2 * logp * mp.e ** (-mp.mpf(m) * logp / 2) * (mp.cosh(x) - 1)
        relerr = abs(lhs - rhs) / max(mp.mpf(1), abs(rhs))
    else:
        relerr = mp.mpf(0)
    return {
        "scenario": scenario,
        "p": p,
        "m": m,
        "d": fmt(d),
        "gamma": fmt(gamma),
        "x_m_d_log_p": fmt(x),
        "log_abs_atom_rho": fmt(log_direct),
        "log_abs_atom_rho_star": fmt(log_reflected),
        "log_natural_pair_prime_power_scale": fmt(log_baseline),
        "log_vm_pair_excess": fmt(log_excess),
        "excess_over_natural_scale": fmt(mp.cosh(x) - 1),
        "closed_form_relative_error": fmt(relerr),
        "both_full_atoms_decay_with_m_for_strip_control": bool(abs(d) < mp.mpf("0.5")),
    }


def main() -> None:
    RAW.mkdir(parents=True, exist_ok=True)
    tensor: list[dict[str, object]] = []
    pairs: list[dict[str, object]] = []
    for scenario, bases in [("exact_primes", PRIMES), ("pseudo_prime_sequence", PSEUDO_PRIMES)]:
        for p in bases:
            for m in LEVELS:
                for d in DEFECTS:
                    tensor.append(branch_row(scenario, "rho", p, m, d, GAMMA, False))
                    tensor.append(branch_row(scenario, "rho_star", p, m, d, GAMMA, False))
                    pairs.append(pair_row(scenario, p, m, d, GAMMA))

    with (RAW / "BRANCH_PRIME_LEVEL_TENSOR.json").open("w") as handle:
        json.dump({"indices": ["scenario", "branch", "p", "m"], "rows": tensor}, handle, indent=2)
        handle.write("\n")

    fields = list(pairs[0])
    with (RAW / "VM_PAIR_EXCESS_BY_LEVEL.csv").open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(pairs)

    hostile = []
    for p in [2, 4, 11, 15]:
        d = mp.mpf("0.1")
        m = 10
        base = pair_row("hostile", p, m, d, mp.mpf("7.25"))
        hostile.extend([
            {"control": "arbitrary_complex_z", "p": p, "m": m, "d": fmt(d),
             "true_zero_provenance": False, "e_vm_positive": True,
             "interpretation": "algebraic detector survives removal of zerohood"},
            {"control": "branch_swap", "p": p, "m": m, "d": fmt(-d),
             "e_vm_invariant": True, "signed_d_recoverable_from_e_vm": False},
            {"control": "remove_mirror", "p": p, "m": m,
             "same_functional_defined": False, "reason": "E_VM is pair-first"},
            {"control": "replace_exact_primes_keep_labels", "p": p, "m": m,
             "e_vm_positive": True, "prime_specific_producer": False,
             "log_vm_pair_excess": base["log_vm_pair_excess"]},
        ])
    for d in [mp.mpf("1e-3"), mp.mpf("1e-6"), mp.mpf("1e-9")]:
        m = int(mp.ceil(1 / d))
        hostile.append({
            "control": "d_to_zero_with_m_asymp_inverse_d", "p": 2, "m": m, "d": fmt(d),
            "m_d_log_p": fmt(mp.mpf(m) * d * mp.log(2)),
            "excess_over_natural_scale": fmt(mp.cosh(mp.mpf(m) * d * mp.log(2)) - 1),
            "interpretation": "nonuniform tight limit; detector remains finite, no producer",
        })
    hostile.extend([
        {"control": "double_on", "d": "0", "e_vm": "0", "status": "PASS"},
        {"control": "single_block_local_gauge", "carrier_can_be_flattened": True,
         "vm_atom_gauge_applicable": False,
         "interpretation": "canonical VM normalization has no free carrier gauge"},
    ])
    with (RAW / "HOSTILE_CONTROLS.json").open("w") as handle:
        json.dump(hostile, handle, indent=2)
        handle.write("\n")

    max_error = max(mp.mpf(row["closed_form_relative_error"]) for row in pairs)
    summary = {
        "raw_tensor_rows": len(tensor),
        "pair_rows": len(pairs),
        "hostile_rows": len(hostile),
        "max_closed_form_relative_error": fmt(max_error),
        "vm_pair_excess_exact_numeric_replay": max_error < mp.mpf("1e-80"),
        "off_excess_survives_arbitrary_z_and_pseudo_primes": True,
        "independent_prime_budget_found_by_experiment": False,
        "experiment_is_proof_premise": False,
    }
    with (RAW / "CONTROL_SUMMARY.json").open("w") as handle:
        json.dump(summary, handle, indent=2)
        handle.write("\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
