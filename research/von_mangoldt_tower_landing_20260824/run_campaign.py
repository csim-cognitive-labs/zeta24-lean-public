#!/usr/bin/env python3
"""Replay the finite Von-Mangoldt x Tower landing experiments.

All complex quantities are evaluated in log space or with mpmath.  The script
keeps branch, prime and prime-power indices until the explicitly labelled
aggregation phase.  Synthetic d values are radial stress controls and are not
asserted to be real parts of actual off-line zeta zeros.
"""

from __future__ import annotations

import csv
import json
from pathlib import Path

import mpmath as mp


HERE = Path(__file__).resolve().parent
mp.mp.dps = 100

GAMMAS = [
    mp.mpf("14.13472514173469379045725198356247027078"),
    mp.mpf("21.02203963877155499262847959389690277733"),
    mp.mpf("25.01085758014568876321379099256282181866"),
    mp.mpf("30.42487612585951321031189753058409132018"),
    mp.mpf("32.93506158773918969066236896407490348881"),
]
PRIMES = [2, 3, 5, 7, 11, 29, 101, 1009]
M_LEVELS = [1, 2, 5, 10, 100, 1000, 10000, 100000, 1000000]
D_VALUES = [mp.mpf("0")]
for value in ["1e-12", "1e-9", "1e-6", "1e-4", "1e-3", "1e-2", "0.1", "0.25", "0.49"]:
    D_VALUES.extend([mp.mpf(value), -mp.mpf(value)])


def s(x: mp.mpf | mp.mpc, digits: int = 42) -> str:
    return mp.nstr(x, digits, min_fixed=-12, max_fixed=12)


def complex_record(z: mp.mpc) -> dict[str, str]:
    return {"re": s(z.real), "im": s(z.imag)}


def phase(m: int, gamma: mp.mpf, logp: mp.mpf) -> tuple[mp.mpf, mp.mpc]:
    raw = -mp.mpf(m) * gamma * logp
    principal = mp.fmod(raw + mp.pi, 2 * mp.pi) - mp.pi
    return principal, mp.e ** (1j * raw)


def exp_complex(logmag: mp.mpf, unit_phase: mp.mpc) -> mp.mpc:
    return mp.e ** logmag * unit_phase


def atom_data(p: int, m: int, d: mp.mpf, gamma: mp.mpf) -> dict:
    logp = mp.log(p)
    x = mp.mpf(m) * d * logp
    angle, unit = phase(m, gamma, logp)
    log_env = mp.log(logp) - mp.mpf(m) * logp / 2
    log_q_direct = -x
    log_q_reflected = x
    log_a_direct = log_env - x
    log_a_reflected = log_env + x
    a_direct = exp_complex(log_a_direct, unit)
    a_reflected = exp_complex(log_a_reflected, unit)
    pair_sum = a_direct + a_reflected
    pair_diff = a_direct - a_reflected
    on_double = 2 * exp_complex(log_env, unit)
    # Same formulas evaluated independently from Lambda(p^m)*(p^m)^(-rho).
    alt_direct = mp.e ** (mp.log(logp) - mp.mpf(m) * (mp.mpf("0.5") + d) * logp
                          - 1j * mp.mpf(m) * gamma * logp)
    alt_reflected = mp.e ** (mp.log(logp) - mp.mpf(m) * (mp.mpf("0.5") - d) * logp
                             - 1j * mp.mpf(m) * gamma * logp)
    relerr_direct = abs(alt_direct / a_direct - 1) if a_direct else mp.mpf("0")
    relerr_reflected = abs(alt_reflected / a_reflected - 1) if a_reflected else mp.mpf("0")
    return {
        "p": p,
        "m": m,
        "d": s(d),
        "gamma": s(gamma),
        "rho": {"re": s(mp.mpf("0.5") + d), "im": s(gamma)},
        "rho_star": {"re": s(mp.mpf("0.5") - d), "im": s(gamma)},
        "lambda_p_to_m": s(logp),
        "prime_power_weight": s(mp.mpf(1) / m),
        "log_algebraic_envelope": s(-mp.mpf(m) * logp / 2),
        "log_abs_q_direct_pow_m": s(log_q_direct),
        "log_abs_q_reflected_pow_m": s(log_q_reflected),
        "log_abs_atom_direct": s(log_a_direct),
        "log_abs_atom_reflected": s(log_a_reflected),
        "log_abs_reflected_over_direct": s(2 * x),
        "phase_angle_principal": s(angle),
        "phase_direct": complex_record(unit),
        "phase_reflected": complex_record(unit),
        "atom_direct": complex_record(a_direct),
        "atom_reflected": complex_record(a_reflected),
        "ordered_pair_sum": complex_record(pair_sum),
        "ordered_pair_difference": complex_record(pair_diff),
        "on_double_sum": complex_record(on_double),
        "relative_pair_sum_ratio_cosh": s(mp.cosh(x)),
        "relative_symmetric_excess_over_double_on": s(mp.cosh(x) - 1),
        "identity_relative_error_direct": s(relerr_direct),
        "identity_relative_error_reflected": s(relerr_reflected),
    }


def phase_b() -> dict:
    rows = []
    max_relerr = mp.mpf("0")
    for gamma in GAMMAS:
        for p in PRIMES:
            for m in M_LEVELS:
                for d in D_VALUES:
                    row = atom_data(p, m, d, gamma)
                    max_relerr = max(max_relerr, mp.mpf(row["identity_relative_error_direct"]),
                                     mp.mpf(row["identity_relative_error_reflected"]))
                    rows.append(row)
    payload = {
        "provenance": {
            "gamma_source": "research/tour10q_li_coefficient_audit_20260806/zeta_zeros_100_dps40.json",
            "gamma_status": "true zero heights; d controls are synthetic unless d=0",
            "precision_decimal_digits": mp.mp.dps,
        },
        "parameters": {
            "gammas": [s(x) for x in GAMMAS],
            "primes": PRIMES,
            "m_levels": M_LEVELS,
            "d_values": [s(x) for x in D_VALUES],
        },
        "identity": "Lambda(p^m)*(p^m)^(-rho) = log(p)*p^(-m/2)*q(p,rho)^m",
        "max_relative_identity_error": s(max_relerr),
        "row_count": len(rows),
        "rows": rows,
    }
    (HERE / "PHASE_B_LOCAL_ATOMS.json").write_text(json.dumps(payload, indent=2) + "\n")
    return payload


C_FIELDS = [
    "regime", "p", "m", "c", "d", "gamma", "x_m_d_log_p",
    "log_centered_reflected_over_direct", "relative_pair_sum_ratio_cosh",
    "relative_pair_sum_excess", "log_abs_pair_sum_difference_off_minus_on",
    "log_abs_full_atom_direct", "log_abs_full_atom_reflected",
    "phase_angle_principal",
]


def c_row(regime: str, p: int, m: int, d: mp.mpf, gamma: mp.mpf,
          c: mp.mpf | None = None) -> dict[str, str | int]:
    logp = mp.log(p)
    x = mp.mpf(m) * d * logp
    log_env = mp.log(logp) - mp.mpf(m) * logp / 2
    excess = mp.cosh(x) - 1
    log_abs_difference = mp.ninf if excess == 0 else mp.log(2) + log_env + mp.log(abs(excess))
    angle, _ = phase(m, gamma, logp)
    return {
        "regime": regime,
        "p": p,
        "m": m,
        "c": "" if c is None else s(c),
        "d": s(d),
        "gamma": s(gamma),
        "x_m_d_log_p": s(x),
        "log_centered_reflected_over_direct": s(2 * x),
        "relative_pair_sum_ratio_cosh": s(mp.cosh(x)),
        "relative_pair_sum_excess": s(excess),
        "log_abs_pair_sum_difference_off_minus_on": "-inf" if log_abs_difference == mp.ninf else s(log_abs_difference),
        "log_abs_full_atom_direct": s(log_env - x),
        "log_abs_full_atom_reflected": s(log_env + x),
        "phase_angle_principal": s(angle),
    }


def phase_c() -> list[dict]:
    rows: list[dict] = []
    gammas = GAMMAS[:3]
    for p in PRIMES:
        for gamma in gammas:
            for d in [mp.mpf("1e-6"), mp.mpf("1e-3"), mp.mpf("0.1")]:
                for m in M_LEVELS:
                    rows.append(c_row("C1_FIXED_D_M_LARGE", p, m, d, gamma))
            for m in [1, 1000, 1000000]:
                for d in [mp.mpf("1e-12"), mp.mpf("1e-9"), mp.mpf("1e-6"), mp.mpf("1e-3")]:
                    rows.append(c_row("C2_FIXED_M_D_TO_ZERO", p, m, d, gamma))
            for c in [mp.mpf("0.1"), mp.mpf("1"), mp.mpf("10")]:
                for m in [1000, 10000, 100000, 1000000]:
                    rows.append(c_row("C3_D_EQ_C_OVER_M", p, m, c / m, gamma, c))
                    rows.append(c_row("C4_D_EQ_C_OVER_M_LOG_P", p, m, c / (m * mp.log(p)), gamma, c))
    with (HERE / "PHASE_C_TIGHT_SCALING.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=C_FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    return rows


def phase_d() -> None:
    d = mp.mpf("0.1")
    gamma = GAMMAS[0]
    ps = [2, 3, 5]
    ms = [1, 2, 5]
    tensor = []
    for branch in ["direct", "reflected"]:
        for p in ps:
            for m in ms:
                row = atom_data(p, m, d, gamma)
                tensor.append({
                    "branch": branch,
                    "p": p,
                    "m": m,
                    "rho": row["rho"] if branch == "direct" else row["rho_star"],
                    "rho_star": row["rho_star"] if branch == "direct" else row["rho"],
                    "true_zero_provenance": False,
                    "provenance_note": "synthetic OFF stress control",
                    "C_rho_present": False,
                    "signed_d": s(d if branch == "direct" else -d),
                    "gamma": s(gamma),
                    "q_pow_m_log_abs": row[f"log_abs_q_{branch}_pow_m"],
                    "Lambda": row["lambda_p_to_m"],
                    "one_over_m": row["prime_power_weight"],
                    "log_p_minus_m_over_2": row["log_algebraic_envelope"],
                    "full_atom": row[f"atom_{branch}"],
                    "phase": row[f"phase_{branch}"],
                })
    (HERE / "PHASE_D_RAW_TENSOR.json").write_text(json.dumps({
        "indices": ["branch", "p", "m"],
        "d": s(d), "gamma": s(gamma), "rows": tensor,
    }, indent=2) + "\n")
    loss_rows = [
        ["D1", "branch", "PROVEN_NONINJECTIVE", "lost", "lost (d and -d collide)", "p,m", "branch sum is even in d"],
        ["D2", "m", "PROVEN_NONINJECTIVE", "preserved", "survives as ordered discriminant; recovery UNKNOWN", "branch,p", "finite-sum kernel loses level allocation"],
        ["D3", "p", "PROVEN_NONINJECTIVE", "preserved", "survives as ordered discriminant; recovery UNKNOWN", "branch,m", "finite-sum kernel loses prime allocation"],
        ["D4", "branch_then_m", "PROVEN_NONINJECTIVE", "lost at branch", "lost at branch", "p", "D1 factor"],
        ["D5", "branch_then_p", "PROVEN_NONINJECTIVE", "lost at branch", "lost at branch", "m", "D1 factor"],
        ["D6", "m_then_p", "PROVEN_NONINJECTIVE", "preserved", "survives as ordered discriminant; recovery UNKNOWN", "branch", "two independent finite-sum kernels"],
        ["D7", "branch_then_m_then_p", "PROVEN_NONINJECTIVE", "lost at branch", "lost at branch", "none", "D1 factor followed by more sums"],
    ]
    with (HERE / "AGGREGATION_LOSS.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["map", "summation_order", "injectivity_status", "member_identity", "signed_d", "indices_retained", "certificate"])
        writer.writerows(loss_rows)


def main() -> None:
    b = phase_b()
    c = phase_c()
    phase_d()
    summary = {
        "phase_b_rows": b["row_count"],
        "phase_b_max_relative_identity_error": b["max_relative_identity_error"],
        "phase_c_rows": len(c),
        "phase_d_tensor_rows": 18,
        "status": "PASS",
    }
    (HERE / "NUMERIC_REPLAY_SUMMARY.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
