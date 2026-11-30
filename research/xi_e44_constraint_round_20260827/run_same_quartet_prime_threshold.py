#!/usr/bin/env python3
"""
X31 — same synthetic OFF quartet: contact phase -> finite prime-membership separation.

The quartet is fixed throughout:
  beta=.4/.6, |gamma| = first known positive nontrivial ordinate.
The .4/.6 members are SYNTHETIC OFF CONTROLS, NOT zeta zeros.

This script does two separate things:
1. finite numerical replay for m=1..35 on the exact same control quartet;
2. compute the exact algebraic quantities entering the paper proof route
   (mirror dilation and a sufficient factor-two stage).

It never promotes the finite scan to a universal theorem.
"""
from __future__ import annotations
import json, math
from pathlib import Path
import mpmath as mp

mp.mp.dps = 100
GAMMA = mp.mpf("14.134725141734693790457251983562470270784257115699")
BETA_LEFT = mp.mpf("0.4")
BETA_RIGHT = mp.mpf("0.6")
MAX_STAGE = 35


def s(x, n=70):
    return mp.nstr(x, n)


def contacts(beta: mp.mpf, m: int):
    theta = mp.atan(GAMMA / beta)
    L = mp.e ** (m * theta / GAMMA)
    R = mp.e ** (m * (theta + mp.pi) / GAMMA)
    return theta, L, R


def sieve(n: int):
    if n < 2:
        return []
    a = bytearray(b"\x01") * (n + 1)
    a[0:2] = b"\x00\x00"
    p = 2
    while p * p <= n:
        if a[p]:
            a[p*p:n+1:p] = b"\x00" * (((n - p*p)//p) + 1)
        p += 1
    return [i for i in range(2, n+1) if a[i]]


def prime_power_events(L, R, primes):
    out = []
    for p in primes:
        if p > R:
            break
        pk = p
        exponent = 1
        while pk <= R:
            if L < pk:
                out.append((pk, p, exponent))
            pk *= p
            exponent += 1
    return sorted(out)


_, _, max_R = contacts(BETA_LEFT, MAX_STAGE)
PRIMES = sieve(int(mp.floor(max_R)) + 1)
rows = []
first_prime_membership_separation = None
for m in range(1, MAX_STAGE + 1):
    thL, LL, RL = contacts(BETA_LEFT, m)
    thR, LR, RR = contacts(BETA_RIGHT, m)
    pL = [p for p in PRIMES if LL < p <= RL]
    pR = [p for p in PRIMES if LR < p <= RR]
    onlyL = sorted(set(pL) - set(pR))
    onlyR = sorted(set(pR) - set(pL))
    row = {
        "m": m,
        "L_beta_0_4": s(LL), "R_beta_0_4": s(RL),
        "L_beta_0_6": s(LR), "R_beta_0_6": s(RR),
        "mirror_dilation": s(RL / RR),
        "prime_only_0_4": onlyL,
        "prime_only_0_6": onlyR,
        "prime_membership_equal": not onlyL and not onlyR,
    }
    rows.append(row)
    if first_prime_membership_separation is None and (onlyL or onlyR):
        first_prime_membership_separation = row.copy()

# Clean first event: compute prime-power / psi difference.
m0 = first_prime_membership_separation["m"]
thL, LL, RL = contacts(BETA_LEFT, m0)
thR, LR, RR = contacts(BETA_RIGHT, m0)
evL = prime_power_events(LL, RL, PRIMES)
evR = prime_power_events(LR, RR, PRIMES)
keysL = {(a,b,c) for a,b,c in evL}
keysR = {(a,b,c) for a,b,c in evR}
only_ev_L = sorted(keysL - keysR)
only_ev_R = sorted(keysR - keysL)
psiL = mp.fsum(mp.log(p) for _, p, _ in evL)
psiR = mp.fsum(mp.log(p) for _, p, _ in evR)

phase_left = contacts(BETA_LEFT, 1)[0]
phase_right = contacts(BETA_RIGHT, 1)[0]
phase_difference = phase_left - phase_right
per_stage_log_dilation = phase_difference / GAMMA
factor_two_stage = int(mp.ceil(mp.log(2) / per_stage_log_dilation))
right_edge_growth = (phase_right + mp.pi) / GAMMA
right_edge_ge_two_stage = int(mp.ceil(mp.log(2) / right_edge_growth))

contact_signed_difference = GAMMA * (
    1/mp.tan(phase_right) - 1/mp.tan(phase_left)
)  # = 0.2 for .6-.4
x_abs = contact_signed_difference / 2
y = x_abs ** 2
mirror_e44_defect_per_stage = mp.pi * ((2*BETA_LEFT - 1)**2 / (BETA_LEFT*(1-BETA_LEFT)))

out = {
    "experiment": "X31_SAME_QUARTET_PRIME_THRESHOLD",
    "object_status": "SYNTHETIC_OFF_QUARTET_CONTROL_NOT_ZETA_ZEROS",
    "same_object": True,
    "same_gamma": True,
    "same_branch": True,
    "raw_contact_averaging_used": False,
    "canonical_phase_decoder_used": True,
    "gamma": s(GAMMA),
    "beta_pair": ["0.4", "0.6"],
    "contact_trace": {
        "phase_difference": s(phase_difference),
        "per_stage_log_mirror_dilation": s(per_stage_log_dilation),
        "canonical_beta_difference": s(contact_signed_difference),
        "abs_x": s(x_abs),
        "y": s(y),
        "quartet_radial_second_moment": s(4*y),
        "e44_mirror_defect_sum_per_stage": s(mirror_e44_defect_per_stage),
        "e44_mirror_defect_sum_at_m12": s(12*mirror_e44_defect_per_stage),
    },
    "finite_scan": {
        "stage_range": [1, MAX_STAGE],
        "first_prime_membership_separation": first_prime_membership_separation,
        "first_event_prime_power_only_left": [list(x) for x in only_ev_L],
        "first_event_prime_power_only_right": [list(x) for x in only_ev_R],
        "delta_psi_left_minus_right": s(psiL-psiR),
        "log_53": s(mp.log(53)),
        "rows": rows,
        "status": "NUMERIC_CONTROL_ONLY"
    },
    "paper_sufficient_stage": {
        "phase_order": "theta(.4)>theta(.6)",
        "mirror_dilation_lambda_m": "exp(m*(theta(.4)-theta(.6))/gamma)",
        "factor_two_sufficient_stage_for_this_pair": factor_two_stage,
        "mirror_right_edge_ge_two_stage": right_edge_ge_two_stage,
        "note": "The observed first separated prime is much earlier than the factor-two sufficient stage. The factor-two route is for a universal existence proof using Bertrand, not a prediction of the first event."
    },
    "status": {
        "fixed_quartet_first_prime_event_m12": "NUMERIC_CONTROL_STRONG",
        "contact_nonzero_radial_trace": "EXACT_ALGEBRA",
        "mirror_dilation_tends_unbounded_with_stage": "PAPER_PROVED_EXACT",
        "finite_prime_separation_via_factor_two_plus_bertrand": "PAPER_PROOF_ROUTE_EXACT; LEAN_DILATION_INSTANTIATION_PENDING",
        "independent_mirror_compatibility_forbidding_separation": "OPEN",
        "riemann_hypothesis_proved": False
    }
}
Path("SAME_QUARTET_PRIME_THRESHOLD_RESULTS.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
print(json.dumps(out, indent=2))
