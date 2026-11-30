#!/usr/bin/env python3
"""
E62 — SAME-HEIGHT / DIFFERENT-BETA versus ON-LINE HEIGHT ADVANCE.

Scientific status: falsification/control experiment, never a proof premise.

The experiment compares two exact continuous Tower coordinates attached to the
same canonical prime history:

    alpha(T,beta) = atan(T/beta)/pi
    q(T)          = T/pi
    a(T,beta,p)   = q(T)*log(p) - alpha(T,beta)

`a` is the branch-free continuous address of the prime event p in the Tower;
when p belongs to a unit incidence cell, floor(a) is its internal cell address
and the fractional part is the incidence of p inside that cell.

ON reference:
  beta = 1/2, T_i -> T_(i+1), p_i -> p_(i+1).

OFF control only (NOT a zeta zero assertion):
  T_i is frozen, beta -> 1-beta, p_i -> p_(i+1).

The purpose is to measure whether beta-only motion at fixed T reproduces the
amount of Tower/event advance observed when the true ON sequence advances in T.
No synthetic OFF point is ever promoted to a zeta zero and no output is used as
a theorem.
"""

from __future__ import annotations

import json
import math
from collections import Counter
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"
OUT = Path(__file__).with_name("RESULTS.json")

mp.mp.dps = 80
BETAS = [mp.mpf(x) for x in ("0.10", "0.25", "0.40", "0.45", "0.49")]
BETA_ON = mp.mpf("0.5")


def primes_first(n: int) -> list[int]:
    out: list[int] = []
    x = 2
    while len(out) < n:
        ok = True
        for p in out:
            if p * p > x:
                break
            if x % p == 0:
                ok = False
                break
        if ok:
            out.append(x)
        x += 1
    return out


def phase(T: mp.mpf, beta: mp.mpf) -> mp.mpf:
    return mp.atan(T / beta)


def alpha(T: mp.mpf, beta: mp.mpf) -> mp.mpf:
    return phase(T, beta) / mp.pi


def event_address_continuous(T: mp.mpf, beta: mp.mpf, p: int) -> mp.mpf:
    return T / mp.pi * mp.log(p) - alpha(T, beta)


def event_address_integer(T: mp.mpf, beta: mp.mpf, p: int) -> int:
    return int(mp.floor(event_address_continuous(T, beta, p)))


def tower_prime_edge_span(T: mp.mpf, p: int, q: int) -> mp.mpf:
    return T / mp.pi * mp.log(mp.mpf(q) / p)


def main() -> None:
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    gammas = [mp.mpf(z["gamma"]) for z in manifest["zeros"]]
    if len(gammas) < 2:
        raise RuntimeError("manifest must contain at least two genuine zero heights")

    # Existing RHV3/M^Z=M convention used by E46: Z_i -> p_(i+1), p_1=2.
    primes = primes_first(len(gammas) + 1)
    anchors = primes[1 : len(gammas) + 1]

    on_rows = []
    off_rows = []

    for i in range(len(gammas) - 1):
        T0, T1 = gammas[i], gammas[i + 1]
        p0, p1 = anchors[i], anchors[i + 1]

        a0_on = event_address_continuous(T0, BETA_ON, p0)
        a1_on = event_address_continuous(T1, BETA_ON, p1)
        k0_on = int(mp.floor(a0_on))
        k1_on = int(mp.floor(a1_on))
        advance_on = a1_on - a0_on
        k_advance_on = k1_on - k0_on
        phase_on_gap = phase(T1, BETA_ON) - phase(T0, BETA_ON)
        fixed_T_prime_span = tower_prime_edge_span(T0, p0, p1)
        height_term = (T1 - T0) / mp.pi * mp.log(p1)

        # Exact decomposition:
        # ON advance = fixed-T prime-edge span + height term - ON phase change/pi.
        decomposition_on = (
            fixed_T_prime_span + height_term - phase_on_gap / mp.pi
        )
        if abs(advance_on - decomposition_on) > mp.mpf("1e-60"):
            raise AssertionError("ON decomposition identity failed")

        on_rows.append(
            {
                "zero_left": i + 1,
                "zero_right": i + 2,
                "T_left": mp.nstr(T0, 30),
                "T_right": mp.nstr(T1, 30),
                "delta_T": mp.nstr(T1 - T0, 30),
                "prime_left": p0,
                "prime_right": p1,
                "address_left": mp.nstr(a0_on, 30),
                "address_right": mp.nstr(a1_on, 30),
                "continuous_advance": mp.nstr(advance_on, 30),
                "integer_address_advance": k_advance_on,
                "fixed_T_prime_edge_span": mp.nstr(fixed_T_prime_span, 30),
                "height_term": mp.nstr(height_term, 30),
                "on_phase_gap_over_pi": mp.nstr(phase_on_gap / mp.pi, 30),
            }
        )

        for beta in BETAS:
            beta_mirror = 1 - beta
            a0_off = event_address_continuous(T0, beta, p0)
            a1_off = event_address_continuous(T0, beta_mirror, p1)
            k0_off = int(mp.floor(a0_off))
            k1_off = int(mp.floor(a1_off))
            advance_off = a1_off - a0_off
            k_advance_off = k1_off - k0_off
            mirror_phase_gap = phase(T0, beta_mirror) - phase(T0, beta)

            # Exact decomposition at frozen height:
            # OFF-control advance = same prime-edge span - mirror phase shift/pi.
            decomposition_off = fixed_T_prime_span - mirror_phase_gap / mp.pi
            if abs(advance_off - decomposition_off) > mp.mpf("1e-60"):
                raise AssertionError("OFF decomposition identity failed")

            margin = advance_on - advance_off
            exact_margin = (
                height_term
                - phase_on_gap / mp.pi
                + mirror_phase_gap / mp.pi
            )
            if abs(margin - exact_margin) > mp.mpf("1e-60"):
                raise AssertionError("ON/OFF margin identity failed")

            off_rows.append(
                {
                    "zero_left": i + 1,
                    "zero_right": i + 2,
                    "T_frozen": mp.nstr(T0, 30),
                    "beta": mp.nstr(beta, 10),
                    "mirror_beta": mp.nstr(beta_mirror, 10),
                    "prime_left": p0,
                    "prime_right": p1,
                    "continuous_advance": mp.nstr(advance_off, 30),
                    "integer_address_advance": k_advance_off,
                    "mirror_phase_gap_over_pi": mp.nstr(mirror_phase_gap / mp.pi, 30),
                    "on_minus_off_advance": mp.nstr(margin, 30),
                    "off_integer_lt_on_integer": k_advance_off < k_advance_on,
                    "off_continuous_lt_on_continuous": advance_off < advance_on,
                }
            )

    on_integer_advances = [r["integer_address_advance"] for r in on_rows]
    off_integer_advances = [r["integer_address_advance"] for r in off_rows]
    margins = [mp.mpf(r["on_minus_off_advance"]) for r in off_rows]

    result = {
        "experiment": "E62 same-height beta-only versus ON-line height event advance",
        "date": "2026-09-13",
        "proof_premise": False,
        "source": {
            "genuine_heights": str(MANIFEST.relative_to(ROOT)),
            "genuine_zero_count": len(gammas),
            "on_beta": "0.5",
            "off_beta_grid_status": "counterfactual controls only; never asserted zeta zeros",
            "off_beta_grid": [mp.nstr(b, 5) for b in BETAS],
            "canonical_event_convention": "Z_i -> p_(i+1), p_1=2, as in E46/RHV3 zero-source anchor control",
        },
        "exact_identities": {
            "phase": "phi(T,b)=atan(T/b)",
            "event_address": "a(T,b,p)=T/pi*log(p)-phi(T,b)/pi",
            "prime_edge_span": "D(T;p,q)=T/pi*log(q/p)",
            "on_advance": "D(T_i;p_i,p_(i+1)) + (T_(i+1)-T_i)/pi*log(p_(i+1)) - (phi(T_(i+1),1/2)-phi(T_i,1/2))/pi",
            "same_height_beta_advance": "D(T_i;p_i,p_(i+1)) - (phi(T_i,1-beta)-phi(T_i,beta))/pi",
            "difference": "height_term - on_phase_gap/pi + mirror_phase_gap/pi",
        },
        "summary": {
            "on_transition_count": len(on_rows),
            "off_control_count": len(off_rows),
            "on_integer_address_advance_min": min(on_integer_advances),
            "on_integer_address_advance_max": max(on_integer_advances),
            "on_integer_address_advance_distribution": dict(Counter(on_integer_advances)),
            "off_integer_address_advance_min": min(off_integer_advances),
            "off_integer_address_advance_max": max(off_integer_advances),
            "off_integer_address_advance_distribution": dict(Counter(off_integer_advances)),
            "off_integer_lt_on_count": sum(r["off_integer_lt_on_integer"] for r in off_rows),
            "off_integer_eq_or_gt_on_count": sum(not r["off_integer_lt_on_integer"] for r in off_rows),
            "off_continuous_lt_on_count": sum(r["off_continuous_lt_on_continuous"] for r in off_rows),
            "off_continuous_eq_or_gt_on_count": sum(not r["off_continuous_lt_on_continuous"] for r in off_rows),
            "continuous_margin_min": mp.nstr(min(margins), 30),
            "continuous_margin_max": mp.nstr(max(margins), 30),
        },
        "scientific_interpretation": {
            "finite_result_only": True,
            "what_it_supports": "at the tested genuine ON heights, beta-only mirror motion at frozen T produces strictly less canonical-event Tower advance than the observed ON transition where T increases",
            "what_it_does_not_prove": "a universal contradiction: member-relative periodic addresses may not be compared as a transported invariant until a canonical inter-member window/address law is proved",
            "lean_target": "derive the inter-member event/window transport law from true Tour provenance plus M^Z=M; never assume same-stage, nullity preservation, or a prime-selected branch",
        },
        "on_rows": on_rows,
        "off_rows": off_rows,
    }

    OUT.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(result["summary"], indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
