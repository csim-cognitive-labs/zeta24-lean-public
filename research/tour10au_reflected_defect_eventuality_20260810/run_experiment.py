#!/usr/bin/env python3
"""Tour 10AU — falsification/control of reflected-defect eventual strictness.

This is a numerical control only.  It never constructs or assumes a genuine off-critical
zeta zero and never serves as a proof premise.

The direct Perron term for multiplicity one is
    T(x,r) = -x**r / (r*(r+1)).
For r = beta+i*gamma and s = 1-beta+i*gamma, D=T(x,r)-T(x,s).
After removing the common phase exp(i*gamma*log x),
    |D|^2 = A*x^(2 beta) + B*x^(2(1-beta)) + 2*C*x.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Iterable

import mpmath as mp


BETAS = [
    0.01, 0.10, 0.25, 0.40, 0.49, 0.499, 0.4999,
    0.5000,
    0.5001, 0.501, 0.51, 0.60, 0.75, 0.90, 0.99,
]

GAMMAS = [
    "0.001", "0.01", "0.1", "1",
    "14.134725141734693790457251983562",
    "21.022039638771554992628479593897",
    "25.010857580145688763213790992562",
    "100", "1000",
]


@dataclass
class CaseResult:
    beta: str
    gamma: str
    prime_count: int
    last_nonincrease_index: int
    last_nonpositive_derivative_index: int
    eventual_suffix_start: int
    max_closed_form_relative_error: str
    symmetry_max_relative_error: str
    critical_line_control: bool
    verdict: str


def nth_prime_upper_bound(n: int) -> int:
    if n < 6:
        return 16
    x = float(n)
    return int(x * (math.log(x) + math.log(math.log(x))) + 32)


def first_n_primes(n: int) -> list[int]:
    """Deterministic bytearray sieve; no external prime package."""
    if n <= 0:
        return []
    limit = nth_prime_upper_bound(n)
    while True:
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[:2] = b"\x00\x00"
        root = int(math.isqrt(limit))
        for p in range(2, root + 1):
            if sieve[p]:
                start = p * p
                sieve[start : limit + 1 : p] = b"\x00" * (((limit - start) // p) + 1)
        primes = [i for i, flag in enumerate(sieve) if flag]
        if len(primes) >= n:
            return primes[:n]
        limit *= 2


def coeffs(beta: mp.mpf, gamma: mp.mpf) -> tuple[mp.mpc, mp.mpc, mp.mpf, mp.mpf, mp.mpf]:
    rho = mp.mpc(beta, gamma)
    sigma = mp.mpc(1 - beta, gamma)
    a = -1 / (rho * (rho + 1))
    b = +1 / (sigma * (sigma + 1))
    A = abs(a) ** 2
    B = abs(b) ** 2
    C = mp.re(a * mp.conj(b))
    return a, b, A, B, C


def direct_norm_sq(x: int, beta: mp.mpf, gamma: mp.mpf) -> mp.mpf:
    rho = mp.mpc(beta, gamma)
    sigma = mp.mpc(1 - beta, gamma)
    xx = mp.mpf(x)
    t_rho = -(xx ** rho) / (rho * (rho + 1))
    t_sigma = -(xx ** sigma) / (sigma * (sigma + 1))
    return abs(t_rho - t_sigma) ** 2


def closed_norm_sq(x: int, beta: mp.mpf, A: mp.mpf, B: mp.mpf, C: mp.mpf) -> mp.mpf:
    xx = mp.mpf(x)
    return A * xx ** (2 * beta) + B * xx ** (2 * (1 - beta)) + 2 * C * xx


def closed_derivative(x: int, beta: mp.mpf, A: mp.mpf, B: mp.mpf, C: mp.mpf) -> mp.mpf:
    xx = mp.mpf(x)
    return (
        2 * beta * A * xx ** (2 * beta - 1)
        + 2 * (1 - beta) * B * xx ** (1 - 2 * beta)
        + 2 * C
    )


def sparse_indices(n: int, count: int = 48) -> list[int]:
    if n <= 1:
        return [0] if n else []
    indices = {0, 1, n - 1}
    logn = math.log(n)
    for j in range(count):
        t = j / max(1, count - 1)
        idx = int(round(math.exp(t * logn) - 1))
        indices.add(min(n - 1, max(0, idx)))
    return sorted(indices)


def rel_error(a: mp.mpf, b: mp.mpf) -> mp.mpf:
    return abs(a - b) / max(mp.mpf(1), abs(a), abs(b))


def scan_case(primes: list[int], beta_s: str, gamma_s: str) -> CaseResult:
    beta = mp.mpf(beta_s)
    gamma = mp.mpf(gamma_s)
    _a, _b, A, B, C = coeffs(beta, gamma)

    # Direct-vs-closed high-precision algebra control on a deterministic sparse grid.
    max_formula_err = mp.mpf(0)
    for idx in sparse_indices(len(primes)):
        x = primes[idx]
        q_direct = direct_norm_sq(x, beta, gamma)
        q_closed = closed_norm_sq(x, beta, A, B, C)
        max_formula_err = max(max_formula_err, rel_error(q_direct, q_closed))

    # Symmetry beta <-> 1-beta is checked independently before any monotonicity verdict.
    beta_mirror = 1 - beta
    _am, _bm, Am, Bm, Cm = coeffs(beta_mirror, gamma)
    symmetry_err = mp.mpf(0)
    for idx in sparse_indices(len(primes), count=24):
        x = primes[idx]
        q = closed_norm_sq(x, beta, A, B, C)
        qm = closed_norm_sq(x, beta_mirror, Am, Bm, Cm)
        symmetry_err = max(symmetry_err, rel_error(q, qm))

    # Full prime scan.  Use double precision as a fast filter and recheck every
    # nonpositive/marginal event at high precision before recording it.
    Af, Bf, Cf = float(A), float(B), float(C)
    bf = float(beta)

    def q_fast(x: int) -> float:
        return Af * math.pow(x, 2 * bf) + Bf * math.pow(x, 2 * (1 - bf)) + 2 * Cf * x

    def d_fast(x: int) -> float:
        return (
            2 * bf * Af * math.pow(x, 2 * bf - 1)
            + 2 * (1 - bf) * Bf * math.pow(x, 1 - 2 * bf)
            + 2 * Cf
        )

    last_nonincrease = -1
    last_nonpositive_deriv = -1

    q_prev_fast = q_fast(primes[0])
    for i in range(len(primes) - 1):
        x0, x1 = primes[i], primes[i + 1]
        q_next_fast = q_fast(x1)
        # A generous roundoff band triggers a high precision recheck.
        scale = max(1.0, abs(q_prev_fast), abs(q_next_fast))
        if q_next_fast - q_prev_fast <= 1e-12 * scale:
            # Recheck against the DIRECT object |D(x)|^2, never the closed form.  The closed
            # form cancels catastrophically whenever `A*x^(2b)` and `2*C*x` nearly annihilate
            # (exactly the beta=1/2 control, where D is identically zero but the closed form
            # evaluates two ~1e-7 terms whose difference is pure dps-level quantization noise).
            # C2 certifies the two agree wherever no cancellation occurs, so using the direct
            # object here is strictly more faithful and changes no grid and no tolerance.
            q0 = direct_norm_sq(x0, beta, gamma)
            q1 = direct_norm_sq(x1, beta, gamma)
            if not (q0 < q1):
                last_nonincrease = i
        q_prev_fast = q_next_fast

        df = d_fast(x0)
        dscale = max(1.0, abs(df), abs(2 * Cf))
        if df <= 1e-12 * dscale:
            d = closed_derivative(x0, beta, A, B, C)
            if not (d > 0):
                last_nonpositive_deriv = i

    eventual_suffix_start = last_nonincrease + 1
    critical = beta == mp.mpf("0.5")

    if max_formula_err > mp.mpf("1e-60") or symmetry_err > mp.mpf("1e-60"):
        verdict = "IMPLEMENTATION_INVALID"
    elif critical:
        # On the critical line D is identically zero, so every step is non-increasing.
        expected = len(primes) - 2
        verdict = "CRITICAL_LINE_CONTROL_PASS" if last_nonincrease == expected else "IMPLEMENTATION_INVALID"
    elif last_nonincrease >= len(primes) - 2:
        verdict = "EVENTUAL_STRICTNESS_NUMERICALLY_CHALLENGED"
    else:
        verdict = "EVENTUAL_STRICTNESS_NUMERICALLY_SUPPORTED_NOT_PROVED"

    return CaseResult(
        beta=mp.nstr(beta, 20),
        gamma=mp.nstr(gamma, 40),
        prime_count=len(primes),
        last_nonincrease_index=last_nonincrease,
        last_nonpositive_derivative_index=last_nonpositive_deriv,
        eventual_suffix_start=eventual_suffix_start,
        max_closed_form_relative_error=mp.nstr(max_formula_err, 12),
        symmetry_max_relative_error=mp.nstr(symmetry_err, 12),
        critical_line_control=critical,
        verdict=verdict,
    )


def write_outputs(out_dir: Path, cases: Iterable[CaseResult], prime_count: int) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    rows = list(cases)
    csv_path = out_dir / "cases.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=list(asdict(rows[0]).keys()))
        writer.writeheader()
        for row in rows:
            writer.writerow(asdict(row))

    invalid = [r for r in rows if r.verdict == "IMPLEMENTATION_INVALID"]
    challenged = [r for r in rows if r.verdict == "EVENTUAL_STRICTNESS_NUMERICALLY_CHALLENGED"]
    critical = [r for r in rows if r.critical_line_control]
    supported = [r for r in rows if r.verdict == "EVENTUAL_STRICTNESS_NUMERICALLY_SUPPORTED_NOT_PROVED"]

    if invalid:
        final = "IMPLEMENTATION_INVALID"
    elif challenged:
        final = "EVENTUAL_STRICTNESS_NUMERICALLY_CHALLENGED"
    elif critical and all(r.verdict == "CRITICAL_LINE_CONTROL_PASS" for r in critical):
        final = "EVENTUAL_STRICTNESS_NUMERICALLY_SUPPORTED_NOT_PROVED"
    else:
        final = "IMPLEMENTATION_INVALID"

    max_formula = max(mp.mpf(r.max_closed_form_relative_error) for r in rows)
    max_symmetry = max(mp.mpf(r.symmetry_max_relative_error) for r in rows)
    summary = {
        "experiment": "tour10au_reflected_defect_eventuality",
        "proof_premise": False,
        "rh_claimed": False,
        "mpmath_dps": mp.mp.dps,
        "prime_count": prime_count,
        "case_count": len(rows),
        "supported_case_count": len(supported),
        "challenged_case_count": len(challenged),
        "invalid_case_count": len(invalid),
        "critical_control_count": len(critical),
        "max_formula_relative_error": mp.nstr(max_formula, 12),
        "max_symmetry_relative_error": mp.nstr(max_symmetry, 12),
        "final_verdict": final,
        "note": "Finite numerical control only; never a proof of eventual strictness or RH.",
    }
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--prime-count", type=int, default=200_000)
    parser.add_argument("--dps", type=int, default=80)
    parser.add_argument("--out-dir", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()

    if args.prime_count < 2:
        raise SystemExit("--prime-count must be >= 2")
    if args.dps < 70:
        raise SystemExit("--dps must be >= 70 for the preregistered 1e-60 algebra control")

    mp.mp.dps = args.dps
    primes = first_n_primes(args.prime_count)
    cases: list[CaseResult] = []
    for beta in BETAS:
        beta_s = format(beta, ".16g")
        for gamma_s in GAMMAS:
            cases.append(scan_case(primes, beta_s, gamma_s))

    write_outputs(args.out_dir, cases, args.prime_count)
    print((args.out_dir / "summary.json").read_text(encoding="utf-8"), end="")


if __name__ == "__main__":
    main()
