#!/usr/bin/env python3
"""
E070 — C+ prime-event readout for RHV4.

Purpose:
- keep the exact internal Tower law log(C+/C-) = pi/T;
- retire the universal singleton/bilateral requirement on (C-,C+);
- read the local prime event from C+ alone;
- verify the historical 15-zero calibration and controlled OFF perturbations.

This is experimental control only. Synthetic beta values are not zeta zeros and
no experimental result is a proof premise.
"""

import math

TS = [
    14.134725141735, 21.022039638772, 25.010857580146,
    30.424876125860, 32.935061587739, 37.586178158826,
    40.918719012147, 43.327073280915, 48.005150881167,
    49.773832477672, 52.970321477714, 56.446247697063,
    59.347044002602, 60.831778524610, 65.112544048082,
]
KS = [4, 10, 14, 22, 26, 33, 37, 42, 50, 53, 60, 66, 70, 74, 81]
PIVOTS = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
LAMBDAS = [0.25, 0.5, 0.75, 1.0]
OFF_BETAS = [0.10, 0.25, 0.40, 0.45, 0.49]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def next_prime(n: int) -> int:
    q = n + 1
    while not is_prime(q):
        q += 1
    return q


def previous_prime_below(x: float):
    n = math.ceil(x) - 1
    while n >= 2 and not is_prime(n):
        n -= 1
    return n if n >= 2 else None


def contacts(T: float, beta: float, k: int):
    phase = math.atan(T / beta)
    c_minus = math.exp((phase + k * math.pi) / T)
    c_plus = math.exp((phase + (k + 1) * math.pi) / T)
    return c_minus, c_plus


def cplus_event(T: float, beta: float, k: int):
    _, c_plus = contacts(T, beta, k)
    left = previous_prime_below(c_plus)
    right = None if left is None else next_prime(left)
    return c_plus, left, right


def beta_grid(T: float):
    step = math.pi / T
    values = {0.5}
    for lam in LAMBDAS:
        unit = lam * step
        for j in range(-20, 21):
            beta = 0.5 + j * unit
            if 0.4 - 1e-12 <= beta <= 0.6 + 1e-12:
                values.add(round(beta, 15))
    return sorted(values)


def main():
    print("=== ON calibration: C+ event ===")
    max_width_error = 0.0
    on_ok = 0
    for i, (T, k, pivot) in enumerate(zip(TS, KS, PIVOTS), start=1):
        c_minus, c_plus = contacts(T, 0.5, k)
        event_left = previous_prime_below(c_plus)
        event_right = next_prime(event_left)
        width_error = abs((math.log(c_plus) - math.log(c_minus)) - math.pi / T)
        max_width_error = max(max_width_error, width_error)
        ok = event_left == pivot
        on_ok += int(ok)
        print(i, "T=", T, "k=", k, "C+=", c_plus,
              "event=", (event_left, event_right), "pivot=", pivot, "OK=", ok)

    print("ON_EVENT_MATCH", on_ok, "/", len(TS))
    print("PIVOTS_CONSECUTIVE", all(next_prime(a) == b for a, b in zip(PIVOTS, PIVOTS[1:])))
    print("MAX_INTERNAL_WIDTH_ERROR", max_width_error)

    print("\n=== E069 neighborhood beta in [0.4,0.6] ===")
    retained = 0
    total = 0
    for T, k, pivot in zip(TS, KS, PIVOTS):
        for beta in beta_grid(T):
            _, event_left, _ = cplus_event(T, beta, k)
            retained += int(event_left == pivot)
            total += 1
    print("CPLUS_EVENT_RETAINED", retained, "/", total)
    assert total == 163
    assert retained == 163

    print("\n=== Broad synthetic OFF control, same frozen historical k ===")
    retained = 0
    total = 0
    mismatches = []
    for beta in OFF_BETAS:
        for i, (T, k, pivot) in enumerate(zip(TS, KS, PIVOTS), start=1):
            for side, b in (("member", beta), ("mirror", 1.0 - beta)):
                c_plus, event_left, event_right = cplus_event(T, b, k)
                ok = event_left == pivot
                retained += int(ok)
                total += 1
                if not ok:
                    mismatches.append((i, side, b, pivot, c_plus, event_left, event_right))
    print("CPLUS_EVENT_RETAINED_BROAD_OFF", retained, "/", total)
    print("MISMATCHES", mismatches)

    print("\n=== Prime gaps along the 15 ON events ===")
    gaps = [next_prime(p) - p for p in PIVOTS]
    print("PRIME_GAPS", gaps)
    print("PI_OVER_T", [math.pi / T for T in TS])
    print("NOTE", "prime-event gaps are variable; pi/T is only the internal logarithmic Tower width")


if __name__ == "__main__":
    main()
