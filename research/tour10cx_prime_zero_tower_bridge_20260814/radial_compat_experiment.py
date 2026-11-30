"""
Radial compatibility experiment (Tour 10CX, executor run).

Fixed height gamma, deform rho = 1/2 + delta + i*gamma over a grid of delta,
and check numerically whether relations R1..R7 (matching the Lean corpus
definitions of towerCharacter / twistedTowerCharacter / the symmetric
radial witness) hold at each delta. Tolerance: 1e-9 relative.

This script only reports HOLDS/BREAKS + residuals. No interpretation,
no claims about RH, no lock status is derived here.
"""

import mpmath as mp

mp.mp.dps = 50

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

DELTAS = [0.0, 0.02, -0.02, 0.05, -0.05, 0.15, -0.15, 0.25, -0.25, 0.45, -0.45]
# canonical display order
DELTAS_ORDERED = [-0.45, -0.25, -0.15, -0.05, -0.02, 0.0, 0.02, 0.05, 0.15, 0.25, 0.45]

GAMMAS = [
    mp.mpf("14.134725141734693"),
    mp.mpf("21.022039638771555"),
    mp.mpf("25.010857580145688"),
]

TOL = mp.mpf("1e-9")


def tower_character(P, rho):
    """towerCharacter(P, rho) = P**(-(rho - 1/2))"""
    P = mp.mpf(P)
    return mp.power(P, -(rho - mp.mpf("0.5")))


def sigma(n):
    """sigma(n) = +1 if p_n % 6 == 1 else -1, for the n-th prime in PRIMES (0-indexed)."""
    p = PRIMES[n]
    return 1 if (p % 6 == 1) else -1


def twisted_tower_character(n, rho):
    """twistedTowerCharacter(n, rho) = sigma(n) * towerCharacter(p_n, rho)"""
    p = PRIMES[n]
    return sigma(n) * tower_character(p, rho)


def symmetric_radial_witness(gamma, d):
    """F(s) = ((s-1/2)^2 - (d + i gamma)^2) * ((s-1/2)^2 - (d - i gamma)^2)"""
    z1 = mp.mpc(d, gamma)
    z2 = mp.mpc(d, -gamma)

    def F(s):
        return ((s - mp.mpf("0.5")) ** 2 - z1 ** 2) * ((s - mp.mpf("0.5")) ** 2 - z2 ** 2)

    return F


def rel_residual(a, b):
    """relative residual |a-b| / max(1, |a|, |b|)"""
    denom = max(mp.mpf(1), abs(a), abs(b))
    return abs(a - b) / denom


def check(a, b, tol=TOL):
    r = rel_residual(a, b)
    return (r <= tol), r


def run_for_gamma(gamma):
    results = {}  # delta -> dict of relation -> (holds, residual)
    for d in DELTAS_ORDERED:
        d_mp = mp.mpf(str(d))
        rho = mp.mpc(mp.mpf("0.5") + d_mp, gamma)
        row = {}

        # R1: adjacent cocycle, n = 0..10
        r1_holds_all = True
        r1_max_resid = mp.mpf(0)
        for n in range(0, 11):  # n=0..10, uses p_n and p_{n+1}
            lhs = twisted_tower_character(n + 1, rho)
            cross_factor = sigma(n) * sigma(n + 1)
            ratio = mp.mpf(PRIMES[n + 1]) / mp.mpf(PRIMES[n])
            rhs = cross_factor * tower_character(ratio, rho) * twisted_tower_character(n, rho)
            holds, resid = check(lhs, rhs)
            r1_holds_all = r1_holds_all and holds
            r1_max_resid = max(r1_max_resid, resid)
        row["R1"] = (r1_holds_all, r1_max_resid)

        # R2: block telescope, (M,N) = (1,8)
        M, N = 1, 8
        lhs = twisted_tower_character(N, rho)
        ratio = mp.mpf(PRIMES[N]) / mp.mpf(PRIMES[M])
        rhs = sigma(M) * sigma(N) * tower_character(ratio, rho) * twisted_tower_character(M, rho)
        row["R2"] = check(lhs, rhs)

        # R3: tower power law, m = 1..5, p = 7
        p = 7
        r3_holds_all = True
        r3_max_resid = mp.mpf(0)
        for m in range(1, 6):
            lhs = tower_character(p, rho) ** m
            rhs = tower_character(p ** m, rho)
            holds, resid = check(lhs, rhs)
            r3_holds_all = r3_holds_all and holds
            r3_max_resid = max(r3_max_resid, resid)
        row["R3"] = (r3_holds_all, r3_max_resid)

        # R4: reflection, P = 7
        P = 7
        lhs = tower_character(P, 1 - mp.conj(rho))
        rhs = 1 / mp.conj(tower_character(P, rho))
        row["R4"] = check(lhs, rhs)

        # R5: ideal-norm split/inert normalisation, k=3, p in {5,7}
        r5_holds_all = True
        r5_max_resid = mp.mpf(0)
        for p5 in [5, 7]:
            n_idx = PRIMES.index(p5)
            f = 1 if sigma(n_idx) == 1 else 2
            k = 3
            lhs = tower_character(p5, rho) ** (f * k)
            rhs = tower_character(p5 ** f, rho) ** k
            holds, resid = check(lhs, rhs)
            r5_holds_all = r5_holds_all and holds
            r5_max_resid = max(r5_max_resid, resid)
        row["R5"] = (r5_holds_all, r5_max_resid)

        # R6: functional equation of symmetric witness
        F = symmetric_radial_witness(gamma, d_mp)
        s_points = [mp.mpc("0.3", "0.7"), mp.mpc("2", "-1.1")]
        r6_holds_all = True
        r6_max_resid = mp.mpf(0)
        for s in s_points:
            lhs = F(1 - s)
            rhs = F(s)
            holds, resid = check(lhs, rhs)
            r6_holds_all = r6_holds_all and holds
            r6_max_resid = max(r6_max_resid, resid)
            # conj-reflection
            lhs2 = F(mp.conj(s))
            rhs2 = mp.conj(F(s))
            holds2, resid2 = check(lhs2, rhs2)
            r6_holds_all = r6_holds_all and holds2
            r6_max_resid = max(r6_max_resid, resid2)
        # zero at s = 1/2 + d + i*gamma
        s_zero = mp.mpc(mp.mpf("0.5") + d_mp, gamma)
        val_at_zero = F(s_zero)
        holds_zero = abs(val_at_zero) <= TOL
        r6_holds_all = r6_holds_all and holds_zero
        r6_max_resid = max(r6_max_resid, abs(val_at_zero))
        row["R6"] = (r6_holds_all, r6_max_resid)

        # R7: DETECTOR |towerCharacter(7, rho)| == 1
        P7 = 7
        q_abs = abs(tower_character(P7, rho))
        resid_r7 = abs(q_abs - 1)
        holds_r7 = resid_r7 <= TOL
        row["R7"] = (holds_r7, resid_r7)

        # extra columns
        q_abs_val = abs(tower_character(7, rho))
        zeta_abs_val = abs(mp.zeta(rho))

        results[d] = {
            "row": row,
            "q_abs": q_abs_val,
            "zeta_abs": zeta_abs_val,
        }

    return results


def fmt_resid(x):
    return mp.nstr(x, 3, strip_zeros=False)


def fmt_status(holds):
    return "HOLDS" if holds else "BREAKS"


def build_markdown():
    lines = []
    lines.append("# Radial Compatibility Experiment (Tour 10CX)")
    lines.append("")
    lines.append(
        "Fixed-height deformation rho = 1/2 + delta + i*gamma. "
        "Relations R1..R7 tested numerically at each delta (tolerance 1e-9 relative). "
        "Executor run; no interpretation or RH claims included below."
    )
    lines.append("")

    all_break_records = []  # (gamma, delta, relation, residual)
    all_hold_for_all_delta = {}

    for gamma in GAMMAS:
        gamma_str = mp.nstr(gamma, 15)
        lines.append(f"## gamma = {gamma_str}")
        lines.append("")
        header = "| delta | R1 | R2 | R3 | R4 | R5 | R6 | R7 | \\|q\\|=\\|towerCharacter(7,rho)\\| | \\|zeta(rho)\\| |"
        sep = "|---|---|---|---|---|---|---|---|---|---|"
        lines.append(header)
        lines.append(sep)

        results = run_for_gamma(gamma)

        rel_names = ["R1", "R2", "R3", "R4", "R5", "R6", "R7"]
        rel_all_hold = {r: True for r in rel_names}

        for d in DELTAS_ORDERED:
            rec = results[d]
            row = rec["row"]
            cells = []
            for r in rel_names:
                holds, resid = row[r]
                cells.append(f"{fmt_status(holds)} (resid={fmt_resid(resid)})")
                if not holds:
                    rel_all_hold[r] = False
                    all_break_records.append((gamma_str, d, r, fmt_resid(resid)))
            q_abs_str = mp.nstr(rec["q_abs"], 10)
            zeta_abs_str = mp.nstr(rec["zeta_abs"], 10)
            lines.append(
                f"| {d} | " + " | ".join(cells) + f" | {q_abs_str} | {zeta_abs_str} |"
            )

        lines.append("")
        all_hold_for_all_delta[gamma_str] = [r for r in rel_names if rel_all_hold[r]]

    # Summary
    lines.append("## Summary (factual, no interpretation)")
    lines.append("")
    for gamma_str, held in all_hold_for_all_delta.items():
        lines.append(f"- gamma = {gamma_str}: relations holding for ALL tested delta: {', '.join(held) if held else 'NONE'}")
    lines.append("")
    if all_break_records:
        lines.append("Breaks recorded for delta != 0 (or delta == 0 if applicable):")
        lines.append("")
        lines.append("| gamma | delta | relation | residual |")
        lines.append("|---|---|---|---|")
        for gamma_str, d, r, resid in all_break_records:
            lines.append(f"| {gamma_str} | {d} | {r} | {resid} |")
    else:
        lines.append("No breaks recorded for any relation at any tested delta.")
    lines.append("")

    return "\n".join(lines)


if __name__ == "__main__":
    md = build_markdown()
    out_path = "research/tour10cx_prime_zero_tower_bridge_20260814/RADIAL_COMPATIBILITY_EXPERIMENT.md"
    with open(out_path, "w") as f:
        f.write(md)
    print(md)
