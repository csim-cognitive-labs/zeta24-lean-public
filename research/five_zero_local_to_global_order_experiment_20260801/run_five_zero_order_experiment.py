#!/usr/bin/env python3
"""Exploratory zero-constellation / prime-order experiment.

Non-probative numerical experiment. The five positive ordinates supplied by the
user are the first experimental threshold; the code is parameterized by the
number of supplied positive representatives and always includes conjugate
partners in collective real-valued reconstructions.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
from functools import lru_cache
from pathlib import Path
from typing import Sequence

import mpmath as mp
import pandas as pd
import sympy as sp

ZERO_ROWS = [
    (1, "0.5", "14.134725"),
    (2, "0.5", "21.022040"),
    (3, "0.5", "25.010858"),
    (4, "0.5", "30.424876"),
    (5, "0.5", "32.935062"),
]
COUNT_BOUNDS = [10, 20, 50, 100, 200, 1000]

# Default mpmath working precision (decimal digits), overridable via --dps.
# Named explicitly so the working precision used for every mp.mpf/mp.mpc
# computation in this script is visible at a single point, rather than
# only inside argparse defaults.
DEFAULT_WORKING_PRECISION_DIGITS = 40

# Telescoping-identity numeric tolerance used in refinement_matrix's
# `checks` table. At DEFAULT_WORKING_PRECISION_DIGITS = 40 the identity
# (sum of prime-by-prime steps == boundary difference) holds to ~1e-40 or
# better in every observed run; 1e-30 is a conservative pass threshold,
# not a fitted value.
TELESCOPING_IDENTITY_TOLERANCE = mp.mpf("1e-30")


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--output-dir",
        type=Path,
        default=Path(__file__).resolve().parent / "results",
    )
    parser.add_argument("--event-max", type=int, default=200)
    parser.add_argument(
        "--statistics-limits",
        type=int,
        nargs="+",
        default=[1000, 10000, 100000, 1000000],
    )
    parser.add_argument("--refinement-prime-limit", type=int, default=53)
    parser.add_argument("--minimum-constellation-size", type=int, default=5)
    parser.add_argument(
        "--dps", type=int, default=DEFAULT_WORKING_PRECISION_DIGITS
    )
    parser.add_argument(
        "--input-zeros",
        type=Path,
        default=None,
        help=(
            "Path to an input_zeros.csv to read the zero set from. Defaults "
            "to <output-dir>/input_zeros.csv. If the file does not exist, "
            "the hardcoded ZERO_ROWS are used and the file is written."
        ),
    )
    parser.add_argument(
        "--plot",
        action="store_true",
        help="Generate plots if matplotlib is installed",
    )
    return parser.parse_args()


def read_input_zeros(path: Path) -> list[tuple[int, str, str]]:
    """Parse an input_zeros.csv into (index, sigma, gamma_positive) rows."""
    rows: list[tuple[int, str, str]] = []
    with path.open("r", newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle)
        for record in reader:
            rows.append(
                (
                    int(record["index"]),
                    record["sigma"],
                    record["gamma_positive"],
                )
            )
    return rows


def positive_zero_ordinates(
    zero_rows: list[tuple[int, str, str]] = ZERO_ROWS,
) -> list[mp.mpf]:
    return [mp.mpf(gamma) for _, _, gamma in zero_rows]


@lru_cache(maxsize=None)
def base_j_cached(x_key: str) -> mp.mpf:
    """Zero-free part of the standard Riemann J main term:

        J0(x) = Ei(log x) - log 2 + int_x^inf dt / (t (t^2 - 1) log t)

    (Ei(log x) is the standard analytic continuation of Li(x) for x > 1.)
    Cached on the string repr of x since mp.mpf is not hashable across
    precision changes.
    """
    x = mp.mpf(x_key)
    correction = mp.quad(
        lambda t: 1 / (t * (t * t - 1) * mp.log(t)),
        [x, mp.inf],
    )
    return mp.ei(mp.log(x)) - mp.log(2) + correction


def riemann_j_truncated(x: mp.mpf, gammas: Sequence[mp.mpf]) -> mp.mpf:
    """Riemann J truncated to the supplied positive-ordinate zeros:

        J_trunc(x) = J0(x) - sum_j 2*Re(Ei(rho_j * log x)),  rho_j = 1/2 + i*gamma_j

    Each supplied gamma contributes the term for BOTH rho_j = 1/2 + i*gamma_j
    and its conjugate 1/2 - i*gamma_j, folded into 2*Re(...) because
    Ei(conj z) = conj(Ei(z)). This is the standard truncated explicit
    formula for J, not an approximation invented for this script.
    """
    if x <= 1:
        raise ValueError("x must be > 1")
    value = base_j_cached(mp.nstr(x, 50))
    log_x = mp.log(x)
    for gamma in gammas:
        rho = mp.mpf("0.5") + 1j * gamma
        value -= 2 * mp.re(mp.ei(rho * log_x))
    return value


def pi_truncated(x: mp.mpf, gammas: Sequence[mp.mpf]) -> mp.mpf:
    """Prime-counting reconstruction via Mobius inversion of J_trunc:

        pi_trunc(x) = sum_{k=1}^{floor(log2 x)} mu(k)/k * J_trunc(x^(1/k))

    The upper limit floor(log2 x) is exact: for k > log2(x), x^(1/k) < 2 and
    J_trunc(x^(1/k)) contributes nothing (J is not evaluated there because
    riemann_j_truncated requires its argument > 1 and pi_truncated returns 0
    below 2; only terms with mu(k) != 0 are summed).
    """
    if x < 2:
        return mp.mpf("0")
    maximum_power = int(mp.floor(mp.log(x, 2)))
    total = mp.mpf("0")
    for k in range(1, maximum_power + 1):
        mu = int(sp.mobius(k))
        if mu:
            total += mp.mpf(mu) / k * riemann_j_truncated(
                x ** (mp.mpf(1) / k), gammas
            )
    return total


def family_and_transition(p: int, q: int) -> tuple[str, str]:
    """Mod-6 grammar label of a real prime-gap transition p -> q.

    p, q are two consecutive real primes (q is the prime right after p).
    For p < 5 (i.e. p in {2, 3}) the transition sits outside the primitive
    mod-6 grammar (which only classifies primes p >= 5, all of which are
    congruent to 1 or 5 mod 6) and is labelled "initial" / "outside
    primitive grammar" rather than assigned a family. Otherwise the family
    is (q - p) mod 6, and the transition string records the two residues
    p mod 6 -> q mod 6.
    """
    if p < 5:
        return "initial", "outside primitive grammar"
    return str((q - p) % 6), f"{p % 6} -> {q % 6}"


def write_df(dataframe: pd.DataFrame, path: Path) -> None:
    dataframe.to_csv(path, index=False, lineterminator="\n")


def write_input_zeros(
    path: Path, zero_rows: list[tuple[int, str, str]] = ZERO_ROWS
) -> None:
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow(
            [
                "index",
                "sigma",
                "gamma_positive",
                "conjugate_partner_included_in_collective_reconstruction",
            ]
        )
        for index, sigma, gamma in zero_rows:
            writer.writerow([index, sigma, gamma, True])


def count_comparison(
    gammas: Sequence[mp.mpf], label: str
) -> pd.DataFrame:
    """pi_truncated(x + 0.5) vs sympy's exact primepi(x), at COUNT_BOUNDS.

    x + 0.5 is used so the truncated reconstruction is evaluated strictly
    between consecutive integers, matching how sp.primepi(x) counts primes
    <= x (an integer bound).
    """
    rows = []
    for x in COUNT_BOUNDS:
        estimate = float(
            pi_truncated(mp.mpf(x) + mp.mpf("0.5"), gammas)
        )
        actual = int(sp.primepi(x))
        rows.append(
            {
                "configuration": label,
                "bound_x": x,
                "estimate": round(estimate, 6),
                "actual_prime_count": actual,
                "error": round(estimate - actual, 6),
            }
        )
    return pd.DataFrame(rows)


def event_rows(
    event_max: int, gammas: Sequence[mp.mpf]
) -> pd.DataFrame:
    """Compare "rounded pi_truncated increases by 1 at n" events to real primes.

    A "predicted event" at integer n is recorded each time
    round(pi_truncated(n + 0.5)) increases relative to n - 1 (by convention:
    a rounded step up is treated as "probable prime event"; this is an
    ad hoc detector, not a theorem). `predicted_event_grammar_admissible`
    flags whether the predicted integer is compatible with the mod-6
    primitive grammar (n in {2, 3} or n mod 6 in {1, 5}) -- it does NOT
    assert n is prime.
    """
    predicted: list[int] = []
    previous_count = 0
    for n in range(2, event_max + 1):
        rounded_count = round(
            float(
                pi_truncated(mp.mpf(n) + mp.mpf("0.5"), gammas)
            )
        )
        if rounded_count > previous_count:
            predicted.extend([n] * (rounded_count - previous_count))
        previous_count = rounded_count

    actual_primes = list(sp.primerange(2, event_max + 1))
    rows = []
    for index in range(max(len(predicted), len(actual_primes))):
        predicted_value = predicted[index] if index < len(predicted) else None
        actual_value = actual_primes[index] if index < len(actual_primes) else None
        admissible = (
            predicted_value is None
            or predicted_value in (2, 3)
            or predicted_value % 6 in (1, 5)
        )
        rows.append(
            {
                "rank": index + 1,
                "predicted_event": predicted_value,
                "actual_prime": actual_value,
                "exact": predicted_value == actual_value,
                "predicted_event_grammar_admissible": admissible,
            }
        )
    return pd.DataFrame(rows)


def exact_prefix_length(events: pd.DataFrame) -> int:
    result = 0
    for row in events.itertuples(index=False):
        if bool(row.exact):
            result += 1
        else:
            break
    return result


def configuration_metric(
    kind: str,
    label: str,
    indices: str,
    gammas: Sequence[mp.mpf],
    event_max: int,
) -> dict[str, object]:
    counts = count_comparison(gammas, label)
    events = event_rows(event_max, gammas)
    errors = counts["error"].astype(float)
    first_bad = events.loc[~events["exact"]]
    first = first_bad.iloc[0] if not first_bad.empty else None
    return {
        "configuration_kind": kind,
        "configuration": label,
        "positive_zero_indices": indices,
        "positive_zero_count": len(gammas),
        "conjugate_pairs_included": len(gammas),
        "total_zero_terms_including_conjugates": 2 * len(gammas),
        "exact_initial_prime_event_prefix": exact_prefix_length(events),
        "rmse_on_count_bounds": round(
            float(math.sqrt(errors.pow(2).mean())), 9
        ),
        "mean_absolute_error_on_count_bounds": round(
            float(errors.abs().mean()), 9
        ),
        "first_inexact_predicted_event": (
            None if first is None else int(first["predicted_event"])
        ),
        "corresponding_actual_prime": (
            None if first is None else int(first["actual_prime"])
        ),
        "first_inexact_event_grammar_admissible": (
            None
            if first is None
            else bool(first["predicted_event_grammar_admissible"])
        ),
    }


def isolated_conjugate_pair_comparison(
    gammas: list[mp.mpf], event_max: int
) -> pd.DataFrame:
    """Each row isolates ONE positive representative gamma.

    Because riemann_j_truncated always forms 2*Re(ei(rho*log_x)), each row
    actually reconstructs from the isolated CONJUGATE PAIR (rho, conj rho),
    never from a single complex zero alone. The configuration family and row
    names below reflect that honestly. NOTE: the function name deliberately
    avoids "individual_zero" for this reason; the published artifact is
    still named results/individual_zero_comparison.csv for continuity with
    existing references in README.md/MANIFEST.md, but every row and column
    label inside it says "conjugate_pair", never "individual zero".
    """
    rows = []
    for index, gamma in enumerate(gammas, start=1):
        rows.append(
            configuration_metric(
                "isolated_conjugate_pair",
                f"conjugate_pair_{index}_isolated",
                str(index),
                [gamma],
                event_max,
            )
        )
    return pd.DataFrame(rows)


def cumulative_constellation_comparison(
    gammas: list[mp.mpf], event_max: int
) -> pd.DataFrame:
    rows = []
    for size in range(1, len(gammas) + 1):
        rows.append(
            configuration_metric(
                "cumulative_constellation",
                f"first_{size}_positive_representatives_plus_conjugates",
                ";".join(str(i) for i in range(1, size + 1)),
                gammas[:size],
                event_max,
            )
        )
    return pd.DataFrame(rows)


def early_grammar_transitions(limit: int = 53) -> pd.DataFrame:
    primes = list(sp.primerange(2, limit + 1))
    rows = []
    for rank, (p, q) in enumerate(
        zip(primes[:-1], primes[1:]), start=1
    ):
        family, transition = family_and_transition(p, q)
        rows.append(
            {
                "transition_rank": rank,
                "prime": p,
                "next_prime": q,
                "gap": q - p,
                "gap_family_mod6": family,
                "transition": transition,
            }
        )
    return pd.DataFrame(rows)


def family_statistics(limits: list[int]) -> pd.DataFrame:
    rows = []
    for limit in limits:
        primes = list(sp.primerange(5, limit + 1))
        families = [
            (q - p) % 6 for p, q in zip(primes[:-1], primes[1:])
        ]
        nonzero = [family for family in families if family != 0]
        alternating = all(
            a != b for a, b in zip(nonzero[:-1], nonzero[1:])
        )
        imbalance = 0
        maximum_prefix_imbalance = 0
        for family in nonzero:
            imbalance += 1 if family == 2 else -1
            maximum_prefix_imbalance = max(
                maximum_prefix_imbalance, abs(imbalance)
            )
        counts = {family: families.count(family) for family in (0, 2, 4)}
        total = len(families)
        rows.append(
            {
                "prime_limit": limit,
                "transition_count": total,
                "family_0_count": counts[0],
                "family_2_count": counts[2],
                "family_4_count": counts[4],
                "family_0_share": (
                    round(counts[0] / total, 9) if total else 0
                ),
                "family_2_share": (
                    round(counts[2] / total, 9) if total else 0
                ),
                "family_4_share": (
                    round(counts[4] / total, 9) if total else 0
                ),
                "nonzero_families_alternate": alternating,
                "maximum_prefix_abs_count2_minus_count4": (
                    maximum_prefix_imbalance
                ),
                "final_count2_minus_count4": counts[2] - counts[4],
            }
        )
    return pd.DataFrame(rows)


def normalized_residue_term(
    x: int | mp.mpf, gamma: mp.mpf
) -> mp.mpc:
    """Unit-multiplicity normalized term -x^rho/(rho(rho+1)).

    The exact Lean term multiplies by the zeta-zero multiplicity. The numerical
    experiment does not assume simplicity as a proof fact; it publishes the
    normalized multiplicity-one shape only.
    """
    rho = mp.mpf("0.5") + 1j * gamma
    return -(mp.mpc(x) ** rho) / (rho * (rho + 1))


def refinement_matrix(
    gammas: list[mp.mpf], prime_limit: int
) -> tuple[pd.DataFrame, pd.DataFrame, pd.DataFrame]:
    """Build the positive-half refinement table and its derived totals/checks.

    The returned `entries` table (written to
    zero_prime_refinement_matrix_positive_half.csv) has rows ONLY for the
    supplied positive representatives (zero_index in 1..len(gammas)).
    Conjugate rows (for conj rho) are NOT materialized anywhere in this
    table or in the totals/checks tables below. The Lean object
    `heightConstellation` is strictly finer than this table: it carries rho
    and conj rho as distinct rows, whereas here the conjugate partner is
    only ever folded into a real collective projection (see
    `collective_normalized_real_contribution` /
    `projection_kind = conjugate_symmetric_real_projection` in `totals`),
    which discards phase and cannot substitute for a labelled complex row.
    """
    transitions = early_grammar_transitions(prime_limit)
    entries = []
    totals = []
    checks = []

    for row in transitions.itertuples(index=False):
        collective_real = mp.mpf("0")
        for zero_index, gamma in enumerate(gammas, start=1):
            step = normalized_residue_term(
                row.next_prime, gamma
            ) - normalized_residue_term(row.prime, gamma)
            collective_real += 2 * mp.re(step)
            entries.append(
                {
                    "constellation_half": "positive_representatives_only",
                    "zero_index": zero_index,
                    "gamma_positive": mp.nstr(gamma, 12),
                    "transition_rank": row.transition_rank,
                    "prime": row.prime,
                    "next_prime": row.next_prime,
                    "gap": row.gap,
                    "gap_family_mod6": row.gap_family_mod6,
                    "transition": row.transition,
                    "normalized_unit_multiplicity_contribution_real": (
                        mp.nstr(mp.re(step), 16)
                    ),
                    "normalized_unit_multiplicity_contribution_imag": (
                        mp.nstr(mp.im(step), 16)
                    ),
                    "normalized_unit_multiplicity_contribution_abs": (
                        mp.nstr(abs(step), 16)
                    ),
                    "normalized_unit_multiplicity_contribution_phase": (
                        mp.nstr(mp.arg(step), 16)
                    ),
                }
            )
        totals.append(
            {
                "transition_rank": row.transition_rank,
                "prime": row.prime,
                "next_prime": row.next_prime,
                "gap": row.gap,
                "gap_family_mod6": row.gap_family_mod6,
                "transition": row.transition,
                "positive_representative_count": len(gammas),
                "conjugates_included": True,
                "collective_normalized_real_contribution": mp.nstr(
                    collective_real, 16
                ),
                # This is a derived collective projection (2*Re of the
                # complex step, summed over the supplied positive
                # representatives). It is conjugate-symmetric and real by
                # construction, discards phase information, and cannot
                # replace the labelled complex rows in `entries`.
                "projection_kind": "conjugate_symmetric_real_projection",
            }
        )

    primes = list(sp.primerange(2, prime_limit + 1))
    start_prime, end_prime = primes[0], primes[-1]
    for zero_index, gamma in enumerate(gammas, start=1):
        steps = [
            normalized_residue_term(q, gamma)
            - normalized_residue_term(p, gamma)
            for p, q in zip(primes[:-1], primes[1:])
        ]
        step_sum = sum(steps, mp.mpc(0))
        boundary = normalized_residue_term(
            end_prime, gamma
        ) - normalized_residue_term(start_prime, gamma)
        error = step_sum - boundary
        checks.append(
            {
                "zero_index": zero_index,
                "gamma_positive": mp.nstr(gamma, 12),
                "start_prime": start_prime,
                "end_prime": end_prime,
                "step_sum_real": mp.nstr(mp.re(step_sum), 16),
                "step_sum_imag": mp.nstr(mp.im(step_sum), 16),
                "boundary_difference_real": mp.nstr(
                    mp.re(boundary), 16
                ),
                "boundary_difference_imag": mp.nstr(
                    mp.im(boundary), 16
                ),
                "absolute_numeric_error": mp.nstr(abs(error), 8),
                "telescoping_identity_numeric_check": (
                    abs(error) < TELESCOPING_IDENTITY_TOLERANCE
                ),
            }
        )

    return (
        pd.DataFrame(entries),
        pd.DataFrame(totals),
        pd.DataFrame(checks),
    )


def proof_crosswalk() -> pd.DataFrame:
    rows = [
        (
            "checkpoint_33",
            "voiceScaleCharacter_injective",
            "Round26B4VoiceIdentityAnchor.lean",
            "certified",
            "individual voice identity is faithful",
            "does not exhibit the voice on prime occurrences",
            "combinatorial_only",
        ),
        (
            "checkpoint_34",
            "realOrderedBlock_occurrences_prime",
            "Round26B4RealOrderedBlockCarrier.lean",
            "certified",
            "refinement columns use genuine primes",
            "does not attach a zero",
            "combinatorial_only",
        ),
        (
            "checkpoint_34",
            "real_block_change_skeleton_alternates",
            "Round26B4RealOrderedBlockCarrier.lean",
            "certified",
            "non-maintenance families alternate",
            "does not constrain Re rho",
            "combinatorial_only",
        ),
        (
            "checkpoint_34",
            "real_block_imbalance_join",
            "Round26B4RealOrderedBlockCarrier.lean",
            "certified",
            "family imbalance is additive under block join",
            "frequency remains blind to interior order",
            "combinatorial_only",
        ),
        (
            "checkpoint_35",
            "blockZeroContribution",
            "Round26B4RealBlockVoiceExhibition.lean",
            "certified",
            (
                "a block total is, by definition, the boundary difference "
                "of the per-representative complex telescoping term; this "
                "makes the boundary-only theorem degenerate for distinct "
                "canonical prime blocks, since no two such blocks share "
                "both boundary primes"
            ),
            "does not attach a zero",
            "per_representative_complex_telescoping",
        ),
        (
            "checkpoint_35",
            "scale_factor_eq_voiceScaleCharacter",
            "Round26B4RealBlockVoiceExhibition.lean",
            "certified",
            "analytic scale factor equals the voice character",
            "not yet a map between two prime blocks",
            "per_representative_complex_telescoping",
        ),
        (
            "checkpoint_35",
            "blockZeroContribution_join",
            "Round26B4RealBlockVoiceExhibition.lean",
            "certified",
            "zero contribution telescopes under adjacent join",
            "not coupled to grammar imbalance",
            "per_representative_complex_telescoping",
        ),
        (
            "checkpoint_35",
            "blockZeroContribution_step",
            "Round26B4RealBlockVoiceExhibition.lean",
            "certified",
            "interior order is exposed by prime-by-prime refinement increments",
            "no constellation coherence theorem yet",
            "positive_half_labelled_complex_matrix",
        ),
        (
            "existing_series",
            "nontrivial_zero_residue_series_symmetric_convergent",
            "ZetaNontrivialZeroResidueSeriesP4_5.lean",
            "certified",
            "height-truncated constellations converge to the full zero series",
            "does not force critical-line membership",
            "conjugate_symmetric_real_collective_total",
        ),
    ]
    return pd.DataFrame(
        rows,
        columns=[
            "source_stage",
            "theorem_or_definition",
            "lean_file",
            "status",
            "supports",
            "does_not_prove",
            "experimental_object_shape",
        ],
    )


def save_plot(
    output_dir: Path, event_max: int, gammas: list[mp.mpf]
) -> bool:
    try:
        import matplotlib.pyplot as plt
    except ImportError:
        return False

    xs = list(range(2, event_max + 1))
    estimates = [
        float(
            pi_truncated(mp.mpf(x) + mp.mpf("0.5"), gammas)
        )
        for x in xs
    ]
    actual_counts = [int(sp.primepi(x)) for x in xs]
    plt.figure(figsize=(10, 5))
    plt.plot(xs, estimates, label="constellation approximation")
    plt.step(xs, actual_counts, where="post", label="actual prime count")
    plt.xlabel("x")
    plt.ylabel("number of primes <= x")
    plt.title("Truncated reconstruction from supplied zero constellation")
    plt.legend()
    plt.tight_layout()
    plt.savefig(output_dir / "count_comparison.png", dpi=160)
    plt.savefig(output_dir / "count_comparison.svg")
    plt.close()
    return True


def main() -> None:
    args = parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    mp.mp.dps = args.dps

    input_zeros_path = args.input_zeros or (
        args.output_dir / "input_zeros.csv"
    )
    input_zeros_csv_actually_read = input_zeros_path.exists()
    if input_zeros_csv_actually_read:
        zero_rows = read_input_zeros(input_zeros_path)
    else:
        zero_rows = ZERO_ROWS
    gammas = positive_zero_ordinates(zero_rows)

    if args.minimum_constellation_size < 5:
        raise ValueError(
            "minimum experimental constellation size must be >= 5"
        )
    if len(gammas) < args.minimum_constellation_size:
        raise ValueError(
            "input does not yet contain the requested minimum constellation size"
        )

    # Always (re)write input_zeros.csv from the zero set actually used, so
    # the run stays self-describing. When the file already existed and was
    # read, this round-trips it byte-for-byte (same rows, same columns).
    write_input_zeros(input_zeros_path, zero_rows)
    full_counts = count_comparison(gammas, "supplied_constellation")
    full_events = event_rows(args.event_max, gammas)
    grammar = early_grammar_transitions()
    statistics = family_statistics(args.statistics_limits)
    individual = isolated_conjugate_pair_comparison(gammas, args.event_max)
    cumulative = cumulative_constellation_comparison(
        gammas, args.event_max
    )
    matrix, totals, checks = refinement_matrix(
        gammas, args.refinement_prime_limit
    )
    crosswalk = proof_crosswalk()

    write_df(full_counts, args.output_dir / "count_comparison.csv")
    write_df(full_events, args.output_dir / "predicted_events.csv")
    write_df(grammar, args.output_dir / "grammar_transitions.csv")
    write_df(statistics, args.output_dir / "family_statistics.csv")
    write_df(
        individual, args.output_dir / "individual_zero_comparison.csv"
    )
    write_df(
        cumulative,
        args.output_dir / "cumulative_constellation_comparison.csv",
    )
    write_df(
        matrix,
        args.output_dir / "zero_prime_refinement_matrix_positive_half.csv",
    )
    write_df(
        totals, args.output_dir / "constellation_refinement_totals.csv"
    )
    write_df(
        checks, args.output_dir / "refinement_telescoping_checks.csv"
    )
    write_df(crosswalk, args.output_dir / "proof_crosswalk.csv")

    plot_written = (
        save_plot(args.output_dir, args.event_max, gammas)
        if args.plot
        else False
    )

    first_bad = full_events.loc[~full_events["exact"]].iloc[0]
    best = cumulative.sort_values(
        ["exact_initial_prime_event_prefix", "rmse_on_count_bounds"],
        ascending=[False, True],
    ).iloc[0]
    summary = {
        "status": "exploratory_non_probative",
        "strategy_status": "priority_selection_only",
        "minimum_constellation_size_is_experimental_threshold": (
            args.minimum_constellation_size
        ),
        "positive_representatives_available": len(gammas),
        "conjugate_pairs_included": len(gammas),
        "total_zero_terms_in_collective_signal": 2 * len(gammas),
        "first_exact_event_prefix_length": exact_prefix_length(full_events),
        "first_inexact_predicted_event": int(
            first_bad["predicted_event"]
        ),
        "corresponding_actual_prime": int(first_bad["actual_prime"]),
        "first_inexact_event_grammar_admissible": bool(
            first_bad["predicted_event_grammar_admissible"]
        ),
        "best_tested_cumulative_configuration": str(
            best["configuration"]
        ),
        "best_tested_exact_prefix": int(
            best["exact_initial_prime_event_prefix"]
        ),
        "best_tested_rmse": float(best["rmse_on_count_bounds"]),
        "all_tested_nonzero_family_sequences_alternate": bool(
            statistics["nonzero_families_alternate"].all()
        ),
        "maximum_tested_prefix_abs_count2_minus_count4": int(
            statistics[
                "maximum_prefix_abs_count2_minus_count4"
            ].max()
        ),
        "individual_zero_identity_preserved_formally": True,
        "isolated_conjugate_pair_to_prime_assignment_obtained": False,
        "collective_reconstruction_obtained": True,
        "single_block_sees_interior_order": False,
        "boundary_only_theorem_has_distinct_real_block_content": False,
        "refinement_family_exposes_prime_by_prime_order": True,
        "single_complex_zero_alone_tested": False,
        "single_conjugate_pair_tested": True,
        "conjugate_rows_materialized_in_matrix": False,
        "matrix_is_positive_half_only": True,
        "input_zeros_csv_actually_read": input_zeros_csv_actually_read,
        "collective_projection_is_conjugate_symmetric_real": True,
        "collective_projection_can_replace_labelled_table": False,
        "canonical_constellation_definition_proposed": (
            "height-truncated symmetric zero set C_T, with T initially "
            "large enough to contain at least five conjugate pairs"
        ),
        "constellation_coherence_theorem_proved": False,
        "plot_written": plot_written,
    }
    (args.output_dir / "summary.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    print(json.dumps(summary, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
