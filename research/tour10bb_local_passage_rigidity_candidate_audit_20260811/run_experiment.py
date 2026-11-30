#!/usr/bin/env python3
"""E031 / Tour 10BB — audit candidate local passage rigidities.

Purpose
=======
Search for a concrete local property P(i) that is simultaneously:
  1. forced by the canonical prime grammar / labelled zero×prime table;
  2. defined without using zeroHeight or Re(rho) as an input predicate;
  3. true on the five real ON-line controls;
  4. false for reflected OFF-line same-height controls.

This is an EXPERIMENTAL falsification/ranking harness, never a proof premise.
It loads the canonical N=1,000,000 prime census and the certified zeta-zero manifest.
Synthetic OFF controls use beta in {0.49, 0.40, 0.25} and 1-beta at each of the
first five certified heights. Multiplicity is normalized to 1 in the table-value
controls; constant multiplicity factors do not affect the scale slopes tested here.
"""
from __future__ import annotations

import itertools
import json
import math
from collections import Counter
from pathlib import Path
from typing import Any

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PRIME_CENSUS = ROOT / "validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json"
ZERO_MANIFEST = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"
RESULTS = HERE / "RESULTS.json"

STARTING_MAIN_SHA = "dbdba09b5bd90d9c3cbe0aa827af3e24dba268eb"
OFF_BETAS = [0.49, 0.40, 0.25]


def stable_json(data: Any) -> str:
    return json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def load_inputs() -> tuple[np.ndarray, np.ndarray, list[float]]:
    census = json.loads(PRIME_CENSUS.read_text(encoding="utf-8"))
    manifest = json.loads(ZERO_MANIFEST.read_text(encoding="utf-8"))
    primes = np.asarray(census["primes"], dtype=np.int64)
    gaps = np.asarray(census["successive_gaps"], dtype=np.int64)
    assert len(primes) == 1_000_000
    assert len(gaps) == len(primes) - 1
    assert int(primes[-1]) == 15_485_863
    assert manifest["validation_status"]["status"] == "CERTIFIED"
    gammas = [float(z["gamma"]) for z in manifest["zeros"][:5]]
    return primes, gaps, gammas


def coeff(beta: float, gamma: float) -> complex:
    rho = complex(beta, gamma)
    return -1.0 / (rho * (rho + 1.0))


def term(beta: float, gamma: float, x: np.ndarray) -> np.ndarray:
    rho = complex(beta, gamma)
    return coeff(beta, gamma) * np.exp(rho * np.log(x))


def row_steps(beta: float, gamma: float, p: np.ndarray, nidx: np.ndarray) -> np.ndarray:
    values = term(beta, gamma, p)
    return np.diff(values)[nidx]


def relative_difference(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.abs(a - b) / np.maximum(np.maximum(np.abs(a), np.abs(b)), 1e-300)


def mutual_information(x: np.ndarray, y: np.ndarray) -> float:
    n = len(x)
    cx = Counter(x.tolist())
    cy = Counter(y.tolist())
    cxy = Counter(zip(x.tolist(), y.tolist()))
    out = 0.0
    for (a, b), c in cxy.items():
        pab = c / n
        out += pab * math.log(pab / ((cx[a] / n) * (cy[b] / n)))
    return out


def phase_sector_metrics(g1: float, g2: float, p: np.ndarray, nidx: np.ndarray, families: np.ndarray) -> dict[str, Any]:
    phase = np.mod((g2 - g1) * np.log(p[nidx]), 2 * np.pi)
    sector = np.floor(phase / (2 * np.pi / 3)).astype(np.int64)
    mi = mutual_information(sector, families)
    best = 0.0
    best_map: tuple[int, int, int] | None = None
    for perm in itertools.permutations((0, 2, 4)):
        pred = np.asarray([perm[int(s)] for s in sector], dtype=np.int64)
        acc = float(np.mean(pred == families))
        if acc > best:
            best = acc
            best_map = perm
    baseline = max(float(np.mean(families == f)) for f in (0, 2, 4))
    return {
        "mi_nats": mi,
        "best_3sector_accuracy": best,
        "best_mapping": list(best_map or ()),
        "majority_family_baseline": baseline,
    }


def regression_step_ratio(a: np.ndarray, b: np.ndarray, p: np.ndarray, nidx: np.ndarray,
                          families: np.ndarray, sample_size: int) -> dict[str, float]:
    valid = np.flatnonzero(nidx >= 100)
    positions = np.linspace(valid[0], valid[-1], sample_size, dtype=np.int64)
    y = np.log(np.abs(a[positions]) / np.abs(b[positions]))
    logp = np.log(p[nidx[positions]])
    f = families[positions]
    X = np.column_stack([
        np.ones(sample_size),
        logp,
        (f == 2).astype(float),
        (f == 4).astype(float),
    ])
    coef = np.linalg.lstsq(X, y, rcond=None)[0]
    resid = y - X @ coef
    return {
        "intercept": float(coef[0]),
        "log_prime_slope": float(coef[1]),
        "family2_effect": float(coef[2]),
        "family4_effect": float(coef[3]),
        "residual_sd": float(np.std(resid)),
    }


def row_steps_subset(beta: float, gamma: float, p: np.ndarray, nidx: np.ndarray,
                     positions: np.ndarray) -> np.ndarray:
    n = nidx[positions]
    rho = complex(beta, gamma)
    c = coeff(beta, gamma)
    t0 = c * np.exp(rho * np.log(p[n]))
    t1 = c * np.exp(rho * np.log(p[n + 1]))
    return t1 - t0


def main() -> None:
    primes_i, gaps_i, gammas = load_inputs()
    p = primes_i.astype(np.float64)
    nidx = np.arange(2, len(primes_i) - 1, dtype=np.int64)
    families = (gaps_i[nidx] % 6).astype(np.int64)
    family_counts = {str(f): int(np.sum(families == f)) for f in (0, 2, 4)}
    assert set(np.unique(families).tolist()) == {0, 2, 4}

    # True ON-line row steps for the five certified zeros.
    true_steps = [row_steps(0.5, g, p, nidx) for g in gammas]

    # C2 — row-entry equality: should NOT be used as normal passage law.
    c2_pairs: dict[str, Any] = {}
    change = families != 0
    for j in range(4):
        rel = relative_difference(true_steps[j], true_steps[j + 1])
        c2_pairs[f"z{j+1}-z{j+2}"] = {
            "min_relative_difference_on_2_4": float(rel[change].min()),
            "near_equal_1e-12_on_2_4": int(np.sum(rel[change] < 1e-12)),
        }

    # C3 — grammarVoice equality. Weight 0 masks EVERY row on family 0; 2/4 exposes
    # differences for ordinary ON rows and synthetic OFF rows alike.
    weights = np.where(families == 4, 1.0, np.where(families == 2, -1.0, 0.0))
    off_left = row_steps(0.4, gammas[1], p, nidx)
    off_right = row_steps(0.6, gammas[1], p, nidx)

    def weighted_equal_counts(a: np.ndarray, b: np.ndarray) -> dict[str, list[int]]:
        va, vb = weights * a, weights * b
        eq = np.abs(va - vb) <= 1e-12 * np.maximum(1.0, np.maximum(np.abs(va), np.abs(vb)))
        return {str(f): [int(eq[families == f].sum()), int(np.sum(families == f))] for f in (0, 2, 4)}

    c3_on = weighted_equal_counts(true_steps[0], true_steps[1])
    c3_off = weighted_equal_counts(off_left, off_right)

    # Raw residue norm ratio, useful only as a detector/ranking control.
    raw_on = np.abs(term(0.5, gammas[0], p[nidx])) / np.abs(term(0.5, gammas[1], p[nidx]))
    raw_off = np.abs(term(0.4, gammas[1], p[nidx])) / np.abs(term(0.6, gammas[1], p[nidx]))

    family_first_last = []
    for f in (0, 2, 4):
        idx = np.flatnonzero(families == f)
        family_first_last.append({
            "family": f,
            "count": int(len(idx)),
            "first_n": int(nidx[idx[0]]),
            "last_n": int(nidx[idx[-1]]),
            "on_ratio_factor_last_over_first": float(raw_on[idx[-1]] / raw_on[idx[0]]),
            "off_ratio_factor_last_over_first": float(raw_off[idx[-1]] / raw_off[idx[0]]),
        })

    patterns4 = [tuple(map(int, families[i:i + 4])) for i in range(len(families) - 3)]
    top_patterns = Counter(patterns4).most_common(6)
    top_pattern_metrics = []
    for pat, count in top_patterns:
        positions = [i for i, x in enumerate(patterns4) if x == pat]
        first, last = positions[0], positions[-1]
        top_pattern_metrics.append({
            "pattern": list(pat),
            "count": int(count),
            "first_n": int(nidx[first]),
            "last_n": int(nidx[last]),
            "on_ratio_factor_last_over_first": float(raw_on[last] / raw_on[first]),
            "off_ratio_factor_last_over_first": float(raw_off[last] / raw_off[first]),
        })

    # C5a — simple phase sector does not encode family.
    phase_metrics = []
    for j in range(4):
        m = phase_sector_metrics(gammas[j], gammas[j + 1], p, nidx, families)
        m["pair"] = f"z{j+1}-z{j+2}"
        phase_metrics.append(m)

    # C5b — strongest natural finite-state character bridge:
    # state r in {1,5} -> exp(2πir/6); transition is target_out / target_in.
    # Passage character is evaluated on the actual prime scale increment log(p[n+1]/p[n]).
    scale_increment = np.log(p[nidx + 1] / p[nidx])
    state_left = (primes_i[nidx] % 6).astype(np.int64)
    state_right = (primes_i[nidx + 1] % 6).astype(np.int64)
    transition_root = np.exp(2j * np.pi * (state_right - state_left) / 6)
    root_metrics = []
    for j in range(4):
        passage_character = np.exp(1j * (gammas[j + 1] - gammas[j]) * scale_increment)
        dist = np.abs(passage_character - transition_root)
        root_metrics.append({
            "pair": f"z{j+1}-z{j+2}",
            "min_distance": float(dist.min()),
            "median_distance": float(np.median(dist)),
            "exact_match_1e-12_count": int(np.sum(dist < 1e-12)),
            "near_match_1e-6_count": int(np.sum(dist < 1e-6)),
        })

    # C6 — passage-character unitarity. Definition can avoid zeroHeight/Re;
    # numerical truth cleanly distinguishes the chosen ON/OFF controls, but this does
    # NOT show that prime grammar forces it.
    unitary_on = []
    for j in range(4):
        passage_character = np.exp(1j * (gammas[j + 1] - gammas[j]) * np.log(p[nidx]))
        mod = np.abs(passage_character)
        unitary_on.append({
            "pair": f"z{j+1}-z{j+2}",
            "max_abs_modulus_minus_one": float(np.max(np.abs(mod - 1.0))),
        })
    unitary_off = []
    for beta in OFF_BETAS:
        exponent = 1.0 - 2.0 * beta
        mod = np.exp(exponent * np.log(p[nidx]))
        unitary_off.append({
            "beta": beta,
            "first_modulus": float(mod[0]),
            "last_modulus": float(mod[-1]),
            "min_abs_modulus_minus_one": float(np.min(np.abs(mod - 1.0))),
            "max_modulus": float(mod.max()),
        })

    # C7 — does family explain the table-step detector after scale is included?
    regression_on = regression_step_ratio(true_steps[0], true_steps[1], p, nidx, families, 100_000)
    regression_off = regression_step_ratio(off_left, off_right, p, nidx, families, 100_000)

    # Stress 3 betas × 5 certified heights with a deterministic 20k-column sample.
    valid = np.flatnonzero(nidx >= 100)
    positions = np.linspace(valid[0], valid[-1], 20_000, dtype=np.int64)
    logp = np.log(p[nidx[positions]])
    f = families[positions]
    X = np.column_stack([np.ones(len(positions)), logp, (f == 2), (f == 4)])
    stress_rows = []
    for beta in OFF_BETAS:
        for j, gamma in enumerate(gammas, start=1):
            a = row_steps_subset(beta, gamma, p, nidx, positions)
            b = row_steps_subset(1.0 - beta, gamma, p, nidx, positions)
            y = np.log(np.abs(a) / np.abs(b))
            coef = np.linalg.lstsq(X, y, rcond=None)[0]
            resid = y - X @ coef
            stress_rows.append({
                "beta": beta,
                "gamma_index": j,
                "log_prime_slope": float(coef[1]),
                "expected_scale_slope": float(2.0 * beta - 1.0),
                "family2_effect": float(coef[2]),
                "family4_effect": float(coef[3]),
                "residual_sd": float(np.std(resid)),
            })

    out = {
        "experiment_id": "E031",
        "name": "Tour 10BB local passage rigidity candidate audit",
        "starting_main_sha": STARTING_MAIN_SHA,
        "proof_premise": False,
        "inputs": {
            "prime_census": str(PRIME_CENSUS.relative_to(ROOT)),
            "zero_manifest": str(ZERO_MANIFEST.relative_to(ROOT)),
            "prime_count": int(len(primes_i)),
            "last_prime": int(primes_i[-1]),
            "transitions_tested": int(len(nidx)),
            "family_counts": family_counts,
            "gammas": [format(g, ".17g") for g in gammas],
            "off_betas": OFF_BETAS,
        },
        "C1_prime_labels_only": {
            "verdict": "REJECT_AS_P",
            "reason": "prime labels are row-independent and do not read the zero-passage value",
        },
        "C2_row_entry_equality": {
            "verdict": "REJECT_FALSE_POSITIVES_ON_ON_LINE",
            "on_adjacent_pairs": c2_pairs,
        },
        "C3_grammarVoice_equality": {
            "verdict": "REJECT_MASK_OR_FALSE_POSITIVES",
            "on_z1_z2_equal_count_over_total_by_family": c3_on,
            "off_beta_0_40_0_60_equal_count_over_total_by_family": c3_off,
        },
        "C4_pattern_recurrence_forces_row_ratio": {
            "verdict": "REJECT_FOR_TESTED_FORM",
            "family_first_last": family_first_last,
            "top_length4_patterns": top_pattern_metrics,
            "historical_10AK": "3000/3000 tested repeated local contexts violated ratio equality",
        },
        "C5_phase_transition_coupling": {
            "verdict": "REJECT_FULL_CHARACTER_COUPLING",
            "phase_sector_vs_family": phase_metrics,
            "canonical_mod6_root_transition": root_metrics,
        },
        "C6_passage_character_unitarity": {
            "verdict": "DETECTOR_PASSES_TESTS_BUT_NOT_PRIME_FORCED",
            "on_adjacent_pairs": unitary_on,
            "off_controls": unitary_off,
            "warning": "must be anti-circularly classified before any theorem uses it as a premise",
        },
        "C7_table_step_norm_ratio": {
            "verdict": "DETECTS_OFFLINE_BUT_SCALE_DOMINATES_GRAMMAR",
            "regression_100k_even_sample": {
                "on_z1_z2": regression_on,
                "off_beta_0_40_0_60_gamma2": regression_off,
            },
            "stress_15_off_controls_20k_sample": stress_rows,
        },
        "survivor": {
            "status": "OPEN",
            "description": "a row-sensitive prime/grammar admissibility law constraining table values, not row equality, direct gap positivity, character unitarity, or scale recurrence",
        },
    }
    RESULTS.write_text(stable_json(out), encoding="utf-8")
    print(stable_json(out))


if __name__ == "__main__":
    main()
