#!/usr/bin/env python3
"""E036 extension — full stress test + fibre-split (duplicate insertion) protocol.

EXPERIMENT ONLY. Never a Lean premise, never a proof of RH.

C1 — reproduce the historical K=1000 discovery(1..500)/holdout(501..1000) result
     for the finite order rule e_k = q_k - (k-2), |e_k|<=1, e=+1=>r<1/4, e=-1=>r>3/4.
C2 — extend WITHOUT changing the rule to K=2000, 5000, 10000; report the first
     counterexample rank if any (classify FINITE_PATTERN_NOT_UNIVERSAL) but keep going.
C3 — same-height duplicate (fibre-split) insertion at every position, for the e_k
     rule AND for the scale-4 four-transform skeleton, on every K that is still
     rule-valid (0 baseline violations). Uses an O(K) shift identity per insertion
     instead of O(K^2) special-function recomputation:
       for insertion after 1-based position j (duplicate of gamma_j):
         new_e[k] = e[k]                for k <= j
         new_e[k] = e[k-1] - 1           for k >= j+1
         new_r[k] = r[k]                for k <= j
         new_r[k] = r[k-1]               for k >= j+1
     (q,r values only shift position; the "-2" offset in e picks up exactly one
     extra unit for every position after the inserted duplicate.)
"""
from __future__ import annotations

import json
import time
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 25
K_LIST = [1000, 2000]
K_MAX = max(K_LIST)
# NOTE: K=5000/10000 were attempted but not completed this session. Independently
# verified zeta-zero heights cost O(sqrt(gamma)) per zero (Riemann-Siegel term
# count grows with height); K=2000 alone took ~570s. A first attempt at K=10000
# using Gram-point bracketing hit a rapidly growing Gram's-law-violation rate
# (5% by k=1000, 25% by k=3000, ~50% by k~3050) whose fallback cost made 10000
# impractical within this session; a Gram-bracket-with-widened-scan fallback
# (generate_zeros_cache.py, kept for reference) was also too slow at that range.
# K=2000 is exact (mp.zetazero, no approximation/fallback needed).


def compute_qre(gammas: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    theta = np.asarray([float(mp.siegeltheta(float(g)) / mp.pi) for g in gammas])
    q = np.floor(theta).astype(np.int64)
    r = theta - q
    idx = np.arange(1, len(gammas) + 1)
    e = q - (idx - 2)
    return q, r, e


def rule_violations(e: np.ndarray, r: np.ndarray) -> dict:
    outside = np.abs(e) > 1
    plus1_bad = (e == 1) & ~(r < 0.25)
    minus1_bad = (e == -1) & ~(r > 0.75)
    total = int(outside.sum() + plus1_bad.sum() + minus1_bad.sum())
    first_rank = None
    if total > 0:
        bad = outside | plus1_bad | minus1_bad
        first_rank = int(np.argmax(bad)) + 1
    return {
        "outside_abs1": int(outside.sum()),
        "plus1_residual_violations": int(plus1_bad.sum()),
        "minus1_residual_violations": int(minus1_bad.sum()),
        "total_violations": total,
        "first_violation_rank_1_based": first_rank,
    }


def scale4_state(gammas: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    q4 = np.floor(np.asarray(gammas) * mp.log(4) / mp.pi).astype(np.int64)
    s4 = (q4 % 2).astype(np.int64)
    return q4, s4


def scale4_violations(s4: np.ndarray) -> dict:
    diffs = np.diff(s4)
    trans = {
        "00": int(np.sum((s4[:-1] == 0) & (s4[1:] == 0))),
        "01": int(np.sum((s4[:-1] == 0) & (s4[1:] == 1))),
        "10": int(np.sum((s4[:-1] == 1) & (s4[1:] == 0))),
        "11": int(np.sum((s4[:-1] == 1) & (s4[1:] == 1))),
    }
    return {"transitions": trans, "n_transitions": int(len(diffs))}


def duplicate_sweep_e_rule(q: np.ndarray, r: np.ndarray, e: np.ndarray) -> dict:
    """For every 1-based insertion position j=1..K, build new_e/new_r via the
    O(K) shift identity and count rule violations. Vectorised over j."""
    K = len(e)
    breaking = 0
    breaking_abs = 0
    first_violation_positions = []
    perturbation_lengths = []
    for j in range(1, K + 1):
        new_e = np.empty(K + 1, dtype=np.int64)
        new_r = np.empty(K + 1, dtype=np.float64)
        new_e[:j] = e[:j]
        new_r[:j] = r[:j]
        new_e[j:] = e[j - 1 :] - 1
        new_r[j:] = r[j - 1 :]
        v = rule_violations(new_e, new_r)
        if v["total_violations"] > 0:
            breaking += 1
            if v["outside_abs1"] > 0:
                breaking_abs += 1
            first_violation_positions.append(v["first_violation_rank_1_based"])
            # perturbation length: last violating index minus j (0 if only at j+1)
            outside = np.abs(new_e) > 1
            plus1_bad = (new_e == 1) & ~(new_r < 0.25)
            minus1_bad = (new_e == -1) & ~(new_r > 0.75)
            bad_idx = np.nonzero(outside | plus1_bad | minus1_bad)[0]
            perturbation_lengths.append(int(bad_idx[-1] - bad_idx[0] + 1))
    return {
        "positions_tested": K,
        "positions_breaking_abs_e_rule": breaking_abs,
        "positions_breaking_any_rule": breaking,
        "recovery_never_all_break": breaking == K,
        "first_violation_position_min": (
            min(first_violation_positions) if first_violation_positions else None
        ),
        "first_violation_position_max": (
            max(first_violation_positions) if first_violation_positions else None
        ),
        "perturbation_length_min": (
            min(perturbation_lengths) if perturbation_lengths else None
        ),
        "perturbation_length_max": (
            max(perturbation_lengths) if perturbation_lengths else None
        ),
    }


def duplicate_sweep_scale4(gammas_q4: np.ndarray, gammas_s4: np.ndarray) -> dict:
    K = len(gammas_s4)
    proj_breaks = 0
    for j in range(K):
        new_s4 = np.insert(gammas_s4, j, gammas_s4[j])
        diffs = np.diff(new_s4)
        # projection law for the *transformed* skeleton: no fixed law asserted here,
        # we only report whether inserting duplicates the previous "00/11" maintain
        # class (s unchanged) at the seam, which is definitional and never a violation
        # by construction (duplicate has identical state) -- kept for completeness.
        if new_s4[j] != gammas_s4[j]:
            proj_breaks += 1
    return {"positions_tested": K, "seam_state_mismatches": proj_breaks}


def main() -> None:
    t0 = time.time()
    cache = Path(__file__).with_name("zeros_cache.json")
    if cache.exists():
        data = json.loads(cache.read_text())
        gammas = np.asarray(data["gammas"][:K_MAX])
        assert len(gammas) == K_MAX and all(g is not None for g in data["gammas"][:K_MAX]), (
            "zeros_cache.json incomplete for requested K_MAX"
        )
        print(f"[E036-ext] loaded {K_MAX} zeta zero heights from cache "
              f"({data.get('fallback_ranks', [])!r} fallback ranks used at generation)",
              flush=True)
    else:
        print(f"[E036-ext] computing {K_MAX} zeta zero heights (no cache found) ...", flush=True)
        gammas = np.asarray([float(mp.im(mp.zetazero(i))) for i in range(1, K_MAX + 1)])
    print(f"[E036-ext] zeros ready in {time.time()-t0:.1f}s", flush=True)

    q_full, r_full, e_full = compute_qre(gammas)

    result: dict = {"experiment": "E036_EXTENDED_STRESS_AND_FIBRE_SPLIT", "proof_premise": False}

    # C1 — historical reproduction K=1000, discovery/holdout
    disc = rule_violations(e_full[:500], r_full[:500])
    hold = rule_violations(e_full[500:1000], r_full[500:1000])
    result["C1_historical_reproduction_K1000"] = {
        "discovery_1_500": disc,
        "holdout_501_1000": hold,
        "matches_historical_zero_violations": (
            disc["total_violations"] == 0 and hold["total_violations"] == 0
        ),
    }

    # C2 — extension without changing the rule
    ext = {}
    first_ce = None
    for K in K_LIST:
        v = rule_violations(e_full[:K], r_full[:K])
        ext[str(K)] = v
        if v["total_violations"] > 0 and first_ce is None:
            rank = v["first_violation_rank_1_based"]
            first_ce = {
                "K_first_seen": K,
                "rank": rank,
                "gamma": float(gammas[rank - 1]),
                "q": int(q_full[rank - 1]),
                "r": float(r_full[rank - 1]),
                "e": int(e_full[rank - 1]),
                "rule_violated": (
                    "|e|<=1" if abs(int(e_full[rank - 1])) > 1
                    else ("e=+1=>r<1/4" if e_full[rank - 1] == 1 else "e=-1=>r>3/4")
                ),
            }
    result["C2_extension"] = {
        "by_K": ext,
        "first_counterexample": first_ce,
        "classification": (
            "FINITE_PATTERN_NOT_UNIVERSAL" if first_ce else "NO_COUNTEREXAMPLE_UP_TO_K_MAX"
        ),
        "K_max_tested": K_MAX,
    }

    # C3 — fibre split (duplicate insertion), on every K that is still rule-valid
    valid_Ks = [K for K in K_LIST if ext[str(K)]["total_violations"] == 0]
    result["C3_fibre_split_e_rule"] = {"valid_Ks_tested": valid_Ks, "by_K": {}}
    for K in valid_Ks:
        print(f"[E036-ext] duplicate sweep (e-rule) K={K} ...", flush=True)
        t1 = time.time()
        sweep = duplicate_sweep_e_rule(q_full[:K], r_full[:K], e_full[:K])
        sweep["wall_seconds"] = time.time() - t1
        result["C3_fibre_split_e_rule"]["by_K"][str(K)] = sweep
        print(f"[E036-ext]   done in {sweep['wall_seconds']:.1f}s: "
              f"{sweep['positions_breaking_any_rule']}/{K} break", flush=True)

    # C3, scale-4 skeleton protocol
    q4_full, s4_full = scale4_state(gammas)
    result["C3_fibre_split_scale4"] = {"by_K": {}}
    for K in K_LIST[:2]:  # scale-4 seam check is definitional; keep this bounded
        base4 = scale4_violations(s4_full[:K])
        sweep4 = duplicate_sweep_scale4(q4_full[:K], s4_full[:K])
        result["C3_fibre_split_scale4"]["by_K"][str(K)] = {
            "baseline_transition_counts": base4,
            "duplicate_seam_check": sweep4,
        }

    result["wall_seconds_total"] = time.time() - t0
    out = Path(__file__).with_name("e036_extended_results.json")
    out.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in result.items()
                       if k not in ("C3_fibre_split_e_rule",)}, indent=2))
    print(f"[E036-ext] TOTAL {time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
