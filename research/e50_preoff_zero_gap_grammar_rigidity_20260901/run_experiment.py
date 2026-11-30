#!/usr/bin/env python3
"""E50 — finite audit of pre-OFF zero-gap grammatical rigidity.

Experiment only. Never a Lean premise and never a proof of RH.

Reuses the historical E036/E037 vertical phase grammar:
  theta(gamma)/pi = q+r, q=floor(theta/pi), 0<=r<1,
with state q mod 2 and family 2/4/0 from the directed binary transition.

For the first 15 and 100 true zero ordinates we test all genuine consecutive
passages, then inject one same-height duplicate into each passage. We measure:
real DeltaGamma, full phase-lift order, finite 2/4 family/pattern structure,
E036 density-offset rule, two-prime passage signature, and Tour differential span.
"""
from __future__ import annotations

import json
import math
from collections import Counter
from pathlib import Path

import mpmath as mp

mp.mp.dps = 60


def fields(gammas):
    tau = [mp.siegeltheta(g) / mp.pi for g in gammas]
    q = [int(mp.floor(t)) for t in tau]
    r = [t - mp.floor(t) for t in tau]
    state = [x % 2 for x in q]
    dg = [gammas[i + 1] - gammas[i] for i in range(len(gammas) - 1)]
    dq = [q[i + 1] - q[i] for i in range(len(q) - 1)]
    dr = [r[i + 1] - r[i] for i in range(len(r) - 1)]
    family = []
    for a, b in zip(state[:-1], state[1:]):
        if a == b:
            family.append(0)
        elif (a, b) == (1, 0):
            family.append(2)
        else:
            family.append(4)
    return tau, q, r, state, dg, dq, dr, family


def density_rule(gammas):
    _, q, r, _, _, _, _, _ = fields(gammas)
    e = [q[i] - ((i + 1) - 2) for i in range(len(q))]
    outside = sum(abs(x) > 1 for x in e)
    plus = sum(e[i] == 1 and not (r[i] < mp.mpf('0.25')) for i in range(len(e)))
    minus = sum(e[i] == -1 and not (r[i] > mp.mpf('0.75')) for i in range(len(e)))
    return e, outside + plus + minus


def words(seq, width):
    return [tuple(seq[i:i + width]) for i in range(len(seq) - width + 1)]


def sample(n):
    gammas = [mp.im(mp.zetazero(i)) for i in range(1, n + 1)]
    _, q, _, _, dg, dq, dr, family = fields(gammas)
    e, density_viol = density_rule(gammas)

    two_scale_dist = []
    tower_span = []
    for d in dg:
        s2 = mp.e ** (1j * d * mp.log(2))
        s3 = mp.e ** (1j * d * mp.log(3))
        two_scale_dist.append(max(abs(s2 - 1), abs(s3 - 1)))
        tower_span.append((d / mp.pi) * mp.log(mp.mpf(3) / 2))

    controls = []
    for j in range(n - 1):
        injected = gammas[:j + 1] + [gammas[j]] + gammas[j + 1:]
        _, _, _, _, dg2, dq2, dr2, fam2 = fields(injected)
        _, density_viol2 = density_rule(injected)
        lex_viol = sum((dq2[k] < 0) or (dq2[k] == 0 and dr2[k] <= 0)
                       for k in range(len(dq2)))
        identity = 0
        zero_tour = 0
        for d in dg2:
            s2 = mp.e ** (1j * d * mp.log(2))
            s3 = mp.e ** (1j * d * mp.log(3))
            identity += int(abs(s2 - 1) < mp.mpf('1e-40') and abs(s3 - 1) < mp.mpf('1e-40'))
            zero_tour += int(abs((d / mp.pi) * mp.log(mp.mpf(3) / 2)) < mp.mpf('1e-40'))
        pattern_break = {}
        for width in range(1, 9):
            base = set(words(family, width))
            pattern_break[str(width)] = sum(w not in base for w in words(fam2, width))
        controls.append({
            'passage_1_based': j + 1,
            'null_gap_count': sum(d == 0 for d in dg2),
            'phase_lift_violations': lex_viol,
            'family0_count': sum(x == 0 for x in fam2),
            'density_rule_violations': density_viol2,
            'identity_two_scale_passages': identity,
            'zero_tour_spans': zero_tour,
            'novel_pattern_windows': pattern_break,
        })

    return {
        'zero_count': n,
        'passage_count': n - 1,
        'first_gamma': str(gammas[0]),
        'last_gamma': str(gammas[-1]),
        'real_zero_gaps': {
            'all_positive': all(d > 0 for d in dg),
            'min': str(min(dg)), 'max': str(max(dg)),
        },
        'phase_lift': {
            'q_start': q[0], 'q_end': q[-1],
            'dq_counts': dict(Counter(map(str, dq))),
            'lexicographic_violations': sum((dq[k] < 0) or (dq[k] == 0 and dr[k] <= 0)
                                            for k in range(len(dq))),
            'family_counts': dict(Counter(map(str, family))),
            'strict_2_4_alternation': all(x in (2, 4) for x in family)
                and all(a != b for a, b in zip(family, family[1:])),
        },
        'density_offset': {
            'e_counts': dict(Counter(map(str, e))),
            'baseline_rule_violations': density_viol,
        },
        'two_scale_signature': {
            'all_nonidentity': all(x > mp.mpf('1e-30') for x in two_scale_dist),
            'min_max_distance_to_identity': float(min(two_scale_dist)),
        },
        'tower_scale_2_to_3': {
            'all_differential_spans_positive': all(x > 0 for x in tower_span),
            'min_span': float(min(tower_span)),
        },
        'same_height_duplicate_injection': {
            'passages_tested': len(controls),
            'all_create_one_null_gap': all(x['null_gap_count'] == 1 for x in controls),
            'all_break_phase_lift_order': all(x['phase_lift_violations'] > 0 for x in controls),
            'all_create_family0': all(x['family0_count'] > 0 for x in controls),
            'all_break_density_rule': all(x['density_rule_violations'] > 0 for x in controls),
            'all_create_identity_two_scale_passage': all(x['identity_two_scale_passages'] > 0 for x in controls),
            'all_create_zero_tour_span': all(x['zero_tour_spans'] > 0 for x in controls),
            'patterns_width_1_to_8_all_break': {
                str(w): all(x['novel_pattern_windows'][str(w)] > 0 for x in controls)
                for w in range(1, 9)
            },
            'rows': controls,
        },
    }


def main():
    out = {
        'experiment': 'E50 pre-OFF zero-gap grammatical rigidity finite audit',
        'date': '2026-09-01',
        'claim_boundary': {
            'experiment_only': True,
            'universal_mathematical_proof': False,
            'lean_premise': False,
            'rh_claim': False,
        },
        'sample_15': sample(15),
        'sample_100': sample(100),
        'historical_controls': {
            'E036': 'research/tour10bi_zero_height_phase_grammar_20260812/RESULTS.json',
            'E037': 'research/tour10bj_signal_density_lifted_rigidity_20260812/RESULTS.json',
            'duplicate_200': 'research/pair_first_reflected_system_20260820/e036_duplicate_results.json',
        },
        'interpretation': {
            'finite_implication': 'On 15 and 100 real zeros, every tested genuine passage satisfies the frozen phase/density/Tour structure and has DeltaGamma>0; every same-height duplicate injection breaks that structure.',
            'important_limit': 'Deltaq=1 and 2/4-only are NOT universal; E036/1000 has legitimate Deltaq=0,2,3. The stronger object is the complete (q,r) phase lift plus density/order and lossless passage signatures.',
            'universal_target': 'derive from canonical grammar/density plus prime/von-Mangoldt rigidity that a genuine successive zero passage cannot be the identity passage of the complete vertical carrier.',
        },
    }
    target = Path(__file__).with_name('RESULTS.json')
    target.write_text(json.dumps(out, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(json.dumps({
        '15': out['sample_15']['same_height_duplicate_injection']['all_break_phase_lift_order'],
        '100': out['sample_100']['same_height_duplicate_injection']['all_break_phase_lift_order'],
    }, indent=2))


if __name__ == '__main__':
    main()
