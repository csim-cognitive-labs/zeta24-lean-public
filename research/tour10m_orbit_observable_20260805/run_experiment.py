#!/usr/bin/env python3
"""Tour 10M — minimal experiment on ORBIT CONTRIBUTIONS.

Single local proposition: is there an exact, stable, canonical difference between the
orbit contributions of the FIXED orbits of the known true zeros and those of REFLECTED
OFF-LINE PAIRS fabricated only as negative controls?

This experiment is about orbit contributions. It is NOT about any assignment of members
to prime positions.

Only parameter-free canonical predicates are tested. No score, no correlation, no
threshold, no invented functional. Every verdict is a first exact difference.
"""
from __future__ import annotations

import json
import subprocess
import time
from pathlib import Path
from typing import Any

from mpmath import mp, mpc, mpf, power

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
ZERO_MANIFEST = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"

EVENT_LIMIT = 47            # exactly recovered domain
PRECISIONS = [80, 160]      # stability control
PLACEMENTS = ["0.25", "0.40", "0.49"]
ZERO_SAMPLE = 20            # first heights of the certified manifest


def primes_upto_count(count: int) -> list[int]:
    out: list[int] = []
    n = 2
    while len(out) < count:
        if all(n % q for q in out if q * q <= n):
            out.append(n)
        n += 1
    return out


def load_certified_gammas() -> list[str]:
    manifest = json.loads(ZERO_MANIFEST.read_text(encoding="utf-8"))
    if manifest["K"] != 100 or manifest["validation_status"]["status"] != "CERTIFIED":
        raise SystemExit("100-zero manifest is not certified")
    return [row["gamma"] for row in manifest["zeros"]]


def residue_term(x: int, sigma: mpf, gamma: mpf) -> mpc:
    """The exact individual term of the explicit formula, multiplicity one:
    -(x ** rho) / (rho * (rho + 1))."""
    rho = mpc(sigma, gamma)
    return -power(mpf(x), rho) / (rho * (rho + 1))


def step_contribution(p_left: int, p_right: int, sigma: mpf, gamma: mpf) -> mpc:
    return residue_term(p_right, sigma, gamma) - residue_term(p_left, sigma, gamma)


def fixed_orbit_contribution(p_left: int, p_right: int, gamma: mpf) -> mpc:
    """A member on the critical line is its own reflection: the orbit is a singleton."""
    return step_contribution(p_left, p_right, mpf(1) / 2, gamma)


def pair_orbit_contribution(p_left: int, p_right: int, gamma: mpf, beta: mpf) -> mpc:
    """A member off the critical line and its reflection, at the SAME height."""
    return (step_contribution(p_left, p_right, beta, gamma)
            + step_contribution(p_left, p_right, 1 - beta, gamma))


# ------------------------------------------------- canonical parameter-free predicates
# Each predicate is a property of a complex number requiring NO free parameter and NO
# arbitrary choice. These are the only canonical readouts available on a contribution.

def predicates(z: mpc, tol: mpf) -> dict[str, bool]:
    return {
        "est_nul": abs(z) < tol,
        "est_reel": abs(z.imag) < tol,
        "est_imaginaire_pur": abs(z.real) < tol,
        "partie_reelle_positive": z.real > 0,
        "partie_imaginaire_positive": z.imag > 0,
    }


def run_at_precision(prec: int, gammas: list[str]) -> dict[str, Any]:
    mp.dps = prec
    tol = mpf(10) ** (-(prec // 2))
    primes = primes_upto_count(EVENT_LIMIT + 2)

    names = list(predicates(mpc(1, 1), tol).keys())
    # For each predicate and each transition, record whether it SEPARATES the two
    # classes exactly: true for every fixed orbit and false for every fabricated pair,
    # or the reverse. A separator must be exact, with no exception.
    separators: list[dict[str, Any]] = []
    for k in range(EVENT_LIMIT):
        pl, pr = primes[k], primes[k + 1]
        fixed_vals = [
            predicates(fixed_orbit_contribution(pl, pr, mpf(g)), tol)
            for g in gammas[:ZERO_SAMPLE]
        ]
        pair_vals = []
        for placement in PLACEMENTS:
            beta = mpf(placement)
            for g in gammas[:ZERO_SAMPLE]:
                pair_vals.append(
                    predicates(pair_orbit_contribution(pl, pr, mpf(g), beta), tol))
        for name in names:
            f = {v[name] for v in fixed_vals}
            p = {v[name] for v in pair_vals}
            if len(f) == 1 and len(p) == 1 and f != p:
                separators.append({
                    "transition": k, "predicat": name,
                    "valeur_orbites_fixes": list(f)[0],
                    "valeur_paires_fabriquees": list(p)[0],
                })

    # A separator must also be STABLE across every transition of the exact domain to be
    # canonical rather than accidental: record which predicates separate everywhere.
    everywhere = sorted({
        name for name in names
        if all(any(s["transition"] == k and s["predicat"] == name for s in separators)
               for k in range(EVENT_LIMIT))
    })
    return {
        "precision": prec,
        "separateurs_par_transition": separators,
        "predicats_separant_partout": everywhere,
        "premiere_transition_sans_separateur": next(
            (k for k in range(EVENT_LIMIT)
             if not any(s["transition"] == k for s in separators)), None),
    }


def main() -> int:
    started = time.time()
    gammas = load_certified_gammas()
    runs = [run_at_precision(prec, gammas) for prec in PRECISIONS]

    stable = sorted(set.intersection(*[set(r["predicats_separant_partout"]) for r in runs]))
    if len(stable) == 1:
        decision = "A_OBSERVABLE_CANONIQUE_EXACT_ET_STABLE"
    elif len(stable) > 1:
        decision = "B_PLUSIEURS_OBSERVABLES_POSSIBLES"
    else:
        decision = "C_AUCUN_OBSERVABLE_CANONIQUE_EXACT"

    summary = {
        "DOMAINE_EXACT_RETROUVE_POSITIONS": EVENT_LIMIT,
        "HAUTEURS_UTILISEES": ZERO_SAMPLE,
        "PLACEMENTS_HORS_LIGNE_FABRIQUES": PLACEMENTS,
        "PRECISIONS": PRECISIONS,
        "PREDICATS_CANONIQUES_TESTES": [
            "est_nul", "est_reel", "est_imaginaire_pur",
            "partie_reelle_positive", "partie_imaginaire_positive",
        ],
        "PREDICATS_SEPARANT_PARTOUT_ET_STABLES": stable,
        "PREMIERE_TRANSITION_SANS_SEPARATEUR": {
            str(r["precision"]): r["premiere_transition_sans_separateur"] for r in runs
        },
        "NOMBRE_DE_SEPARATEURS_PONCTUELS": {
            str(r["precision"]): len(r["separateurs_par_transition"]) for r in runs
        },
        "DECISION": decision,
        "RIEMANN_HYPOTHESIS_PROVED": False,
        "TERMINAL_THEOREM_EVALUATION": "NOT_RUN",
    }

    (HERE / "runs.json").write_text(
        json.dumps(runs, ensure_ascii=False, indent=2, sort_keys=True, default=str) + "\n",
        encoding="utf-8", newline="\n")
    (HERE / "summary.json").write_text(
        json.dumps(summary, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8", newline="\n")
    (HERE / "runtime.json").write_text(
        json.dumps({
            "seconds": round(time.time() - started, 3),
            "head": subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
        }, indent=2) + "\n", encoding="utf-8", newline="\n")

    print(json.dumps(summary, ensure_ascii=False, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
