#!/usr/bin/env python3
"""Tour 10M — minimal experiment on the existence of a canonical position rule.

Single local proposition: on the exactly recovered domain, is there a deterministic
canonical rule assigning the ordered constellation members to DISTINCT positions of the
prime history, built only from gaps, transitions, patterns, families, entries, exits,
order and global density?

No score, no correlation, no percentage. Every verdict is a first exact difference.
"""
from __future__ import annotations

import json
import subprocess
import time
from decimal import Decimal, getcontext
from pathlib import Path
from typing import Any, Callable

getcontext().prec = 60

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
ZERO_MANIFEST = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"

EVENT_LIMIT = 47          # exactly recovered domain, last correct prime 211
PREFIX_SIZES = [5, 10, 15, 20, 30, 40, 46]
NEGATIVE_CONTROL_PLACEMENTS = ["0.25", "0.40", "0.49"]


# ---------------------------------------------------------------- prime history

def primes_upto_count(count: int) -> list[int]:
    out: list[int] = []
    n = 2
    while len(out) < count:
        if all(n % q for q in out if q * q <= n):
            out.append(n)
        n += 1
    return out


def prime_history(count: int) -> dict[str, Any]:
    p = primes_upto_count(count + 2)
    gaps = [p[i + 1] - p[i] for i in range(count)]
    # transitions and families are the canonical mod-6 objects of the prime history
    transitions = [(p[i] % 6, p[i + 1] % 6) for i in range(count)]
    families = [g % 6 for g in gaps]
    # global density at a position: the number of prime events up to it
    density = [i + 1 for i in range(count)]
    return {
        "primes": p[: count + 1],
        "gaps": gaps,
        "transitions": transitions,
        "families": families,
        "density": density,
    }


# ---------------------------------------------------------- ordered constellation

def load_certified_gammas() -> list[Decimal]:
    manifest = json.loads(ZERO_MANIFEST.read_text(encoding="utf-8"))
    if manifest["K"] != 100 or manifest["validation_status"]["status"] != "CERTIFIED":
        raise SystemExit("100-zero manifest is not certified")
    return [Decimal(row["gamma"]) for row in manifest["zeros"]]


def ordered_constellation(gammas: list[Decimal]) -> dict[str, Any]:
    heights = sorted(gammas)
    gaps = [heights[i + 1] - heights[i] for i in range(len(heights) - 1)]
    return {"heights": heights, "gaps": gaps}


def off_line_constellation(gammas: list[Decimal], placement: str) -> dict[str, Any]:
    """Negative control: one member off the critical line brings its reflection at the
    SAME height, so that height is repeated and the internal gap there is exactly 0."""
    heights = sorted(gammas)
    doubled = sorted(heights + [heights[0]])   # the reflected member, same height
    gaps = [doubled[i + 1] - doubled[i] for i in range(len(doubled) - 1)]
    return {"heights": doubled, "gaps": gaps, "placement": placement}


# ------------------------------------------------------------- candidate rules
# A rule maps a member index i to a prime-history position, using only authorised
# objects. Each rule is deterministic and fixed BEFORE seeing any outcome.

def rule_order_offset(k: int) -> Callable[[int, dict, dict], int | None]:
    def phi(i: int, con: dict, hist: dict) -> int | None:
        n = i + k
        return n if n < len(hist["gaps"]) else None
    return phi


def rule_density_by_height(i: int, con: dict, hist: dict) -> int | None:
    """Global density placement: the member of height h is placed at the position whose
    prime-event count equals the number of prime events not exceeding h."""
    h = con["heights"][i]
    n = sum(1 for q in hist["primes"] if Decimal(q) <= h) - 1
    return n if 0 <= n < len(hist["gaps"]) else None


def rule_nearest_prime_position(i: int, con: dict, hist: dict) -> int | None:
    h = con["heights"][i]
    best, bestd = None, None
    for n, q in enumerate(hist["primes"][:-1]):
        d = abs(Decimal(q) - h)
        if bestd is None or d < bestd:
            best, bestd = n, d
    return best


def rule_gap_family(i: int, con: dict, hist: dict) -> int | None:
    """Place the member by the family of its internal gap, read as the smallest not yet
    used prime position carrying that family."""
    if i >= len(con["gaps"]):
        return None
    target = int(con["gaps"][i].to_integral_value(rounding="ROUND_HALF_EVEN")) % 6
    used: set[int] = set()
    for j in range(i):
        if j < len(con["gaps"]):
            tj = int(con["gaps"][j].to_integral_value(rounding="ROUND_HALF_EVEN")) % 6
            for n, f in enumerate(hist["families"]):
                if f == tj and n not in used:
                    used.add(n)
                    break
    for n, f in enumerate(hist["families"]):
        if f == target and n not in used:
            return n
    return None


RULES: dict[str, Callable[[int, dict, dict], int | None]] = {
    "ordre_decalage_0": rule_order_offset(0),
    "ordre_decalage_1": rule_order_offset(1),
    "ordre_decalage_2": rule_order_offset(2),
    "ordre_decalage_3": rule_order_offset(3),
    "densite_globale_par_hauteur": rule_density_by_height,
    "position_premiere_la_plus_proche": rule_nearest_prime_position,
    "famille_de_l_ecart_interne": rule_gap_family,
}


# ------------------------------------------------------------------ exactness

def evaluate_rule(name: str, phi, con: dict, hist: dict, prefix: int) -> dict[str, Any]:
    """Return the FIRST EXACT DIFFERENCE for each required property, or None."""
    assigned: list[int | None] = []
    first_undefined = None
    for i in range(prefix):
        n = phi(i, con, hist)
        assigned.append(n)
        if n is None and first_undefined is None:
            first_undefined = i

    first_not_injective = None
    seen: dict[int, int] = {}
    for i, n in enumerate(assigned):
        if n is None:
            continue
        if n in seen:
            first_not_injective = i
            break
        seen[n] = i

    first_not_order_preserving = None
    prev = None
    for i, n in enumerate(assigned):
        if n is None:
            continue
        if prev is not None and not (prev < n):
            first_not_order_preserving = i
            break
        prev = n

    # Exactness: does the constellation object at i reproduce EXACTLY the prime object
    # at its assigned position? The only shared-type object is the gap, compared as an
    # exact order relation between successive members (an exact relation, not a score).
    first_not_exact = None
    for i in range(prefix - 1):
        ni, nj = assigned[i], assigned[i + 1]
        if ni is None or nj is None or i + 1 >= len(con["gaps"]):
            continue
        con_rel = con["gaps"][i] < con["gaps"][i + 1]
        hist_rel = hist["gaps"][ni] < hist["gaps"][nj]
        if con_rel != hist_rel:
            first_not_exact = i
            break

    ok = (
        first_undefined is None
        and first_not_injective is None
        and first_not_order_preserving is None
        and first_not_exact is None
    )
    return {
        "regle": name,
        "prefixe": prefix,
        "premiere_position_non_definie": first_undefined,
        "premiere_position_non_injective": first_not_injective,
        "premiere_position_ordre_non_conserve": first_not_order_preserving,
        "premiere_position_non_exacte": first_not_exact,
        "survit": ok,
    }


def main() -> int:
    started = time.time()
    hist = prime_history(EVENT_LIMIT)
    gammas = load_certified_gammas()
    con = ordered_constellation(gammas)

    rows: list[dict[str, Any]] = []
    for name, phi in RULES.items():
        for prefix in PREFIX_SIZES:
            rows.append(evaluate_rule(name, phi, con, hist, prefix))

    survivors_by_prefix = {
        prefix: sorted(r["regle"] for r in rows if r["prefixe"] == prefix and r["survit"])
        for prefix in PREFIX_SIZES
    }
    survivors_all = sorted(
        name
        for name in RULES
        if all(
            any(r["survit"] for r in rows if r["regle"] == name and r["prefixe"] == prefix)
            for prefix in PREFIX_SIZES
        )
    )

    # Negative controls: SAME rules, unchanged, on fabricated off-line constellations.
    controls: list[dict[str, Any]] = []
    for placement in NEGATIVE_CONTROL_PLACEMENTS:
        ccon = off_line_constellation(gammas, placement)
        for name in survivors_all or list(RULES):
            for prefix in PREFIX_SIZES:
                res = evaluate_rule(name, RULES[name], ccon, hist, prefix)
                res["placement_hors_ligne"] = placement
                controls.append(res)

    if len(survivors_all) == 1:
        decision = "A_REGLE_CANONIQUE_EXACTE_UNIQUE"
    elif len(survivors_all) > 1:
        decision = "B_PLUSIEURS_ASSIGNATIONS_POSSIBLES"
    else:
        decision = "C_AUCUNE_ASSIGNATION_EXACTE_AVEC_LES_OBJETS_ACTUELS"

    summary = {
        "DOMAINE_EXACT_RETROUVE_POSITIONS": EVENT_LIMIT,
        "TAILLES_DE_PREFIXE": PREFIX_SIZES,
        "REGLES_TESTEES": sorted(RULES),
        "SURVIVANTES_PAR_PREFIXE": survivors_by_prefix,
        "SURVIVANTES_TOUS_PREFIXES": survivors_all,
        "DECISION": decision,
        "CONSTELLATION_MEMBRES": len(con["heights"]),
        "CONTROLES_NEGATIFS_PLACEMENTS": NEGATIVE_CONTROL_PLACEMENTS,
        "CONTROLES_NEGATIFS_SURVIVANTES": sorted(
            {r["regle"] for r in controls if r["survit"]}
        ),
        "RIEMANN_HYPOTHESIS_PROVED": False,
        "TERMINAL_THEOREM_EVALUATION": "NOT_RUN",
    }

    (HERE / "rules_evaluation.json").write_text(
        json.dumps(rows, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8", newline="\n")
    (HERE / "negative_controls.json").write_text(
        json.dumps(controls, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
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
