#!/usr/bin/env python3
import argparse
import json
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path


REQUIRED_RAW_FIELDS = (
    "provenance",
    "zero_id",
    "branch",
    "prime",
    "level",
    "beta",
    "gamma_id",
    "von_mangoldt_weight",
    "centered_radial_exponent",
    "full_radial_exponent",
    "phase_token",
)


def frac(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


def primes_first(count: int) -> list[int]:
    result: list[int] = []
    candidate = 2
    while len(result) < count:
        if all(candidate % p for p in result if p * p <= candidate):
            result.append(candidate)
        candidate += 1
    return result


@dataclass(frozen=True)
class RawVMAtom:
    provenance: str
    zero_id: str
    branch: str
    prime: int
    level: int
    beta: str
    gamma_id: str
    von_mangoldt_weight: str
    centered_radial_exponent: str
    full_radial_exponent: str
    phase_token: str


def make_atom(zero_id: str, gamma_id: str, p: int, m: int, d: Fraction, branch: str) -> RawVMAtom:
    signed_d = d if branch == "direct" else -d
    beta = Fraction(1, 2) + signed_d
    return RawVMAtom(
        provenance="SYNTHETIC_OFF_CONTROL" if d else "SYMBOLIC_CRITICAL_CONTROL",
        zero_id=zero_id,
        branch=branch,
        prime=p,
        level=m,
        beta=frac(beta),
        gamma_id=gamma_id,
        von_mangoldt_weight=f"log({p})",
        centered_radial_exponent=frac(-m * signed_d),
        full_radial_exponent=frac(-m * beta),
        phase_token=f"exp(-i*{m}*{gamma_id}*log({p}))",
    )


def enrich(atom: RawVMAtom, prime_index: int, primes: list[int], incidence: str) -> dict:
    previous_prime = primes[prime_index - 1] if prime_index else None
    next_prime = primes[prime_index + 1] if prime_index + 1 < len(primes) else None
    return {
        "raw_vm_atom": asdict(atom),
        "tower": {"column_prime": atom.prime, "level": atom.level},
        "grammar_context": {
            "prime_index": prime_index,
            "previous_prime": previous_prime,
            "pivot_prime": atom.prime,
            "next_prime": next_prime,
            "incoming_gap": None if previous_prime is None else atom.prime - previous_prime,
            "outgoing_gap": None if next_prime is None else next_prime - atom.prime,
        },
        "pivot_incidence": incidence,
    }


def reconstruct(enriched: dict) -> RawVMAtom:
    return RawVMAtom(**enriched["raw_vm_atom"])


def pair_unordered_projection(atom: RawVMAtom) -> tuple:
    return (
        atom.zero_id,
        atom.prime,
        atom.level,
        atom.gamma_id,
        tuple(sorted((atom.centered_radial_exponent, frac(-Fraction(atom.centered_radial_exponent))))),
    )


def grammar_only_projection(enriched: dict) -> tuple:
    g = enriched["grammar_context"]
    return (g["previous_prime"], g["pivot_prime"], g["next_prime"], g["incoming_gap"], g["outgoing_gap"])


def pivot_only_projection(enriched: dict) -> tuple:
    return (enriched["grammar_context"]["pivot_prime"], enriched["pivot_incidence"])


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", required=True)
    args = parser.parse_args()
    output_dir = Path(args.output_dir)
    raw_dir = output_dir / "raw"
    raw_dir.mkdir(parents=True, exist_ok=True)

    primes = primes_first(100)
    levels = (1, 2, 4)
    defects = (Fraction(0), Fraction(1, 100), Fraction(1, 20), Fraction(1, 10))
    gamma_ids = ("gamma_001", "gamma_002", "gamma_003")

    raw_atoms: list[RawVMAtom] = []
    enriched_rows: list[dict] = []
    reconstruction_failures = 0
    required_field_failures = 0

    for gamma_id in gamma_ids:
        for d in defects:
            zero_id = f"{gamma_id}:d={frac(d)}"
            for prime_index, p in enumerate(primes):
                for m in levels:
                    for branch in ("direct", "reflected"):
                        atom = make_atom(zero_id, gamma_id, p, m, d, branch)
                        raw_atoms.append(atom)
                        if tuple(asdict(atom).keys()) != REQUIRED_RAW_FIELDS:
                            required_field_failures += 1
                        for incidence in ("incoming", "outgoing"):
                            row = enrich(atom, prime_index, primes, incidence)
                            enriched_rows.append(row)
                            if reconstruct(row) != atom:
                                reconstruction_failures += 1

    raw_keys = [tuple(asdict(atom).items()) for atom in raw_atoms]
    raw_duplicate_count = len(raw_keys) - len(set(raw_keys))

    off_atoms = [a for a in raw_atoms if a.provenance == "SYNTHETIC_OFF_CONTROL"]
    unordered_collisions = 0
    grammar_collisions = 0
    pivot_collisions = 0
    seen_unordered: dict[tuple, str] = {}
    seen_grammar: dict[tuple, tuple] = {}
    seen_pivot: dict[tuple, tuple] = {}

    for atom in off_atoms:
        key = pair_unordered_projection(atom)
        prior = seen_unordered.get(key)
        if prior is not None and prior != atom.branch:
            unordered_collisions += 1
        seen_unordered[key] = atom.branch

    for row in enriched_rows:
        atom = reconstruct(row)
        identity = (atom.zero_id, atom.branch, atom.level, atom.beta, atom.gamma_id)
        gkey = grammar_only_projection(row)
        if gkey in seen_grammar and seen_grammar[gkey] != identity:
            grammar_collisions += 1
        seen_grammar[gkey] = identity
        pkey = pivot_only_projection(row)
        if pkey in seen_pivot and seen_pivot[pkey] != identity:
            pivot_collisions += 1
        seen_pivot[pkey] = identity

    results = {
        "protocol": "EXACT_VM_RAW_CHAIN_NO_SUM_NO_FLOAT",
        "parameters": {
            "prime_count": len(primes),
            "levels": list(levels),
            "defects": [frac(x) for x in defects],
            "gamma_ids": list(gamma_ids),
        },
        "counts": {"raw_atoms": len(raw_atoms), "enriched_rows": len(enriched_rows)},
        "exact_preservation": {
            "required_field_failures": required_field_failures,
            "reconstruction_failures": reconstruction_failures,
            "raw_duplicate_count": raw_duplicate_count,
        },
        "lossy_projection_audit": {
            "unordered_pair_branch_collisions": unordered_collisions,
            "grammar_only_identity_collisions": grammar_collisions,
            "pivot_only_identity_collisions": pivot_collisions,
        },
        "provenance": {
            "synthetic_off_controls_are_true_zeros": False,
            "zerohood_claim_allowed": False,
        },
        "verdict": {
            "raw_vm_link_preserved_through_enrichment": reconstruction_failures == 0,
            "aggregation_used_in_load_bearing_chain": False,
            "grammar_projection_is_load_bearing": False,
            "pivot_projection_is_load_bearing": False,
            "prime_specific_exclusion_found": False,
            "paper_contradiction_complete": False,
            "rh_proved": False,
        },
    }

    with (raw_dir / "RAW_VM_ATOMS.jsonl").open("w", encoding="utf-8") as handle:
        for atom in raw_atoms:
            handle.write(json.dumps(asdict(atom), sort_keys=True) + "\n")
    with (raw_dir / "ENRICHED_VM_TOWER_CHAIN.jsonl").open("w", encoding="utf-8") as handle:
        for row in enriched_rows:
            handle.write(json.dumps(row, sort_keys=True) + "\n")
    with (output_dir / "RESULTS.json").open("w", encoding="utf-8") as handle:
        json.dump(results, handle, indent=2, sort_keys=True)
        handle.write("\n")
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
