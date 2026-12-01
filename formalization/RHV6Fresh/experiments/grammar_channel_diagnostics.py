"""Reproducible supplementary tests; no claim about an infinite spectral tail.

The canonical transition is (p % 6 == 1, next_p % 6 == 1), as in
PrimeTransitionDecomposition (true=1, false=5). No new family is defined.
"""
import json
import math
from pathlib import Path


def main():
    limit = 300_000
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p:limit+1:p] = b"\x00" * ((limit-p*p)//p+1)
    primes = [p for p in range(5, limit+1) if sieve[p]][:20_001]
    assert len(primes) == 20_001
    rows = []
    for a in range(0, 20_000, 5_000):
        b = a + 5_000
        counts = {k: 0 for k in ("11", "15", "51", "55")}
        weighted = dict.fromkeys(counts, 0.0)
        for i in range(a, b):
            key = str(primes[i] % 6) + str(primes[i+1] % 6)
            counts[key] += 1
            weighted[key] += math.log(primes[i]) * (primes[b]-primes[i])
        endpoint = int(primes[b] % 6 == 1) - int(primes[a] % 6 == 1)
        assert counts["51"]-counts["15"] == endpoint
        s = lambda i: 1 if primes[i] % 6 == 1 else -1
        w = lambda i: math.log(primes[i]) * (primes[b]-primes[i])
        lhs = math.fsum(w(i)*(s(i+1)-s(i)) for i in range(a, b))
        boundary = w(b)*s(b)-w(a)*s(a)
        interior = math.fsum((w(i+1)-w(i))*s(i+1) for i in range(a, b))
        error = abs(lhs-(boundary-interior))
        assert error <= 1e-8 * max(1, abs(lhs), abs(boundary), abs(interior))
        rows.append(dict(start_rank_from_5=a, end_rank_from_5=b,
                         first_prime=primes[a], last_prime=primes[b],
                         counts=counts, weighted=weighted,
                         exact_unweighted_endpoint=endpoint,
                         weighted_coboundary=lhs, boundary=boundary,
                         interior=interior, floating_identity_error=error))
    # Exact integer arithmetic: all four types occur on this closed state path.
    # Weights are artificial, not Mangoldt weights of actual primes.
    path = [1, 1, 5, 5, 1]
    abstract = []
    for scale in [1, 10, 1000]:
        masses = dict.fromkeys(("11", "15", "51", "55"), scale)
        abstract.append(dict(scale=scale, common=sum(masses.values()),
                             source_difference=0, target_difference=0,
                             correlation=0, closed_path=path))
    result = dict(status="finite diagnostics; universal algebra in companion Lean TDD",
                  indexing="supplementary corpus starts at 5; not a replacement for E355",
                  windows=rows, artificial_closed_cycles=abstract,
                  conclusion="Endpoint balance leaves a weighted interior term; no RH bound obtained")
    Path(__file__).with_name("grammar_channel_diagnostics.json").write_text(
        json.dumps(result, indent=2) + "\n")
    print(json.dumps({"windows": len(rows), "gaps": 20_000,
                      "max_identity_error": max(r["floating_identity_error"] for r in rows)}))


if __name__ == "__main__":
    main()
