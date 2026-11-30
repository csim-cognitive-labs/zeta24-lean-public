#!/usr/bin/env python
"""
Tour 10T sealed validation. This is the ONLY file in this deliverable that is
allowed to open the zero manifest. It:
  1. reads recovery_seal.json,
  2. re-hashes the sealed CSV and refuses to run on a mismatch,
  3. only then opens the certified manifest,
  4. matches BY RANK (no permutation, no dropping, no substitution),
  5. writes recovered_zeros.csv (+ certified_gamma, abs_error, recovered) and
     summary.json.
"""
import argparse
import hashlib
import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
MANIFEST_PATH = "/opt/NeuroSymbolicModel/validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"


def sha256_of(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def read_unvalidated_csv(path):
    rows = []
    with open(path) as f:
        header = f.readline()
        for line in f:
            line = line.strip()
            if not line:
                continue
            rank, gamma, resid, stab = line.split(",")
            rows.append({
                "recovered_rank": int(rank),
                "recovered_gamma": float(gamma),
                "internal_residual": float(resid),
                "stability_across_precisions": float(stab),
            })
    return rows


def compute_tol(u_hi_eff, u_lo=1.0):
    window = u_hi_eff - u_lo
    du_res = (2 * math.pi / window) / 50.0
    return max(5e-4, 10.0 * du_res)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seal", required=True)
    ap.add_argument("--csv", required=True)
    ap.add_argument("--out-csv", required=True)
    ap.add_argument("--out-summary", required=True)
    args = ap.parse_args()

    seal = json.load(open(args.seal))
    csv_path = args.csv
    actual_hash = sha256_of(csv_path)
    if actual_hash != seal["sha256"]:
        raise SystemExit(
            f"SEAL MISMATCH: seal={seal['sha256']} actual={actual_hash}. Refusing to validate."
        )

    rows = read_unvalidated_csv(csv_path)

    # Only now do we open the manifest.
    manifest = json.load(open(MANIFEST_PATH))
    zeros = sorted(manifest["zeros"], key=lambda z: z["zero_index"])
    certified_gammas = [float(z["gamma"]) for z in zeros]

    tol = compute_tol(seal["params"]["u_hi_eff"], seal["params"]["u_lo"])

    n_check = min(len(rows), len(certified_gammas))
    out_rows = []
    n_recovered = 0
    first_unrecovered = None
    errors = []
    for i in range(n_check):
        rec = rows[i]
        cert = certified_gammas[i]
        err = abs(rec["recovered_gamma"] - cert)
        recovered = err <= tol
        if recovered:
            n_recovered += 1
        elif first_unrecovered is None:
            first_unrecovered = rec["recovered_rank"]
        errors.append(err)
        out_rows.append({
            **rec,
            "certified_gamma": cert,
            "abs_error": err,
            "recovered": recovered,
        })

    with open(args.out_csv, "w") as f:
        f.write("recovered_rank,recovered_gamma,certified_gamma,abs_error,recovered,"
                "internal_residual,stability_across_precisions\n")
        for r in out_rows:
            f.write(f"{r['recovered_rank']},{r['recovered_gamma']:.10f},"
                    f"{r['certified_gamma']:.10f},{r['abs_error']:.10f},"
                    f"{int(r['recovered'])},{r['internal_residual']:.10f},"
                    f"{r['stability_across_precisions']:.10f}\n")

    summary = {
        "stage": seal["stage"],
        "n_ranks_checked": n_check,
        "n_recovered": n_recovered,
        "first_unrecovered_rank": first_unrecovered,
        "tol": tol,
        "max_abs_error": max(errors) if errors else None,
        "median_abs_error": sorted(errors)[len(errors) // 2] if errors else None,
        "errors": errors,
        "seal_hash_checked": True,
        "seal_hash": actual_hash,
    }
    with open(args.out_summary, "w") as f:
        json.dump(summary, f, indent=2)

    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
