"""Tour 10X — validation, run ONLY after sealing.

This is the only script allowed to open the certified zero manifest. It verifies
the seal, then measures — and modifies nothing that was recovered.

Measured, per PREREGISTRATION.md §12:
  height error, same-angle clustering, pole multiplicity at each recovered
  height, modulus stability.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MANIFEST_PATH = "/opt/NeuroSymbolicModel/validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"

# Tour 10T's own genuine-candidate rule (amp_threshold=0.3); not a new criterion.
AMP_THRESHOLD = 0.3


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    seal = json.loads((HERE / "recovery_seal.json").read_text(encoding="utf-8"))
    checks = {
        "unvalidated_complex_poles_csv_sha256": "unvalidated_complex_poles.csv",
        "unvalidated_summary_json_sha256": "unvalidated_summary.json",
        "preregistration_md_sha256": "PREREGISTRATION.md",
        "complex_pole_recovery_py_sha256": "complex_pole_recovery.py",
        "synthetic_calibration_json_sha256": "synthetic_calibration.json",
    }
    for key, fname in checks.items():
        actual = sha256_file(HERE / fname)
        assert actual == seal[key], f"SEAL BROKEN for {fname}: {actual} != {seal[key]}"
    print("seal verified: all recovered artefacts unchanged since sealing\n")

    summary = json.loads((HERE / "unvalidated_summary.json").read_text(encoding="utf-8"))

    # Only now is the manifest opened.
    manifest = json.load(open(MANIFEST_PATH))
    true_gammas = sorted(float(z["gamma"]) for z in manifest["zeros"])

    out = {}
    for rung, res in summary.items():
        genuine = [p for p in res["poles"] if p.get("amplitude", 0.0) >= AMP_THRESHOLD]
        rows = []
        for p in genuine:
            g = p["frequency"]
            nearest = min(true_gammas, key=lambda t: abs(t - g))
            rows.append(dict(
                recovered_height=g,
                nearest_certified=nearest,
                height_error=abs(g - nearest),
                pole_modulus=p["pole_modulus"],
                log_pole_modulus=p["log_pole_modulus"],
                transverse_parameter=p["transverse_parameter"],
                amplitude=p["amplitude"],
            ))
        rows.sort(key=lambda r: r["recovered_height"])
        errs = [r["height_error"] for r in rows]
        logs = [abs(r["log_pole_modulus"]) for r in rows]
        out[rung] = dict(
            n_genuine_poles=len(rows),
            n_spurious_filtered=len(res["poles"]) - len(rows),
            n_same_angle_multi_groups=res["n_same_angle_multi_groups"],
            max_height_error=max(errs) if errs else None,
            median_height_error=sorted(errs)[len(errs) // 2] if errs else None,
            max_abs_log_pole_modulus=max(logs) if logs else None,
            max_abs_transverse_parameter=max(
                abs(r["transverse_parameter"]) for r in rows) if rows else None,
            stability=res["stability"],
            rows=rows,
        )
        print(f"=== R{rung} ===")
        print(f"  genuine poles          : {out[rung]['n_genuine_poles']}"
              f"  (spurious filtered: {out[rung]['n_spurious_filtered']})")
        print(f"  same-angle multi groups: {out[rung]['n_same_angle_multi_groups']}")
        print(f"  max height error       : {out[rung]['max_height_error']:.3e}")
        print(f"  max |log pole modulus| : {out[rung]['max_abs_log_pole_modulus']:.3e}")
        print(f"  max |delta_hat|        : {out[rung]['max_abs_transverse_parameter']:.3e}")
        for r in rows[:12]:
            print(f"    {r['recovered_height']:12.6f} vs {r['nearest_certified']:12.6f}"
                  f"  err={r['height_error']:.2e}  |z|={r['pole_modulus']:.9f}")
        print()

    (HERE / "validation_report.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("written: validation_report.json")


if __name__ == "__main__":
    main()
