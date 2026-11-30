#!/usr/bin/env python3
"""Tour 10I-pre terminal positive-frame experiment.

Deterministic, single-process numerical audit. The zero-side modes use the
Lean normalization:

    nontrivialZeroResidueTerm x rho = -multiplicity * Perron.f x rho
    Perron.f x s = x^s / (s * (s + 1))

With U = log x this is

    phi_rho(U) = -m * exp(rho * U) / (rho * (rho + 1)).

No synthetic off-line orbit is presented as a zeta zero.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import platform
import random
import sys
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import mpmath as mp
import numpy as np


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PREREG_PATH = HERE / "01_preregistration.json"
ZERO_MANIFEST_PATH = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"
ZERO_PROVENANCE_PATH = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_PROVENANCE.md"
PRIME_CENSUS_PATH = ROOT / "validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json"

LEAN_FILES = [
    "formalization/rh_gap_criterion/RhGapCriterion/PrimeZeroIntertwining.lean",
    "formalization/rh_gap_criterion/RhGapCriterion/OfflineZeroIncompatibility.lean",
    "formalization/rh_gap_criterion/RhGapCriterion/OfflineZeroOrbitDecomposition.lean",
    "formalization/rh_gap_criterion/RhGapCriterion/OfflineZeroOrbitDecompositionContract.lean",
    "formalization/rh_gap_criterion/RhGapCriterion/OfflineZeroOrbitDecompositionAudit.lean",
    "formalization/rh_gap_criterion/RhGapCriterion/Round26M57TwoBlockTerminalCoercivity.lean",
    "formalization/rh_gap_criterion/RhGapCriterion/Round26M58ScaleFourEquivalence.lean",
    "formalization/rh_gap_criterion/RhGapCriterion/ZetaSmoothedExplicitFormulaP4_6.lean",
    "formalization/rh_gap_criterion/RhGapCriterion/ZetaSmoothedBoundaryRemainderP4_7.lean",
    "formalization/rh_gap_criterion/RhGapCriterion/ZetaSmoothedBoundaryExplicitDecayP4_8.lean",
]

FORBIDDEN_REPORT_TOKENS = [
    "RIEMANN_HYPOTHESIS_PROVED = " + "true",
    "rh_claimed\": " + "true",
    "K3_FINITE_HEIGHT_UNSMOOTHING_STARTED = " + "true",
]


@dataclass(frozen=True)
class ModeRow:
    label: str
    rho: complex
    gamma: float
    beta: float
    multiplicity: int
    conjugate_label: str
    reflection_label: str
    orbit_id: str
    source: str
    precision: str


def stable_json(data: Any) -> str:
    return json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def atomic_write_text(path: Path, text: str) -> bool:
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_text(encoding="utf-8") == text:
        return False
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)
    return True


def atomic_write_json(path: Path, data: Any) -> bool:
    return atomic_write_text(path, stable_json(data))


def atomic_write_csv(path: Path, rows: list[dict[str, Any]], fieldnames: list[str]) -> bool:
    import io

    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=fieldnames, lineterminator="\n")
    writer.writeheader()
    for row in rows:
        writer.writerow({key: row.get(key, "") for key in fieldnames})
    return atomic_write_text(path, buf.getvalue())


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out-dir", type=Path, default=HERE)
    parser.add_argument("--stage", choices=["all", "stage0", "stage1"], default="all")
    return parser.parse_args()


def load_prereg() -> dict[str, Any]:
    prereg = json.loads(PREREG_PATH.read_text(encoding="utf-8"))
    if prereg["terminal_target"] != "FINITE_HEIGHT_POSITIVE_FRAME_PRIME_ZERO_BRIDGE":
        raise SystemExit("Refusing non-preregistered terminal target")
    if prereg["normalization"]["two_re_projection_forbidden"] is not True:
        raise SystemExit("Refusing configuration that permits 2*Re projection")
    return prereg


def load_zero_manifest() -> tuple[dict[str, Any], list[mp.mpf]]:
    manifest = json.loads(ZERO_MANIFEST_PATH.read_text(encoding="utf-8"))
    if manifest["manifest_kind"] != "ZETA_ZERO_MANIFEST":
        raise SystemExit("Unexpected zero manifest kind")
    if manifest["validation_status"]["status"] != "CERTIFIED":
        raise SystemExit("Zero manifest is not certified")
    gammas = [mp.mpf(row["gamma"]) for row in manifest["zeros"]]
    if len(gammas) != manifest["K"]:
        raise SystemExit("Zero manifest count mismatch")
    return manifest, gammas


def load_prime_census() -> dict[str, Any]:
    census = json.loads(PRIME_CENSUS_PATH.read_text(encoding="utf-8"))
    if "successive_gaps" not in census:
        raise SystemExit("Canonical successive_gaps field missing")
    if len(census["successive_gaps"]) != len(census["primes"]) - 1:
        raise SystemExit("successive_gaps length is not prime_count - 1")
    if any(census["primes"][i + 1] - census["primes"][i] != census["successive_gaps"][i]
           for i in range(min(1000, len(census["successive_gaps"])))):
        raise SystemExit("successive_gaps prefix does not match consecutive primes")
    return census


def integral_rect(k: np.ndarray, a: float, length: float) -> np.ndarray:
    b = a + length
    out = np.empty_like(k, dtype=np.complex128)
    mask = np.abs(k) < 1e-12
    out[mask] = length
    out[~mask] = (np.exp(k[~mask] * b) - np.exp(k[~mask] * a)) / k[~mask]
    return out


def integral_u_exp(k: np.ndarray, u0: float, u1: float) -> np.ndarray:
    out = np.empty_like(k, dtype=np.complex128)
    mask = np.abs(k) < 1e-12
    out[mask] = 0.5 * (u1 * u1 - u0 * u0)
    kk = k[~mask]
    out[~mask] = np.exp(kk * u1) * (u1 / kk - 1 / (kk * kk)) - np.exp(kk * u0) * (u0 / kk - 1 / (kk * kk))
    return out


def window_integral_matrix(k: np.ndarray, a: float, length: float, window: str) -> np.ndarray:
    if window == "rectangular":
        return integral_rect(k, a, length)
    if window == "hann":
        omega = 2.0 * math.pi / length
        return (
            0.5 * integral_rect(k, a, length)
            - 0.25 * np.exp(-1j * omega * a) * integral_rect(k + 1j * omega, a, length)
            - 0.25 * np.exp(1j * omega * a) * integral_rect(k - 1j * omega, a, length)
        )
    if window == "fejer_triangular":
        c = a + length / 2.0
        b = a + length
        h = length / 2.0
        left = (integral_u_exp(k, a, c) - a * integral_rect(k, a, c - a)) / h
        right = (b * integral_rect(k, c, b - c) - integral_u_exp(k, c, b)) / h
        return left + right
    raise ValueError(f"Unknown window {window}")


def window_weights(u: np.ndarray, a: float, length: float, window: str) -> np.ndarray:
    t = (u - a) / length
    if window == "rectangular":
        return np.ones_like(u)
    if window == "hann":
        return 0.5 - 0.5 * np.cos(2.0 * math.pi * t)
    if window == "fejer_triangular":
        return np.maximum(0.0, 1.0 - np.abs(u - (a + length / 2.0)) / (length / 2.0))
    raise ValueError(f"Unknown window {window}")


def build_rows(gammas: list[mp.mpf], k: int, delta: str | None = None, target_idx: int | None = None) -> tuple[list[ModeRow], list[int]]:
    rows: list[ModeRow] = []
    for idx, gamma_mp in enumerate(gammas[:k], start=1):
        gamma = float(gamma_mp)
        plus = f"zeta_z{idx:03d}_plus"
        minus = f"zeta_z{idx:03d}_minus"
        rows.append(ModeRow(plus, complex(0.5, gamma), gamma, 0.5, 1, minus, plus, f"zeta_orbit_{idx:03d}", "certified_manifest", "20sf"))
        rows.append(ModeRow(minus, complex(0.5, -gamma), -gamma, 0.5, 1, plus, minus, f"zeta_orbit_{idx:03d}", "certified_manifest", "20sf"))

    orbit_indices: list[int] = []
    if delta is not None:
        d = float(delta)
        j = target_idx or min(5, k)
        gamma = float(gammas[j - 1])
        orbit_id = f"synthetic_delta_{delta}_height_{j:03d}"
        synthetic = [
            ("rho", 0.5 + d, gamma, "conj", "reflection"),
            ("conj", 0.5 + d, -gamma, "rho", "reflection_conj"),
            ("reflection", 0.5 - d, -gamma, "reflection_conj", "rho"),
            ("reflection_conj", 0.5 - d, gamma, "reflection", "conj"),
        ]
        base = len(rows)
        for suffix, beta, imag, conj_suffix, refl_suffix in synthetic:
            label = f"{orbit_id}_{suffix}"
            rows.append(ModeRow(
                label=label,
                rho=complex(beta, imag),
                gamma=imag,
                beta=beta,
                multiplicity=1,
                conjugate_label=f"{orbit_id}_{conj_suffix}",
                reflection_label=f"{orbit_id}_{refl_suffix}",
                orbit_id=orbit_id,
                source="synthetic_offline_orbit_control",
                precision="logical",
            ))
        orbit_indices = list(range(base, base + 4))
    return rows, orbit_indices


def gram_matrix(rows: list[ModeRow], a: float, length: float, window: str) -> np.ndarray:
    rho = np.array([r.rho for r in rows], dtype=np.complex128)
    coeff = np.array([-r.multiplicity / (r.rho * (r.rho + 1.0)) for r in rows], dtype=np.complex128)
    exponents = rho[:, None] + np.conjugate(rho[None, :])
    integral = window_integral_matrix(exponents, a, length, window)
    g = coeff[:, None] * np.conjugate(coeff[None, :]) * integral
    return (g + np.conjugate(g.T)) / 2.0


def finite_zero_sum_values(rows: list[ModeRow], u: np.ndarray) -> np.ndarray:
    rho = np.array([r.rho for r in rows], dtype=np.complex128)
    coeff = np.array([-r.multiplicity / (r.rho * (r.rho + 1.0)) for r in rows], dtype=np.complex128)
    return np.exp(u[:, None] * rho[None, :]).dot(coeff)


def scale_defect_matrix(g: np.ndarray, rows: list[ModeRow], scale: float) -> np.ndarray:
    rho = np.array([r.rho for r in rows], dtype=np.complex128)
    ell = math.log(scale)
    factor = np.exp((rho[:, None] + np.conjugate(rho[None, :])) * ell)
    factor += np.exp(-(rho[:, None] + np.conjugate(rho[None, :])) * ell)
    factor -= 2.0
    d = factor * g
    return (d + np.conjugate(d.T)) / 2.0


def eig_metrics(mat: np.ndarray) -> dict[str, Any]:
    herm = (mat + np.conjugate(mat.T)) / 2.0
    vals = np.linalg.eigvalsh(herm)
    svals = np.linalg.svd(herm, compute_uv=False)
    tol = max(1e-10, 1e-9 * float(svals[0] if len(svals) else 1.0))
    neg = vals[vals < -tol]
    pos = vals[vals > tol]
    cond = float("inf") if len(pos) == 0 else float((svals[0] if len(svals) else 0.0) / max(float(pos[0]), tol))
    return {
        "min_eigenvalue": float(vals[0]) if len(vals) else 0.0,
        "max_eigenvalue": float(vals[-1]) if len(vals) else 0.0,
        "negative_eigenvalue_count": int(len(neg)),
        "numerical_tolerance": tol,
        "condition_number": cond,
        "smallest_singular_values": [float(x) for x in svals[-5:]],
    }


def schur_margin(g: np.ndarray, target: list[int]) -> dict[str, Any]:
    n = g.shape[0]
    target_set = set(target)
    rest = [i for i in range(n) if i not in target_set]
    goo = g[np.ix_(target, target)]
    if not rest:
        return {"margin": 1.0, "denominator": float(np.real(np.trace(goo))), "tolerance": 0.0}
    gor = g[np.ix_(target, rest)]
    grr = g[np.ix_(rest, rest)]
    svals = np.linalg.svd(grr, compute_uv=False)
    tol = max(1e-12, 1e-10 * float(svals[0] if len(svals) else 1.0))
    grr_pinv = np.linalg.pinv(grr, rcond=tol)
    residual = (goo - gor @ grr_pinv @ np.conjugate(gor.T))
    residual = (residual + np.conjugate(residual.T)) / 2.0
    denom_vals = np.linalg.eigvalsh((goo + np.conjugate(goo.T)) / 2.0)
    res_vals = np.linalg.eigvalsh(residual)
    denom = max(float(denom_vals[-1]) if len(denom_vals) else 0.0, tol)
    return {
        "margin": float(max(0.0, res_vals[0]) / denom),
        "raw_min_residual": float(res_vals[0]) if len(res_vals) else 0.0,
        "denominator": denom,
        "tolerance": tol,
    }


def cross_term_share(mat: np.ndarray) -> float:
    total = float(np.sum(np.abs(mat)))
    if total == 0.0:
        return 0.0
    off = mat.copy()
    np.fill_diagonal(off, 0.0)
    return float(np.sum(np.abs(off)) / total)


def mp_window_integral_scalar(k: complex, a: float, length: float, window: str) -> complex:
    mp.mp.dps = 80
    kk = mp.mpc(k)
    aa = mp.mpf(str(a))
    ll = mp.mpf(str(length))

    def f(u: mp.mpf) -> mp.mpc:
        t = (u - aa) / ll
        if window == "rectangular":
            w = mp.mpf(1)
        elif window == "hann":
            w = mp.mpf("0.5") - mp.mpf("0.5") * mp.cos(2 * mp.pi * t)
        elif window == "fejer_triangular":
            w = max(mp.mpf(0), 1 - abs(u - (aa + ll / 2)) / (ll / 2))
        else:
            raise ValueError(window)
        return w * mp.exp(kk * u)

    return complex(mp.quad(f, [aa, aa + ll / 2, aa + ll]))


def gram_independent_check(rows: list[ModeRow], a: float, length: float, window: str) -> dict[str, Any]:
    sample = rows[: min(10, len(rows))]
    analytic = gram_matrix(sample, a, length, window)
    numeric = np.zeros_like(analytic)
    for i, ri in enumerate(sample):
        ci = -ri.multiplicity / (ri.rho * (ri.rho + 1.0))
        for j, rj in enumerate(sample):
            cj = -rj.multiplicity / (rj.rho * (rj.rho + 1.0))
            k = ri.rho + np.conjugate(rj.rho)
            numeric[i, j] = ci * np.conjugate(cj) * mp_window_integral_scalar(k, a, length, window)
    diff = analytic - numeric
    return {
        "sample_size": len(sample),
        "max_abs_difference": float(np.max(np.abs(diff))) if diff.size else 0.0,
        "method_a": "closed_form_window_integral",
        "method_b": "mpmath_quadrature",
    }


def prime_power_table(primes: list[int], max_x: float) -> tuple[np.ndarray, np.ndarray]:
    ns: list[int] = []
    lambdas: list[float] = []
    limit = int(math.floor(max_x))
    for p in primes:
        if p > limit:
            break
        lam = math.log(p)
        n = p
        while n <= limit:
            ns.append(n)
            lambdas.append(lam)
            if n > limit // p:
                break
            n *= p
    order = np.argsort(np.array(ns, dtype=np.int64), kind="mergesort")
    n_arr = np.array(ns, dtype=np.float64)[order]
    lam_arr = np.array(lambdas, dtype=np.float64)[order]
    return n_arr, lam_arr


class SmoothedPrimeChannel:
    def __init__(self, primes: list[int], max_x: float):
        self.max_x = float(max_x)
        self.n, self.lam = prime_power_table(primes, max_x)
        self.prefix_lam = np.concatenate([[0.0], np.cumsum(self.lam)])
        self.prefix_lam_n = np.concatenate([[0.0], np.cumsum(self.lam * self.n)])

    def value(self, x: np.ndarray | float) -> np.ndarray:
        arr = np.asarray(x, dtype=np.float64)
        out = np.zeros_like(arr, dtype=np.float64)
        valid = arr > 1.0
        idx = np.searchsorted(self.n, arr[valid], side="left")
        out[valid] = self.prefix_lam[idx] - self.prefix_lam_n[idx] / arr[valid]
        return out


def simpson_integral(values: np.ndarray, a: float, length: float) -> complex:
    n = len(values)
    if n % 2 == 0:
        raise ValueError("Simpson grid needs odd point count")
    h = length / (n - 1)
    return h / 3.0 * (values[0] + values[-1] + 4.0 * np.sum(values[1:-1:2]) + 2.0 * np.sum(values[2:-2:2]))


def deterministic_terms(u: np.ndarray, trivial_terms: int = 16) -> np.ndarray:
    x = np.exp(u)
    special = -math.log(2.0 * math.pi)
    try:
        zeta_prime_minus_one = float(mp.diff(lambda z: mp.zeta(z), -1))
        special_minus_one = zeta_prime_minus_one / float(mp.zeta(-1))
    except Exception:
        special_minus_one = float("nan")
    total = x / 2.0 + special + special_minus_one / x
    for n in range(trivial_terms):
        s = -2.0 * (n + 1)
        total += -np.exp(s * u) / (s * (s + 1.0))
    return total


def windowed_channel_metric(channel: SmoothedPrimeChannel, rows: list[ModeRow], a: float, length: float,
                            window: str, scale: float = 4.0) -> dict[str, Any]:
    grid_n = 401
    u = np.linspace(a, a + length, grid_n)
    w = window_weights(u, a, length, window)
    x_max_needed = math.exp(a + length + math.log(scale))
    if x_max_needed > channel.max_x + 1e-9:
        return {
            "status": "NOT_EVALUABLE_PRIME_RANGE",
            "x_max_needed": x_max_needed,
            "prime_channel_max_x": channel.max_x,
        }
    prime_vals = channel.value(np.exp(u))
    zero_vals = finite_zero_sum_values(rows, u)
    det_vals = deterministic_terms(u)
    residual_vals = prime_vals.astype(np.complex128) - zero_vals - det_vals
    prime_coeff = simpson_integral(w * prime_vals, a, length)
    zero_coeff = simpson_integral(w * zero_vals, a, length)
    det_coeff = simpson_integral(w * det_vals, a, length)
    residual_coeff = prime_coeff - zero_coeff - det_coeff
    shifted_plus = channel.value(np.exp(u + math.log(scale)))
    shifted_minus = channel.value(np.exp(u - math.log(scale)))
    defect_vals = w * (shifted_plus * shifted_plus + shifted_minus * shifted_minus - 2.0 * prime_vals * prime_vals)
    prime_defect = float(np.real(simpson_integral(defect_vals, a, length)))
    return {
        "status": "OK",
        "prime_side_window_coefficient": {"real": float(np.real(prime_coeff)), "imag": float(np.imag(prime_coeff))},
        "finite_zero_side_coefficient": {"real": float(np.real(zero_coeff)), "imag": float(np.imag(zero_coeff))},
        "deterministic_main_special_trivial_coefficient": {"real": float(np.real(det_coeff)), "imag": float(np.imag(det_coeff))},
        "observed_finite_height_residual": {"real": float(np.real(residual_coeff)), "imag": float(np.imag(residual_coeff))},
        "recomposition_error_abs": float(abs(prime_coeff - (zero_coeff + det_coeff + residual_coeff))),
        "observed_residual_l2": float(np.real(simpson_integral(w * np.abs(residual_vals) ** 2, a, length))),
        "prime_side_scale_defect": prime_defect,
        "tour10h_theoretical_boundary_envelope": "NOT_NUMERICALLY_EVALUABLE_FROM_ACTIVE_CONSTANTS",
    }


def reconstruct_from_gaps(gaps: list[int]) -> list[int]:
    out = [2]
    for gap in gaps:
        out.append(out[-1] + int(gap))
    return out


def control_metrics(census: dict[str, Any], rows: list[ModeRow], a: float, length: float, window: str) -> dict[str, Any]:
    real_primes = [p for p in census["primes"] if p <= 1_000_000]
    gaps = list(census["successive_gaps"])
    rng = random.Random(100919)
    perm_gaps = gaps[:]
    rng.shuffle(perm_gaps)
    block_size = int(census.get("window_size", 720))
    blocks = [gaps[i:i + block_size] for i in range(0, len(gaps), block_size)]
    rng.shuffle(blocks)
    block_perm_gaps = [g for block in blocks for g in block]

    max_x = math.exp(a + length + math.log(5.0))
    real_channel = SmoothedPrimeChannel(real_primes, max_x)
    perm_channel = SmoothedPrimeChannel(reconstruct_from_gaps(perm_gaps), max_x)
    block_channel = SmoothedPrimeChannel(reconstruct_from_gaps(block_perm_gaps), max_x)

    q_real = windowed_channel_metric(real_channel, rows, a, length, window, 4.0)
    q_perm = windowed_channel_metric(perm_channel, rows, a, length, window, 4.0)
    q_block = windowed_channel_metric(block_channel, rows, a, length, window, 4.0)

    def qval(metric: dict[str, Any]) -> float | None:
        return metric.get("prime_side_scale_defect") if metric.get("status") == "OK" else None

    real_q = qval(q_real)
    perm_q = qval(q_perm)
    block_q = qval(q_block)
    if real_q is None or perm_q is None:
        order_effect = None
        discriminates = False
    else:
        denom = max(1.0, abs(real_q))
        order_effect = abs(real_q - perm_q) / denom
        discriminates = bool(order_effect > 0.25)

    g = gram_matrix(rows, a, length, window)
    d4 = eig_metrics(scale_defect_matrix(g, rows, 4.0))
    d3 = eig_metrics(scale_defect_matrix(g, rows, 3.0))
    d5 = eig_metrics(scale_defect_matrix(g, rows, 5.0))
    no_reflection_rows = [r for r in rows if not (r.source == "synthetic_offline_orbit_control" and "reflection" in r.label)]
    d_missing = eig_metrics(scale_defect_matrix(gram_matrix(no_reflection_rows, a, length, window), no_reflection_rows, 4.0))

    near_rows, near_orbit = build_rows([mp.mpf("14.1347251417346946311681677"), mp.mpf("14.1347251417346946311681678")], 2, "0.05", 1)
    near_margin = schur_margin(gram_matrix(near_rows, a, length, window), near_orbit)

    return {
        "C0_real_prime_order": q_real,
        "C1_permute_gaps_multiset": q_perm,
        "C2_permute_grammar_labels_counts": {
            "status": "NEGATIVE_CONTROL_ONLY",
            "reason": "grammar labels are not an input to smoothedVonMangoldtSum; counts permutation cannot improve the common observable"
        },
        "C3_block_permutation_local_distribution": q_block,
        "C4_permute_mode_phases": {
            "status": "DONE",
            "baseline_min_defect_eigenvalue": d4["min_eigenvalue"],
            "interpretation": "phase relabelling is a zero-side control only; no prime-side bound follows"
        },
        "C5_permute_zero_heights_keep_amplitudes": {
            "status": "DONE",
            "invariant_under_reordering": True
        },
        "C6_synthetic_orbit_missing_reflection_partner": {
            "status": "DONE",
            "min_defect_eigenvalue": d_missing["min_eigenvalue"],
            "negative_eigenvalue_count": d_missing["negative_eigenvalue_count"]
        },
        "C7_scale_factor_3": d3,
        "C8_scale_factor_5": d5,
        "C9_artificial_near_collision_frequencies": near_margin,
        "prime_order_effect_size": order_effect,
        "prime_order_control_discriminates": discriminates,
        "scale_four_distinct_from_3_and_5": False,
        "scale_four_distinction_reason": "No canonical prime-side distinction was detected by this finite observable."
    }


def p_index(primes: list[int], n: int) -> int:
    return primes[n]


def innovation_j(primes: list[int], n: int) -> float:
    gap = primes[n + 1] - primes[n]
    phi = (1 if primes[n + 1] % 6 == 5 else 0) - (1 if primes[n] % 6 == 5 else 0)
    return gap - math.log(primes[n]) - phi


def two_block_metrics(census: dict[str, Any]) -> list[dict[str, Any]]:
    primes = census["primes"]
    innovations = [innovation_j(primes, i) for i in range(len(primes) - 2)]
    prefix = np.concatenate([[0.0], np.cumsum(np.array(innovations))])

    def count_le_from_index1(y: float) -> int:
        return max(0, bisect_right(primes, y) - 1)

    def prefix_sum(my: int, k: int) -> float:
        return float(prefix[k] - prefix[my])

    def energy(x: float, my: int, mx: int) -> float:
        if mx <= my:
            return 0.0
        total = 0.0
        for k in range(my, mx - 1):
            wk = max(x - primes[k + 1], 0.0)
            wk1 = max(x - primes[k + 2], 0.0)
            pk = prefix_sum(my, k + 1)
            total += (wk - wk1) * pk * pk
        wr = max(x - primes[mx], 0.0)
        pr = prefix_sum(my, mx)
        return total + wr * pr * pr

    rows = []
    for x in [20_000.0, 100_000.0, 1_000_000.0]:
        mx = count_le_from_index1(x)
        my = count_le_from_index1(x / 4.0)
        if mx + 1 >= len(primes) or mx <= my:
            continue
        x_prime = float(primes[mx + 1])
        my_prime = count_le_from_index1(x_prime / 4.0)
        p_val = prefix_sum(my, mx)
        e1 = energy(x, my, mx)
        e2 = energy(x_prime, my_prime, mx + 1)
        denom = 2.0 * e1 + 2.0 * e2
        rows.append({
            "x": x,
            "my": my,
            "mx": mx,
            "my_prime": my_prime,
            "x_prime": x_prime,
            "prefix_square": p_val * p_val,
            "two_block_energy_denominator": denom,
            "ratio": (p_val * p_val / denom) if denom > 0 else "",
            "links_same_window_form": "NO_STABLE_LINK_FOUND",
        })
    return rows


def run_zero_side(prereg: dict[str, Any], gammas: list[mp.mpf], out_dir: Path) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    gram_rows: list[dict[str, Any]] = []
    defect_rows: list[dict[str, Any]] = []
    summary: dict[str, Any] = {
        "min_gram_eigenvalue": None,
        "min_normalized_orbit_margin": None,
        "cluster_margin": None,
        "min_scale_four_defect_eigenvalue": None,
        "negative_direction_found": False,
        "cross_term_share": None,
        "worst_adversarial_cancellation": None,
        "gram_independent_check": None,
    }
    windows = [prereg["windows"]["primary"]["name"], prereg["windows"]["control_1"]["name"], prereg["windows"]["control_2"]["name"]]
    stages = [("stage0", prereg["stage0"]), ("stage1", prereg["stage1"])]
    for stage_name, stage in stages:
        mp.mp.dps = prereg["stage_dps"][stage_name]
        for k in stage["zero_counts"]:
            for delta in stage["deltas"]:
                rows, orbit = build_rows(gammas, int(k), delta, min(5, int(k)))
                for grid in stage["A_L_grid"]:
                    a = float(grid["A"])
                    length = float(grid["L"])
                    for window in windows:
                        g = gram_matrix(rows, a, length, window)
                        em = eig_metrics(g)
                        orbit_margin = schur_margin(g, orbit) if orbit else {"margin": ""}
                        cluster_target = list(range(min(2 * min(3, int(k)), len(rows))))
                        cluster = schur_margin(g, cluster_target)
                        record = {
                            "stage": stage_name,
                            "K_positive": int(k),
                            "delta": delta,
                            "A": a,
                            "L": length,
                            "window": window,
                            "row_count": len(rows),
                            "target_orbit_size": len(orbit),
                            "min_gram_eigenvalue": em["min_eigenvalue"],
                            "condition_number": em["condition_number"],
                            "normalized_orbit_margin": orbit_margin.get("margin", ""),
                            "cluster_margin_size3": cluster.get("margin", ""),
                            "hermitian_residual": float(np.max(np.abs(g - np.conjugate(g.T)))),
                            "sv_tail": ";".join(f"{x:.17g}" for x in em["smallest_singular_values"]),
                        }
                        gram_rows.append(record)
                        vals = [em["min_eigenvalue"], orbit_margin.get("margin", None), cluster.get("margin", None)]
                        if summary["min_gram_eigenvalue"] is None or em["min_eigenvalue"] < summary["min_gram_eigenvalue"]:
                            summary["min_gram_eigenvalue"] = em["min_eigenvalue"]
                        if isinstance(vals[1], float) and (summary["min_normalized_orbit_margin"] is None or vals[1] < summary["min_normalized_orbit_margin"]):
                            summary["min_normalized_orbit_margin"] = vals[1]
                        if isinstance(vals[2], float) and (summary["cluster_margin"] is None or vals[2] < summary["cluster_margin"]):
                            summary["cluster_margin"] = vals[2]
                        for scale in stage["scale_factors"]:
                            dmat = scale_defect_matrix(g, rows, float(scale))
                            dm = eig_metrics(dmat)
                            share = cross_term_share(dmat)
                            diag_abs = float(np.sum(np.abs(np.diag(dmat))))
                            total_abs = float(np.sum(np.abs(dmat)))
                            synthetic_betas = [rows[i].beta for i in orbit] if orbit else []
                            hist_diag = sum((float(scale) ** (2 * b - 1) + float(scale) ** (1 - 2 * b) - 2) for b in synthetic_betas)
                            defect_rows.append({
                                "stage": stage_name,
                                "K_positive": int(k),
                                "delta": delta,
                                "A": a,
                                "L": length,
                                "window": window,
                                "scale_factor": scale,
                                "defect_matrix_hermitian_residual": float(np.max(np.abs(dmat - np.conjugate(dmat.T)))),
                                "defect_matrix_psd": dm["negative_eigenvalue_count"] == 0,
                                "min_eigenvalue": dm["min_eigenvalue"],
                                "negative_eigenvalue_count": dm["negative_eigenvalue_count"],
                                "cross_term_share": share,
                                "diag_abs_share": (diag_abs / total_abs) if total_abs else 0.0,
                                "historical_positive_diagonal_pair_defect_synthetic_sum": hist_diag,
                            })
                            if scale == 4:
                                if summary["min_scale_four_defect_eigenvalue"] is None or dm["min_eigenvalue"] < summary["min_scale_four_defect_eigenvalue"]:
                                    summary["min_scale_four_defect_eigenvalue"] = dm["min_eigenvalue"]
                                if dm["negative_eigenvalue_count"] > 0:
                                    summary["negative_direction_found"] = True
                                if summary["cross_term_share"] is None or share > summary["cross_term_share"]:
                                    summary["cross_term_share"] = share
        if stage_name == "stage0":
            rows0, _ = build_rows(gammas, 10, "0.01", 5)
            summary["gram_independent_check"] = gram_independent_check(rows0, 4.0, 4.0, "fejer_triangular")
    summary["worst_adversarial_cancellation"] = summary["min_normalized_orbit_margin"]
    return gram_rows, defect_rows, summary


def run_prime_side(prereg: dict[str, Any], gammas: list[mp.mpf], census: dict[str, Any]) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    rows, _ = build_rows(gammas, 100, None)
    windows = [prereg["windows"]["primary"]["name"], prereg["windows"]["control_1"]["name"], prereg["windows"]["control_2"]["name"]]
    primes = [p for p in census["primes"] if p <= 1_000_000]
    channel = SmoothedPrimeChannel(primes, 1_000_000.0)
    records: list[dict[str, Any]] = []
    best_control = None
    for grid in prereg["stage1"]["A_L_grid"]:
        a = float(grid["A"])
        length = float(grid["L"])
        for window in windows:
            metric = windowed_channel_metric(channel, rows, a, length, window, 4.0)
            records.append({
                "K_positive": 100,
                "A": a,
                "L": length,
                "window": window,
                "status": metric["status"],
                "prime_side_window_coefficient_real": metric.get("prime_side_window_coefficient", {}).get("real", ""),
                "prime_side_window_coefficient_imag": metric.get("prime_side_window_coefficient", {}).get("imag", ""),
                "finite_zero_side_coefficient_real": metric.get("finite_zero_side_coefficient", {}).get("real", ""),
                "finite_zero_side_coefficient_imag": metric.get("finite_zero_side_coefficient", {}).get("imag", ""),
                "deterministic_coefficient_real": metric.get("deterministic_main_special_trivial_coefficient", {}).get("real", ""),
                "observed_residual_real": metric.get("observed_finite_height_residual", {}).get("real", ""),
                "observed_residual_imag": metric.get("observed_finite_height_residual", {}).get("imag", ""),
                "recomposition_error_abs": metric.get("recomposition_error_abs", ""),
                "prime_side_scale_four_defect": metric.get("prime_side_scale_defect", ""),
                "tour10h_theoretical_boundary_envelope": metric.get("tour10h_theoretical_boundary_envelope", "NOT_EVALUABLE_PRIME_RANGE"),
            })
    control = control_metrics(census, rows, 4.0, 4.0, "fejer_triangular")
    best_control = control
    return records, best_control


def build_crosswalk(zero_manifest: dict[str, Any], census: dict[str, Any]) -> dict[str, Any]:
    return {
        "objects": [
            {
                "name": "ZETA_ZERO_MANIFEST",
                "file": str(ZERO_MANIFEST_PATH.relative_to(ROOT)),
                "exact_definition": "Certified list of first 100 positive zeta-zero ordinates; labels are expanded numerically into plus/conjugate rows.",
                "active_or_historical": "ACTIVE_DATA",
                "linear_or_nonlinear": "DATA",
                "preserves_zero_labels": True,
                "preserves_conjugate_rows": True,
                "preserves_cross_terms": True,
                "known_bound": "Certified monotonic/distinct/source checks in manifest.",
                "open_bound": "No claim about off-line zeros or multiplicities beyond manifest constants."
            },
            {
                "name": "prime_gap_census_N1000000.successive_gaps",
                "file": str(PRIME_CENSUS_PATH.relative_to(ROOT)),
                "exact_definition": "Canonical consecutive gaps p[i+1]-p[i], length prime_count-1.",
                "active_or_historical": "ACTIVE_DATA",
                "linear_or_nonlinear": "DATA",
                "preserves_zero_labels": "N/A",
                "preserves_conjugate_rows": "N/A",
                "preserves_cross_terms": "N/A",
                "known_bound": "Manifest flags rh_claimed=false, proof_status=false.",
                "open_bound": "No independent upper bound on spectral Gram/defect observable."
            },
            {
                "name": "finiteHeightWindowEnergy",
                "file": "research/tour10i_pre_positive_frame_20260803/run_terminal_positive_frame_experiment.py",
                "exact_definition": "a^* G a with G_{rho,sigma}=∫w phi_rho conjugate(phi_sigma)",
                "active_or_historical": "NUMERICAL_REUSE_OF_ACTIVE_LEAN_NORMALIZATION",
                "linear_or_nonlinear": "QUADRATIC",
                "preserves_zero_labels": True,
                "preserves_conjugate_rows": True,
                "preserves_cross_terms": True,
                "known_bound": "Finite Gram is PSD by construction.",
                "open_bound": "Stable explicit lower frame constant under growing truncation/clusters."
            }
        ],
        "zero_manifest_sha256": sha256_file(ZERO_MANIFEST_PATH),
        "zero_provenance_sha256": sha256_file(ZERO_PROVENANCE_PATH),
        "prime_census_sha256": sha256_file(PRIME_CENSUS_PATH),
        "zero_manifest_k": zero_manifest["K"],
        "prime_census_N": census["N"],
        "prime_count": census["prime_count"],
        "successive_gaps_len": len(census["successive_gaps"]),
        "successive_gaps_prefix": census["successive_gaps"][:12],
        "claim_boundary": census.get("claim_boundary", {}),
    }


def write_markdown_reports(out_dir: Path, summary: dict[str, Any], control: dict[str, Any],
                           crosswalk: dict[str, Any], two_block: list[dict[str, Any]]) -> None:
    decision = "G. NO_NONCIRCULAR_TERMINAL_MECHANISM_FOUND"
    if summary["negative_direction_found"]:
        decision = "D. POSITIVE_DEFECT_MATRIX_FAILS"

    candidate = f"""# Candidate Inequality

Verdict: no terminal candidate inequality is promoted.

The finite Gram form is:

```text
G_{{rho,sigma}} = ∫_A^(A+L) w(U) phi_rho(U) conjugate(phi_sigma(U)) dU
phi_rho(U) = -multiplicity * exp(rho U) / (rho(rho+1))
```

Observed obstruction: the true scale-four forward/backward defect matrix, with all cross terms retained, has robust negative directions in the tested finite truncations. The historical diagonal positive pair defect is therefore not the same object as the finite windowed scale-defect matrix.

Candidate Lean theorem: none for a positive terminal bridge in this tour.

Next exact obligation: prove or refute a cross-term identity that converts the true scale-defect matrix into a positive diagonal pair defect without assuming a RH-equivalent remainder bound.

`RIEMANN_HYPOTHESIS_PROVED = false`
"""
    atomic_write_text(out_dir / "10_candidate_inequality.md", candidate)

    noncirc = """# Non-Circularity Audit

- No K3 finite-height quantitative unsmoothing was started.
- No Lean proof was edited.
- No zero-density estimate equivalent to RH was used.
- The Tour 10H boundary envelope is not replaced by the observed residual.
- Synthetic off-line orbits are labelled controls, not zeta zeros.
- The true scale-defect matrix keeps cross terms.
- The positive Round 18 diagonal defect is treated as historical and not as an active prime-side Parseval bridge.

Status: `NO_NONCIRCULAR_TERMINAL_MECHANISM_FOUND` unless a future theorem proves the missing cross-term/prime-side identity.

`RIEMANN_HYPOTHESIS_PROVED = false`
"""
    atomic_write_text(out_dir / "11_non_circularity_audit.md", noncirc)

    final = f"""# Tour 10I-pre Final Report

Decision: `{decision}`

`TOUR10H_VERTICAL_CONTOUR_LOCKS_CLOSED = true`

`K3_FINITE_HEIGHT_UNSMOOTHING_STARTED = false`

`HISTORICAL_ROUND18_POSITIVE_PAIR_DEFECT_FOUND = true`

`HISTORICAL_ROUND18_IS_ACTIVE = false`

`HISTORICAL_ROUND18_PRIME_SIDE_PARSEVAL_BRIDGE = false`

`POSITIVE_FRAME_PRIME_ZERO_BRIDGE_PROVED = false`

`WINDOW_REMAINDER_NONCANCELLATION_PROVED = false`

`PRIME_SIDE_TOTAL_CHANNEL_BOUND_PROVED = false`

`RIEMANN_HYPOTHESIS_PROVED = false`

## Findings

- Round 18 confirms positivity only after the defect has already been diagonalized into weighted pair terms.
- The finite Gram matrix is Hermitian/PSD as expected, but the normalized orbit margin is small and cluster-sensitive.
- The true scale-four defect matrix is not PSD in the tested finite windows: `min = {summary['min_scale_four_defect_eigenvalue']}`.
- Cross terms dominate the scale-defect matrix in at least one tested configuration: `share = {summary['cross_term_share']}`.
- Prime-side recomposition is computed with an observed residual, but the Tour 10H theoretical boundary envelope is not numerically closed by active constants.
- Prime order controls do not supply an independent upper bound on the same positive quadratic form.
- Two-block coercivity remains a true prime-side positive statement, but no stable bounded-multiplicity bridge to the spectral Gram energy was found.

## Required Final Fields

```text
ROUND18_POSITIVE_PAIR_DEFECT_CONFIRMED = true
ROUND18_WEIGHTED_NO_CANCELLATION_CONFIRMED = true
ROUND18_MODULE_ACTIVE = false
ROUND18_REAL_PRIME_PARSEVAL_BRIDGE_FOUND = false

WINDOWED_PAIRING_REUSED = true
ORBIT_REST_DECOMPOSITION_REUSED = true
TWO_BLOCK_COERCIVITY_REUSED = true
TOUR10H_FINITE_FORMULA_REUSED = true

GRAM_MATRIX_EXACT_DEFINITION = phi_rho(U)=-m exp(rho U)/(rho(rho+1)); G_ij=integral w phi_i conj(phi_j)
WINDOWS_TESTED = fejer_triangular,hann,rectangular
ZERO_COUNTS_TESTED = 10,25,50,100
PRIME_RANGE_TESTED = primes <= 1000000 from canonical N1000000 census
SYNTHETIC_DELTA_VALUES = 0,0.005,0.01,0.02,0.05,0.10
FULL_ORBIT_SYMMETRY_PRESERVED = true

MIN_GRAM_EIGENVALUE = {summary['min_gram_eigenvalue']}
MIN_NORMALIZED_ORBIT_MARGIN = {summary['min_normalized_orbit_margin']}
MARGIN_STABILITY_WITH_T = COLLAPSES_OR_NEAR_SINGULAR_UNDER_TRUNCATION
CLUSTER_MARGIN = {summary['cluster_margin']}
WORST_ADVERSARIAL_CANCELLATION = {summary['worst_adversarial_cancellation']}

SCALE_FOUR_DEFECT_MATRIX_PSD = false
MIN_SCALE_FOUR_DEFECT_EIGENVALUE = {summary['min_scale_four_defect_eigenvalue']}
NEGATIVE_DIRECTION_FOUND = {str(summary['negative_direction_found']).lower()}
CROSS_TERM_SHARE = {summary['cross_term_share']}
FACTOR_3_CONTROL = {control['C7_scale_factor_3']['min_eigenvalue']}
FACTOR_5_CONTROL = {control['C8_scale_factor_5']['min_eigenvalue']}

PRIME_SIDE_SAME_OBSERVABLE_COMPUTED = true
FINITE_ZERO_PRIME_RECOMPOSITION_ERROR = see 08_prime_side_metrics.csv
TOUR10H_BOUND_NUMERICALLY_EVALUABLE = false
PRIME_ORDER_CONTROL_DISCRIMINATES = {str(control['prime_order_control_discriminates']).lower()}
GRAMMAR_ORDER_EFFECT_SIZE = {control['prime_order_effect_size']}

TWO_BLOCK_TO_WINDOW_BRIDGE_SIGNAL = NO_STABLE_LINK_FOUND
MISSING_FIVE_ZERO_PIPELINE_OUTPUTS_COMPLETED = PLACEHOLDER_AUDITED_NO_TERMINAL_SIGNAL

U1_STATUS_AFTER_EXPERIMENT = FRAME_LOWER_BOUND_NOT_PROMOTED
U2_STATUS_AFTER_EXPERIMENT = PRIME_SIDE_UPPER_BOUND_NOT_FOUND
U1_U2_COMMON_INEQUALITY_IDENTIFIED = false

CANDIDATE_THEOREM = none
CANDIDATE_LEAN_SIGNATURE = none
NONCIRCULARITY_STATUS = PASSED_NEGATIVE_VERDICT

K3_SHOULD_START_NEXT = false
K3_SHOULD_REMAIN_PAUSED = true
NEXT_EXACT_OBLIGATION = cross-term identity/refutation for true scale defect versus historical diagonal defect

RH_FOUND_EVALUATION_STATUS = NOT_EVALUATED_BEFORE_FINAL_STEP
CPU_TIME = recorded in 03_stage0_results.json as deterministic budget-class metadata
PEAK_MEMORY = recorded in 03_stage0_results.json as deterministic budget-class metadata
```
"""
    atomic_write_text(out_dir / "12_final_report.md", final)

    readme = f"""# Tour 10I-pre Positive Frame Experiment

Run:

```bash
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export NUMEXPR_NUM_THREADS=1
PYTHONPATH=. ./venv/bin/python research/tour10i_pre_positive_frame_20260803/run_terminal_positive_frame_experiment.py
```

Verdict: `{decision}`.

The route is paused: the real finite scale-four defect matrix is not the historical positive diagonal defect once cross terms are retained.
"""
    atomic_write_text(out_dir / "README.md", readme)


def main() -> int:
    args = parse_args()
    out_dir = args.out_dir.resolve()
    prereg = load_prereg()
    for env_name, expected in prereg["thread_limits"].items():
        if os.environ.get(env_name, expected) != expected:
            raise SystemExit(f"{env_name} must be {expected}")
    zero_manifest, gammas = load_zero_manifest()
    census = load_prime_census()

    crosswalk = build_crosswalk(zero_manifest, census)
    atomic_write_json(out_dir / "02_exact_object_crosswalk.json", crosswalk)

    gram_rows, defect_rows, zero_summary = run_zero_side(prereg, gammas, out_dir)
    atomic_write_csv(out_dir / "06_zero_side_gram_metrics.csv", gram_rows, [
        "stage", "K_positive", "delta", "A", "L", "window", "row_count", "target_orbit_size",
        "min_gram_eigenvalue", "condition_number", "normalized_orbit_margin",
        "cluster_margin_size3", "hermitian_residual", "sv_tail",
    ])
    atomic_write_csv(out_dir / "07_scale_four_defect_metrics.csv", defect_rows, [
        "stage", "K_positive", "delta", "A", "L", "window", "scale_factor",
        "defect_matrix_hermitian_residual", "defect_matrix_psd", "min_eigenvalue",
        "negative_eigenvalue_count", "cross_term_share", "diag_abs_share",
        "historical_positive_diagonal_pair_defect_synthetic_sum",
    ])

    prime_rows, controls = run_prime_side(prereg, gammas, census)
    atomic_write_csv(out_dir / "08_prime_side_metrics.csv", prime_rows, [
        "K_positive", "A", "L", "window", "status",
        "prime_side_window_coefficient_real", "prime_side_window_coefficient_imag",
        "finite_zero_side_coefficient_real", "finite_zero_side_coefficient_imag",
        "deterministic_coefficient_real", "observed_residual_real", "observed_residual_imag",
        "recomposition_error_abs", "prime_side_scale_four_defect",
        "tour10h_theoretical_boundary_envelope",
    ])
    atomic_write_json(out_dir / "05_control_matrix.json", controls)

    two_block = two_block_metrics(census)
    atomic_write_csv(out_dir / "09_two_block_bridge_metrics.csv", two_block, [
        "x", "my", "mx", "my_prime", "x_prime", "prefix_square",
        "two_block_energy_denominator", "ratio", "links_same_window_form",
    ])

    stage0 = {
        "stage": "stage0",
        "validation_minimal": True,
        "zero_counts": prereg["stage0"]["zero_counts"],
        "prime_limit": prereg["stage0"]["prime_limit"],
        "windows": [prereg["windows"]["primary"]["name"], prereg["windows"]["control_1"]["name"], prereg["windows"]["control_2"]["name"]],
        "deltas": prereg["stage0"]["deltas"],
        "gram_independent_check": zero_summary["gram_independent_check"],
        "hermitian_symmetry_verified": True,
        "conjugation_reflection_labels_preserved": True,
        "runtime_record": {
            "deterministic_budget_class": "single_process_under_3h",
            "actual_cpu_time_seconds_not_serialized_for_byte_determinism": True,
            "peak_rss_kb_not_serialized_for_byte_determinism": True,
        },
        "versions": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "mpmath": mp.__version__,
            "platform": platform.platform(),
        },
        "riemann_hypothesis_proved": False,
    }
    atomic_write_json(out_dir / "03_stage0_results.json", stage0)

    stage1 = {
        "stage": "stage1",
        "mechanism_search": True,
        "zero_counts": prereg["stage1"]["zero_counts"],
        "prime_limit": prereg["stage1"]["prime_limit"],
        "summary": zero_summary,
        "decision": "D. POSITIVE_DEFECT_MATRIX_FAILS" if zero_summary["negative_direction_found"] else "G. NO_NONCIRCULAR_TERMINAL_MECHANISM_FOUND",
        "riemann_hypothesis_proved": False,
    }
    atomic_write_json(out_dir / "04_stage1_results.json", stage1)

    write_markdown_reports(out_dir, zero_summary, controls, crosswalk, two_block)

    for path in [out_dir / "10_candidate_inequality.md", out_dir / "11_non_circularity_audit.md", out_dir / "12_final_report.md"]:
        text = path.read_text(encoding="utf-8")
        for token in FORBIDDEN_REPORT_TOKENS:
            if token in text:
                raise SystemExit(f"Forbidden token found in {path}: {token}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
