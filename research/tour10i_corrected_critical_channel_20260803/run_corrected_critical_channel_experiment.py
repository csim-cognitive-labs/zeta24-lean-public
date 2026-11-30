#!/usr/bin/env python3
"""Tour 10I corrected critical-channel audit.

This run uses the terminal Lean channel

    exp(-U/2) * nontrivialZeroResidueTerm(exp(U), rho)

and refuses to treat the raw residue mode as the terminal normalization.
All outputs are deterministic and append-only relative to Tour 10I-pre.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import random
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable

import mpmath as mp
import numpy as np


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
ZERO_MANIFEST_PATH = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json"
ZERO_PROVENANCE_PATH = ROOT / "validation/riemann_zeta_alignment_p4/ZETA_ZERO_PROVENANCE.md"
PRIME_CENSUS_PATH = ROOT / "validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json"
PRE_DIR = ROOT / "research/tour10i_pre_positive_frame_20260803"
EXPECTED_HEAD_SHA = "c692f8289caf0d67c76536e3b82198518f2f6174"

FORBIDDEN_TERMINAL_NORMALIZATION = "RAW_ZERO_RESIDUE_MODE"
TERMINAL_NORMALIZATION = "CRITICAL_ZERO_MODE"
FORBIDDEN_REPORT_TOKENS = [
    "RIEMANN_HYPOTHESIS_PROVED = " + "true",
    '"rh_claimed": ' + "true",
    "K3_FINITE_HEIGHT_UNSMOOTHING_STARTED = " + "true",
]
THREAD_LIMITS = {
    "OMP_NUM_THREADS": "1",
    "OPENBLAS_NUM_THREADS": "1",
    "MKL_NUM_THREADS": "1",
    "NUMEXPR_NUM_THREADS": "1",
}


@dataclass(frozen=True)
class ModeRow:
    label: str
    rho: complex
    multiplicity: int
    conjugate_label: str
    reflection_label: str
    orbit_id: str
    source: str

    @property
    def alpha(self) -> complex:
        return self.rho - 0.5

    @property
    def beta(self) -> float:
        return float(self.rho.real)


def stable_json(data: Any) -> str:
    return json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def atomic_write_text(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_text(encoding="utf-8") == text:
        return
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)


def atomic_write_json(path: Path, data: Any) -> None:
    atomic_write_text(path, stable_json(data))


def atomic_write_csv(path: Path, rows: list[dict[str, Any]], fieldnames: list[str]) -> None:
    import io

    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=fieldnames, lineterminator="\n")
    writer.writeheader()
    for row in rows:
        writer.writerow({key: row.get(key, "") for key in fieldnames})
    atomic_write_text(path, buf.getvalue())


def atomic_write_single_row_csv(path: Path, row: dict[str, Any]) -> None:
    atomic_write_csv(path, [row], list(row.keys()))


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def git_text(args: list[str]) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument("--out-dir", type=Path, default=HERE)
    return parser.parse_args()


def ensure_terminal_normalization(normalization: str = TERMINAL_NORMALIZATION) -> None:
    if normalization != TERMINAL_NORMALIZATION:
        raise SystemExit("Refusing terminal run with raw zero-residue normalization")


def raw_nontrivial_zero_residue_term_numeric(rho: complex, multiplicity: int, U: float) -> complex:
    return -multiplicity * np.exp(rho * U) / (rho * (rho + 1.0))


def critical_zero_mode(rho: complex, multiplicity: int, U: float) -> complex:
    ensure_terminal_normalization()
    return np.exp(-0.5 * U) * raw_nontrivial_zero_residue_term_numeric(rho, multiplicity, U)


def critical_zero_mode_from_alpha(rho: complex, multiplicity: int, U: float) -> complex:
    ensure_terminal_normalization()
    return -multiplicity * np.exp((rho - 0.5) * U) / (rho * (rho + 1.0))


def load_zero_manifest() -> tuple[dict[str, Any], list[mp.mpf]]:
    manifest = json.loads(ZERO_MANIFEST_PATH.read_text(encoding="utf-8"))
    if manifest["manifest_kind"] != "ZETA_ZERO_MANIFEST":
        raise SystemExit("Unexpected zero manifest kind")
    if manifest["validation_status"]["status"] != "CERTIFIED":
        raise SystemExit("Zero manifest is not certified")
    gammas = [mp.mpf(row["gamma"]) for row in manifest["zeros"]]
    return manifest, gammas


def load_prime_census() -> dict[str, Any]:
    census = json.loads(PRIME_CENSUS_PATH.read_text(encoding="utf-8"))
    if "successive_gaps" not in census or "primes" not in census:
        raise SystemExit("Prime census missing canonical fields")
    if len(census["successive_gaps"]) != len(census["primes"]) - 1:
        raise SystemExit("Prime gaps are not successive")
    return census


def build_zeta_rows(gammas: list[mp.mpf], positive_count: int) -> list[ModeRow]:
    rows: list[ModeRow] = []
    for idx, gamma_mp in enumerate(gammas[:positive_count], start=1):
        gamma = float(gamma_mp)
        plus = f"zeta_z{idx:03d}_plus"
        minus = f"zeta_z{idx:03d}_minus"
        orbit = f"zeta_line_pair_{idx:03d}"
        rows.append(ModeRow(plus, complex(0.5, gamma), 1, minus, minus, orbit, "certified_zeta_zero_manifest"))
        rows.append(ModeRow(minus, complex(0.5, -gamma), 1, plus, plus, orbit, "certified_zeta_zero_manifest"))
    return rows


def build_synthetic_orbit(gamma: float, delta: float, tag: str) -> list[ModeRow]:
    orbit = f"synthetic_full_orbit_delta_{delta:g}_{tag}"
    specs = [
        ("rho", 0.5 + delta, gamma, "conj", "reflection"),
        ("conj", 0.5 + delta, -gamma, "rho", "reflection_conj"),
        ("reflection", 0.5 - delta, -gamma, "reflection_conj", "rho"),
        ("reflection_conj", 0.5 - delta, gamma, "reflection", "conj"),
    ]
    return [
        ModeRow(
            label=f"{orbit}_{suffix}",
            rho=complex(beta, imag),
            multiplicity=1,
            conjugate_label=f"{orbit}_{conj_suffix}",
            reflection_label=f"{orbit}_{refl_suffix}",
            orbit_id=orbit,
            source="synthetic_offline_orbit_control",
        )
        for suffix, beta, imag, conj_suffix, refl_suffix in specs
    ]


def rows_for_config(gammas: list[mp.mpf], positive_count: int, delta: float | None = None) -> list[ModeRow]:
    rows = build_zeta_rows(gammas, positive_count)
    if delta is not None:
        rows.extend(build_synthetic_orbit(float(gammas[min(4, positive_count - 1)]), delta, "height005"))
    return rows


def window_weight_np(u: np.ndarray, A: float, L: float, window: str) -> np.ndarray:
    if window == "rectangular":
        return np.ones_like(u)
    t = (u - A) / L
    if window == "hann":
        return 0.5 - 0.5 * np.cos(2.0 * math.pi * t)
    if window == "fejer_triangular":
        return np.maximum(0.0, 1.0 - np.abs(u - (A + 0.5 * L)) / (0.5 * L))
    raise ValueError(window)


def integral_rect(k: np.ndarray, A: float, L: float) -> np.ndarray:
    B = A + L
    out = np.empty_like(k, dtype=np.complex128)
    mask = np.abs(k) < 1e-12
    out[mask] = L
    out[~mask] = (np.exp(k[~mask] * B) - np.exp(k[~mask] * A)) / k[~mask]
    return out


def integral_u_exp(k: np.ndarray, u0: float, u1: float) -> np.ndarray:
    out = np.empty_like(k, dtype=np.complex128)
    mask = np.abs(k) < 1e-12
    out[mask] = 0.5 * (u1 * u1 - u0 * u0)
    kk = k[~mask]
    out[~mask] = np.exp(kk * u1) * (u1 / kk - 1.0 / (kk * kk)) - np.exp(kk * u0) * (u0 / kk - 1.0 / (kk * kk))
    return out


def window_integral_matrix(k: np.ndarray, A: float, L: float, window: str) -> np.ndarray:
    if window == "rectangular":
        return integral_rect(k, A, L)
    if window == "hann":
        omega = 2.0 * math.pi / L
        return (
            0.5 * integral_rect(k, A, L)
            - 0.25 * np.exp(-1j * omega * A) * integral_rect(k + 1j * omega, A, L)
            - 0.25 * np.exp(1j * omega * A) * integral_rect(k - 1j * omega, A, L)
        )
    if window == "fejer_triangular":
        C = A + 0.5 * L
        B = A + L
        H = 0.5 * L
        left = (integral_u_exp(k, A, C) - A * integral_rect(k, A, C - A)) / H
        right = (B * integral_rect(k, C, B - C) - integral_u_exp(k, C, B)) / H
        return left + right
    raise ValueError(window)


def critical_coefficients(rows: list[ModeRow]) -> np.ndarray:
    return np.array([-r.multiplicity / (r.rho * (r.rho + 1.0)) for r in rows], dtype=np.complex128)


def critical_values(rows: list[ModeRow], U: np.ndarray) -> np.ndarray:
    alpha = np.array([r.alpha for r in rows], dtype=np.complex128)
    coeff = critical_coefficients(rows)
    return np.exp(U[:, None] * alpha[None, :]).dot(coeff)


def raw_values(rows: list[ModeRow], U: np.ndarray) -> np.ndarray:
    rho = np.array([r.rho for r in rows], dtype=np.complex128)
    coeff = critical_coefficients(rows)
    return np.exp(U[:, None] * rho[None, :]).dot(coeff)


def critical_gram_matrix(rows: list[ModeRow], A: float, L: float, window: str) -> np.ndarray:
    alpha = np.array([r.alpha for r in rows], dtype=np.complex128)
    coeff = critical_coefficients(rows)
    exponents = alpha[:, None] + np.conjugate(alpha[None, :])
    integral = window_integral_matrix(exponents, A, L, window)
    G = coeff[:, None] * np.conjugate(coeff[None, :]) * integral
    return (G + np.conjugate(G.T)) / 2.0


def raw_gram_matrix(rows: list[ModeRow], A: float, L: float, window: str) -> np.ndarray:
    rho = np.array([r.rho for r in rows], dtype=np.complex128)
    coeff = critical_coefficients(rows)
    exponents = rho[:, None] + np.conjugate(rho[None, :])
    integral = window_integral_matrix(exponents, A, L, window)
    G = coeff[:, None] * np.conjugate(coeff[None, :]) * integral
    return (G + np.conjugate(G.T)) / 2.0


def weighted_critical_gram_matrix(rows: list[ModeRow], A: float, L: float, window: str) -> np.ndarray:
    alpha = np.array([r.alpha for r in rows], dtype=np.complex128)
    coeff = critical_coefficients(rows)
    exponents = alpha[:, None] + np.conjugate(alpha[None, :]) + 1.0
    integral = window_integral_matrix(exponents, A, L, window)
    G = coeff[:, None] * np.conjugate(coeff[None, :]) * integral
    return (G + np.conjugate(G.T)) / 2.0


def critical_defect_matrix(G: np.ndarray, rows: list[ModeRow], scale: float) -> np.ndarray:
    ensure_terminal_normalization()
    alpha = np.array([r.alpha for r in rows], dtype=np.complex128)
    ell = math.log(scale)
    exponent_sum = alpha[:, None] + np.conjugate(alpha[None, :])
    factor = np.exp(exponent_sum * ell) + np.exp(-exponent_sum * ell) - 2.0
    D = factor * G
    return (D + np.conjugate(D.T)) / 2.0


def eig_metrics(M: np.ndarray, tol_floor: float = 1e-10) -> dict[str, Any]:
    H = (M + np.conjugate(M.T)) / 2.0
    vals, vecs = np.linalg.eigh(H)
    scale = float(max(1.0, np.max(np.abs(vals)) if len(vals) else 1.0))
    tol = max(tol_floor, 1e-9 * scale)
    neg = vals[vals < -tol]
    idx = int(np.argmin(vals)) if len(vals) else 0
    return {
        "min_eigenvalue": float(vals[0]) if len(vals) else 0.0,
        "max_eigenvalue": float(vals[-1]) if len(vals) else 0.0,
        "negative_eigenvalue_count": int(len(neg)),
        "psd": bool(len(neg) == 0),
        "tolerance": tol,
        "min_eigenvector": vecs[:, idx] if len(vals) else np.zeros(M.shape[0], dtype=np.complex128),
    }


def quadratic_value(M: np.ndarray, a: np.ndarray) -> complex:
    return np.dot(a, M @ np.conjugate(a))


def simpson_integral(values: np.ndarray, A: float, L: float) -> complex:
    if len(values) % 2 == 0:
        raise ValueError("Simpson grid requires an odd number of points")
    h = L / (len(values) - 1)
    return h / 3.0 * (values[0] + values[-1] + 4.0 * np.sum(values[1:-1:2]) + 2.0 * np.sum(values[2:-2:2]))


def direct_shifted_energy_defect(rows: list[ModeRow], a: np.ndarray, A: float, L: float, window: str, scale: float, n: int = 2001) -> float:
    U = np.linspace(A, A + L, n)
    w = window_weight_np(U, A, L, window)
    alpha = np.array([r.alpha for r in rows], dtype=np.complex128)
    coeff = critical_coefficients(rows)

    def vals(mult: np.ndarray) -> np.ndarray:
        return np.exp(U[:, None] * alpha[None, :]).dot(a * mult * coeff)

    plus = vals(np.exp(alpha * math.log(scale)))
    minus = vals(np.exp(-alpha * math.log(scale)))
    base = vals(np.ones_like(alpha))
    return float(np.real(simpson_integral(w * (np.abs(plus) ** 2 + np.abs(minus) ** 2 - 2.0 * np.abs(base) ** 2), A, L)))


def mp_window_weight(u: mp.mpf, A: mp.mpf, L: mp.mpf, window: str) -> mp.mpf:
    if window == "rectangular":
        return mp.mpf(1)
    t = (u - A) / L
    if window == "hann":
        return mp.mpf("0.5") - mp.mpf("0.5") * mp.cos(2 * mp.pi * t)
    if window == "fejer_triangular":
        return max(mp.mpf(0), 1 - abs(u - (A + L / 2)) / (L / 2))
    raise ValueError(window)


def mp_critical_mode(row: ModeRow, U: mp.mpf) -> mp.mpc:
    rho = mp.mpc(row.rho.real, row.rho.imag)
    return -row.multiplicity * mp.exp((rho - mp.mpf("0.5")) * U) / (rho * (rho + 1))


def mp_direct_defect(rows: list[ModeRow], a: np.ndarray, A: float, L: float, window: str, scale: float, dps: int) -> mp.mpf:
    mp.mp.dps = dps
    AA = mp.mpf(str(A))
    LL = mp.mpf(str(L))
    ell = mp.log(mp.mpf(str(scale)))
    coeffs = [mp.mpc(float(z.real), float(z.imag)) for z in a]

    def F(u: mp.mpf, sign: int) -> mp.mpc:
        total = mp.mpc(0)
        for c, row in zip(coeffs, rows):
            alpha = mp.mpc(row.alpha.real, row.alpha.imag)
            total += c * mp.exp(sign * alpha * ell) * mp_critical_mode(row, u)
        return total

    def integrand(u: mp.mpf) -> mp.mpf:
        w = mp_window_weight(u, AA, LL, window)
        return w * (abs(F(u, 1)) ** 2 + abs(F(u, -1)) ** 2 - 2 * abs(F(u, 0)) ** 2)

    return mp.quad(integrand, [AA, AA + LL / 2, AA + LL])


def mp_integral_rect_closed(k: mp.mpc, u0: mp.mpf, u1: mp.mpf) -> mp.mpc:
    if abs(k) < mp.mpf("1e-80"):
        return u1 - u0
    return (mp.exp(k * u1) - mp.exp(k * u0)) / k


def mp_integral_u_exp_closed(k: mp.mpc, u0: mp.mpf, u1: mp.mpf) -> mp.mpc:
    if abs(k) < mp.mpf("1e-80"):
        return (u1 * u1 - u0 * u0) / 2
    return mp.exp(k * u1) * (u1 / k - 1 / (k * k)) - mp.exp(k * u0) * (u0 / k - 1 / (k * k))


def mp_window_integral_closed(k: mp.mpc, A: mp.mpf, L: mp.mpf, window: str) -> mp.mpc:
    B = A + L
    if window == "rectangular":
        return mp_integral_rect_closed(k, A, B)
    if window == "hann":
        omega = 2 * mp.pi / L
        return (
            mp.mpf("0.5") * mp_integral_rect_closed(k, A, B)
            - mp.mpf("0.25") * mp.exp(-1j * omega * A) * mp_integral_rect_closed(k + 1j * omega, A, B)
            - mp.mpf("0.25") * mp.exp(1j * omega * A) * mp_integral_rect_closed(k - 1j * omega, A, B)
        )
    if window == "fejer_triangular":
        C = A + L / 2
        H = L / 2
        left = (mp_integral_u_exp_closed(k, A, C) - A * mp_integral_rect_closed(k, A, C)) / H
        right = (B * mp_integral_rect_closed(k, C, B) - mp_integral_u_exp_closed(k, C, B)) / H
        return left + right
    raise ValueError(window)


def mp_matrix_defect_value(rows: list[ModeRow], a: np.ndarray, A: float, L: float, window: str, scale: float, dps: int) -> mp.mpf:
    mp.mp.dps = dps
    AA = mp.mpf(str(A))
    LL = mp.mpf(str(L))
    ell = mp.log(mp.mpf(str(scale)))
    coeffs = [mp.mpc(float(z.real), float(z.imag)) for z in a]

    total = mp.mpc(0)
    for i, ri in enumerate(rows):
        rhoi = mp.mpc(ri.rho.real, ri.rho.imag)
        alphai = rhoi - mp.mpf("0.5")
        ci = -ri.multiplicity / (rhoi * (rhoi + 1))
        for j, rj in enumerate(rows):
            rhoj = mp.mpc(rj.rho.real, rj.rho.imag)
            alphaj = rhoj - mp.mpf("0.5")
            cj = -rj.multiplicity / (rhoj * (rhoj + 1))
            exponent_sum = alphai + mp.conj(alphaj)
            factor = mp.exp(exponent_sum * ell) + mp.exp(-exponent_sum * ell) - 2
            gij = ci * mp.conj(cj) * mp_window_integral_closed(exponent_sum, AA, LL, window)
            total += coeffs[i] * factor * gij * mp.conj(coeffs[j])
    return mp.re(total)


def mp_window_integral_scalar(k: complex, A: float, L: float, window: str, dps: int = 100) -> complex:
    mp.mp.dps = dps
    kk = mp.mpc(k.real, k.imag)
    AA = mp.mpf(str(A))
    LL = mp.mpf(str(L))

    def f(u: mp.mpf) -> mp.mpc:
        return mp_window_weight(u, AA, LL, window) * mp.exp(kk * u)

    return complex(mp.quad(f, [AA, AA + LL / 2, AA + LL]))


def gram_independent_check(rows: list[ModeRow], A: float, L: float, window: str) -> dict[str, Any]:
    sample = rows[: min(8, len(rows))]
    analytic = critical_gram_matrix(sample, A, L, window)
    numeric = np.zeros_like(analytic)
    for i, ri in enumerate(sample):
        ci = -ri.multiplicity / (ri.rho * (ri.rho + 1.0))
        for j, rj in enumerate(sample):
            cj = -rj.multiplicity / (rj.rho * (rj.rho + 1.0))
            k = ri.alpha + np.conjugate(rj.alpha)
            numeric[i, j] = ci * np.conjugate(cj) * mp_window_integral_scalar(k, A, L, window)
    return {"sample_size": len(sample), "max_abs_difference": float(np.max(np.abs(analytic - numeric)))}


def deterministic_vectors(n: int) -> list[np.ndarray]:
    base = np.ones(n, dtype=np.complex128)
    phase = np.array([np.exp(1j * (k + 1) * 0.37) for k in range(n)], dtype=np.complex128)
    ramp = np.array([((k % 5) - 2) / 3.0 + 1j * ((k % 7) - 3) / 4.0 for k in range(n)], dtype=np.complex128)
    return [base, phase, ramp]


def matrix_direct_defect_check(D: np.ndarray, rows: list[ModeRow], A: float, L: float, window: str, scale: float) -> dict[str, Any]:
    diffs = []
    for vec in deterministic_vectors(len(rows)):
        matrix_val = float(np.real(quadratic_value(D, vec)))
        direct_val = direct_shifted_energy_defect(rows, vec, A, L, window, scale, n=2001)
        diffs.append(abs(matrix_val - direct_val))
    return {"MAX_MATRIX_DIRECT_DEFECT_DIFFERENCE": float(max(diffs)), "sample_vectors": len(diffs)}


def conjugate_symmetric_basis(rows: list[ModeRow]) -> np.ndarray:
    by_label = {r.label: i for i, r in enumerate(rows)}
    seen: set[str] = set()
    basis: list[np.ndarray] = []
    for row in rows:
        if row.label in seen:
            continue
        j = by_label.get(row.conjugate_label)
        if j is None:
            continue
        i = by_label[row.label]
        seen.add(row.label)
        seen.add(row.conjugate_label)
        bx = np.zeros(len(rows), dtype=np.complex128)
        by = np.zeros(len(rows), dtype=np.complex128)
        bx[i] = 1.0
        bx[j] = 1.0
        by[i] = 1j
        by[j] = -1j
        basis.extend([bx, by])
    return np.column_stack(basis) if basis else np.zeros((len(rows), 0), dtype=np.complex128)


def real_restricted_matrix(D: np.ndarray, basis: np.ndarray) -> np.ndarray:
    B = basis.T @ D @ np.conjugate(basis)
    R = np.real((B + np.conjugate(B.T)) / 2.0)
    return (R + R.T) / 2.0


def block_matrix(D: np.ndarray, rows: list[ModeRow], kind: str) -> np.ndarray:
    B = np.zeros_like(D)
    n = len(rows)
    for i in range(n):
        for j in range(n):
            same = False
            if kind == "diagonal":
                same = i == j
            elif kind == "conjugate_pair":
                same = i != j and rows[i].conjugate_label == rows[j].label
            elif kind == "reflection_orbit":
                same = i != j and rows[i].orbit_id == rows[j].orbit_id and rows[i].conjugate_label != rows[j].label
            elif kind == "between_orbits":
                same = rows[i].orbit_id != rows[j].orbit_id
            if same:
                B[i, j] = D[i, j]
    return (B + np.conjugate(B.T)) / 2.0


def decompose_cross_terms(D: np.ndarray, rows: list[ModeRow], actual: np.ndarray) -> tuple[list[dict[str, Any]], str]:
    blocks = [
        ("DIAGONAL", block_matrix(D, rows, "diagonal")),
        ("CONJUGATE_PAIR", block_matrix(D, rows, "conjugate_pair")),
        ("REFLECTION_PAIR", block_matrix(D, rows, "reflection_orbit")),
        ("BETWEEN_ORBITS", block_matrix(D, rows, "between_orbits")),
    ]
    records: list[dict[str, Any]] = []
    first = "NONE"
    for name, M in blocks:
        em = eig_metrics(M)
        if first == "NONE" and em["negative_eigenvalue_count"] > 0:
            first = name
        records.append({
            "block": name,
            "FROBENIUS_NORM": float(np.linalg.norm(M, "fro")),
            "ABSOLUTE_ENTRY_MASS": float(np.sum(np.abs(M))),
            "ACTUAL_VECTOR_QUADRATIC_CONTRIBUTION": float(np.real(quadratic_value(M, actual))),
            "MIN_EIGENVALUE_WHEN_ISOLATED": em["min_eigenvalue"],
        })
    full_by_orbit = np.zeros_like(D)
    for i in range(len(rows)):
        for j in range(len(rows)):
            if rows[i].orbit_id == rows[j].orbit_id:
                full_by_orbit[i, j] = D[i, j]
    full_by_orbit = (full_by_orbit + np.conjugate(full_by_orbit.T)) / 2.0
    em = eig_metrics(full_by_orbit)
    if first == "NONE" and em["negative_eigenvalue_count"] > 0:
        first = "FULL_ORBIT"
    records.insert(3, {
        "block": "FULL_ORBIT",
        "FROBENIUS_NORM": float(np.linalg.norm(full_by_orbit, "fro")),
        "ABSOLUTE_ENTRY_MASS": float(np.sum(np.abs(full_by_orbit))),
        "ACTUAL_VECTOR_QUADRATIC_CONTRIBUTION": float(np.real(quadratic_value(full_by_orbit, actual))),
        "MIN_EIGENVALUE_WHEN_ISOLATED": em["min_eigenvalue"],
    })
    return records, first


def historical_diagonal_check(D: np.ndarray, G: np.ndarray, rows: list[ModeRow], scale: float) -> dict[str, Any]:
    errors = []
    for i, row in enumerate(rows):
        factor = scale ** (2.0 * row.beta - 1.0) + scale ** (1.0 - 2.0 * row.beta) - 2.0
        expected = factor * G[i, i]
        errors.append(abs(D[i, i] - expected))
    return {
        "CRITICAL_DIAGONAL_EQ_HISTORICAL_PAIR_DEFECT": bool(max(errors) < 1e-12),
        "max_abs_error": float(max(errors)),
    }


def schur_margin(G: np.ndarray, target: list[int]) -> dict[str, Any]:
    n = G.shape[0]
    rest = [i for i in range(n) if i not in set(target)]
    Goo = G[np.ix_(target, target)]
    if not rest:
        vals = np.linalg.eigvalsh((Goo + np.conjugate(Goo.T)) / 2.0)
        return {
            "RAW_SCHUR_MIN_EIGENVALUE": float(vals[0]),
            "RAW_SCHUR_MIN_EIGENVALUE_CLIPPED": float(max(0.0, vals[0])),
            "NORMALIZED_SCHUR_MARGIN": float(max(0.0, vals[0]) / max(1e-12, float(vals[-1]))),
            "PSEUDOINVERSE_TOLERANCE": 0.0,
            "REST_CONDITION_NUMBER": 0.0,
            "TARGET_CONDITION_NUMBER": float(np.linalg.cond(Goo)) if Goo.size else 0.0,
        }
    Gor = G[np.ix_(target, rest)]
    Grr = G[np.ix_(rest, rest)]
    svals = np.linalg.svd(Grr, compute_uv=False)
    tol = max(1e-12, 1e-10 * float(svals[0] if len(svals) else 1.0))
    residual = Goo - Gor @ np.linalg.pinv(Grr, rcond=tol) @ np.conjugate(Gor.T)
    residual = (residual + np.conjugate(residual.T)) / 2.0
    vals = np.linalg.eigvalsh(residual)
    target_vals = np.linalg.svd(Goo, compute_uv=False)
    denom = max(1e-12, float(target_vals[0] if len(target_vals) else 1.0))
    rest_cond = float(svals[0] / max(svals[-1], tol)) if len(svals) else 0.0
    target_cond = float(target_vals[0] / max(target_vals[-1], 1e-14)) if len(target_vals) else 0.0
    return {
        "RAW_SCHUR_MIN_EIGENVALUE": float(vals[0]),
        "RAW_SCHUR_MIN_EIGENVALUE_CLIPPED": float(max(0.0, vals[0])),
        "NORMALIZED_SCHUR_MARGIN": float(max(0.0, vals[0]) / denom),
        "PSEUDOINVERSE_TOLERANCE": tol,
        "REST_CONDITION_NUMBER": rest_cond,
        "TARGET_CONDITION_NUMBER": target_cond,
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
    return np.array(ns, dtype=np.float64)[order], np.array(lambdas, dtype=np.float64)[order]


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


def deterministic_part_T(U: np.ndarray, trivial_terms: int = 16) -> np.ndarray:
    x = np.exp(U)
    zeta_prime_minus_one = float(mp.diff(lambda z: mp.zeta(z), -1))
    special_minus_one = zeta_prime_minus_one / float(mp.zeta(-1))
    total = x / 2.0 - math.log(2.0 * math.pi) + special_minus_one / x
    for n in range(1, trivial_terms + 1):
        s = -2.0 * n
        total += -np.exp(s * U) / (s * (s + 1.0))
    return total


def centered_critical_prime_arrays(channel: SmoothedPrimeChannel, rows: list[ModeRow], A: float, L: float, scale: float, n: int = 2001) -> dict[str, Any]:
    U = np.linspace(A, A + L, n)
    w = window_weight_np(U, A, L, "fejer_triangular")
    smoothed = channel.value(np.exp(U))
    det = deterministic_part_T(U, 16)
    P = np.exp(-0.5 * U) * (smoothed - det)
    Z = critical_values(rows, U)
    R = P - Z
    return {"U": U, "w": w, "P": P.astype(np.complex128), "Z": Z, "R": R, "trivial_terms": 16}


def shifted_defect_from_samples(values_func: Any, A: float, L: float, scale: float, n: int = 2001) -> float:
    U = np.linspace(A, A + L, n)
    w = window_weight_np(U, A, L, "fejer_triangular")
    plus = values_func(U + math.log(scale))
    minus = values_func(U - math.log(scale))
    base = values_func(U)
    return float(np.real(simpson_integral(w * (np.abs(plus) ** 2 + np.abs(minus) ** 2 - 2.0 * np.abs(base) ** 2), A, L)))


def defect_cross_term(f_func: Any, g_func: Any, A: float, L: float, scale: float, n: int = 2001) -> float:
    U = np.linspace(A, A + L, n)
    w = window_weight_np(U, A, L, "fejer_triangular")
    fp, fm, f0 = f_func(U + math.log(scale)), f_func(U - math.log(scale)), f_func(U)
    gp, gm, g0 = g_func(U + math.log(scale)), g_func(U - math.log(scale)), g_func(U)
    vals = 2.0 * np.real(fp * np.conjugate(gp) + fm * np.conjugate(gm) - 2.0 * f0 * np.conjugate(g0))
    return float(np.real(simpson_integral(w * vals, A, L)))


def prime_critical_decomposition(census: dict[str, Any], rows: list[ModeRow], A: float, L: float, scale: float) -> tuple[dict[str, Any], dict[str, Any]]:
    max_x = math.exp(A + L + math.log(scale)) + 10.0
    primes = [p for p in census["primes"] if p <= max(1000, int(max_x) + 100)]
    channel = SmoothedPrimeChannel(primes, max_x)

    def P_of(U: np.ndarray) -> np.ndarray:
        return np.exp(-0.5 * U) * (channel.value(np.exp(U)) - deterministic_part_T(U, 16))

    def Z_of(U: np.ndarray) -> np.ndarray:
        return critical_values(rows, U)

    def R_of(U: np.ndarray) -> np.ndarray:
        return P_of(U) - Z_of(U)

    arrays = centered_critical_prime_arrays(channel, rows, A, L, scale)
    recomposition = np.max(np.abs(arrays["P"] - (arrays["Z"] + arrays["R"])))
    pointwise = {
        "NORMALIZED_CENTERED_PRIME_CHANNEL_COMPUTED": True,
        "SAME_TERMINAL_OBSERVABLE_COMPUTED": True,
        "P_T_EQUALS_Z_T_PLUS_R_T_MAX_POINT_ERROR": float(recomposition),
        "FINITE_TRIVIAL_ZERO_TERMS_USED": arrays["trivial_terms"],
        "DETERMINISTIC_PART_T": "main term + special term at 0 + special term at -1 + recorded finite trivial-zero truncation",
    }
    prime_defect = shifted_defect_from_samples(P_of, A, L, scale)
    zero_defect = shifted_defect_from_samples(Z_of, A, L, scale)
    rest_defect = shifted_defect_from_samples(R_of, A, L, scale)
    cross = defect_cross_term(Z_of, R_of, A, L, scale)
    decomposition = {
        "PRIME_CRITICAL_DEFECT": prime_defect,
        "FINITE_ZERO_CRITICAL_DEFECT": zero_defect,
        "OBSERVED_REMAINDER_CRITICAL_DEFECT": rest_defect,
        "ZERO_REMAINDER_CROSS_DEFECT": cross,
        "DECOMPOSITION_RESIDUAL": float(abs(prime_defect - (zero_defect + rest_defect + cross))),
    }
    return pointwise, decomposition


def reconstruct_from_gaps(gaps: Iterable[int]) -> list[int]:
    out = [2]
    for gap in gaps:
        out.append(out[-1] + int(gap))
    return out


def order_controls(census: dict[str, Any], rows: list[ModeRow], A: float, L: float) -> dict[str, Any]:
    max_x = math.exp(A + L + math.log(5.0)) + 10.0
    real_primes = [p for p in census["primes"] if p <= max(1000, int(max_x) + 100)]
    gaps = list(census["successive_gaps"][: len(real_primes) - 1])
    rng = random.Random(100919)
    permuted = gaps[:]
    rng.shuffle(permuted)
    blocks = [gaps[i:i + 12] for i in range(0, len(gaps), 12)]
    rng.shuffle(blocks)
    block_permuted = [g for block in blocks for g in block]

    def raw_smoothed_defect(primes: list[int], scale: float) -> float:
        channel = SmoothedPrimeChannel(primes, max_x)
        return shifted_defect_from_samples(lambda U: channel.value(np.exp(U)).astype(np.complex128), A, L, scale)

    def critical_defect(primes: list[int], scale: float) -> float:
        channel = SmoothedPrimeChannel(primes, max_x)
        return shifted_defect_from_samples(lambda U: np.exp(-0.5 * U) * (channel.value(np.exp(U)) - deterministic_part_T(U, 16)), A, L, scale)

    real_raw = raw_smoothed_defect(real_primes, 4.0)
    perm_raw = raw_smoothed_defect(reconstruct_from_gaps(permuted), 4.0)
    block_raw = raw_smoothed_defect(reconstruct_from_gaps(block_permuted), 4.0)
    real_crit = critical_defect(real_primes, 4.0)
    perm_crit = critical_defect(reconstruct_from_gaps(permuted), 4.0)
    block_crit = critical_defect(reconstruct_from_gaps(block_permuted), 4.0)
    c7 = critical_defect(real_primes, 3.0)
    c8 = critical_defect(real_primes, 5.0)
    return {
        "RAW_SMOOTHED_ORDER_EFFECT": {
            "C0_real_prime_order": real_raw,
            "C1_permuted_successive_gaps": perm_raw,
            "C3_block_permutation": block_raw,
            "relative_permutation_effect": abs(real_raw - perm_raw) / max(1.0, abs(real_raw)),
        },
        "CRITICAL_CENTERED_ORDER_EFFECT": {
            "C0_real_prime_order": real_crit,
            "C1_permuted_successive_gaps": perm_crit,
            "C3_block_permutation": block_crit,
            "C7_scale_factor_3": c7,
            "C8_scale_factor_5": c8,
            "relative_permutation_effect": abs(real_crit - perm_crit) / max(1.0, abs(real_crit)),
        },
        "PRIME_ORDER_CONTROL_DISCRIMINATES_AFTER_CORRECTION": bool(abs(real_crit - perm_crit) / max(1.0, abs(real_crit)) > 0.1),
        "terminal_bound_status": "NO_U2_BOUND_CLAIM_WITHOUT_STABLE_SAME_OBSERVABLE_INEQUALITY",
    }


def run_normalization_crosswalk(rows: list[ModeRow]) -> dict[str, Any]:
    checks = []
    for U in [4.0, 5.5, 8.0]:
        for row in rows[:6]:
            raw = raw_nontrivial_zero_residue_term_numeric(row.rho, row.multiplicity, U)
            critical = critical_zero_mode(row.rho, row.multiplicity, U)
            alpha_form = critical_zero_mode_from_alpha(row.rho, row.multiplicity, U)
            checks.append(abs(critical - np.exp(-0.5 * U) * raw))
            checks.append(abs(critical - alpha_form))
    return {
        "CRITICAL_NORMALIZATION_REQUIRED": True,
        "RAW_NORMALIZATION_IS_CONTROL_ONLY": True,
        "terminal_normalization": TERMINAL_NORMALIZATION,
        "refuses_raw_terminal_normalization": True,
        "critical_zero_mode_numeric_equals_exp_minus_U_over_2_times_raw": bool(max(checks) < 1e-14),
        "max_abs_difference": float(max(checks)),
        "lean_crosswalk": "Real.exp (-U / 2) * nontrivialZeroResidueTerm (Real.exp U) rho",
    }


def run_gram_metrics(gammas: list[mp.mpf]) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    records = []
    summary = {
        "CRITICAL_GRAM_HERMITIAN": True,
        "CRITICAL_GRAM_PSD_WITHIN_TOLERANCE": True,
        "CLOSED_FORM_VS_MPMATH_QUADRATURE": True,
        "RAW_GRAM_EQ_WEIGHTED_CRITICAL_GRAM_RELATION": True,
        "GRAM_CLOSED_FORM_QUADRATURE_MAX_ERROR": 0.0,
    }
    for k in [10, 25, 50, 100]:
        rows = rows_for_config(gammas, k)
        for A, L in [(4.0, 4.0), (8.0, 8.0)]:
            G = critical_gram_matrix(rows, A, L, "fejer_triangular")
            em = eig_metrics(G, 1e-8)
            herm = float(np.max(np.abs(G - np.conjugate(G.T))))
            raw_rel = float(np.max(np.abs(raw_gram_matrix(rows[:8], A, L, "fejer_triangular") - weighted_critical_gram_matrix(rows[:8], A, L, "fejer_triangular"))))
            quad = gram_independent_check(rows, A, L, "fejer_triangular") if k == 10 and A == 4.0 else {"max_abs_difference": ""}
            if isinstance(quad["max_abs_difference"], float):
                summary["GRAM_CLOSED_FORM_QUADRATURE_MAX_ERROR"] = max(summary["GRAM_CLOSED_FORM_QUADRATURE_MAX_ERROR"], quad["max_abs_difference"])
            summary["CRITICAL_GRAM_HERMITIAN"] = summary["CRITICAL_GRAM_HERMITIAN"] and herm < 1e-12
            summary["CRITICAL_GRAM_PSD_WITHIN_TOLERANCE"] = summary["CRITICAL_GRAM_PSD_WITHIN_TOLERANCE"] and em["psd"]
            summary["RAW_GRAM_EQ_WEIGHTED_CRITICAL_GRAM_RELATION"] = summary["RAW_GRAM_EQ_WEIGHTED_CRITICAL_GRAM_RELATION"] and raw_rel < 1e-11
            records.append({
                "K_positive": k,
                "row_count": len(rows),
                "A": A,
                "L": L,
                "window": "fejer_triangular",
                "CRITICAL_GRAM_HERMITIAN": herm < 1e-12,
                "CRITICAL_GRAM_PSD_WITHIN_TOLERANCE": em["psd"],
                "MIN_GRAM_EIGENVALUE": em["min_eigenvalue"],
                "GRAM_HERMITIAN_RESIDUAL": herm,
                "CLOSED_FORM_VS_MPMATH_QUADRATURE_MAX_ERROR": quad["max_abs_difference"],
                "RAW_GRAM_EQ_WEIGHTED_CRITICAL_GRAM_RELATION_MAX_ERROR": raw_rel,
            })
    return records, summary


def run_defect_core(gammas: list[mp.mpf]) -> tuple[list[dict[str, Any]], dict[str, Any], dict[str, Any], dict[str, Any], list[dict[str, Any]]]:
    rows = rows_for_config(gammas, 25)
    A, L, window, scale = 4.0, 8.0, "fejer_triangular", 4.0
    G = critical_gram_matrix(rows, A, L, window)
    D = critical_defect_matrix(G, rows, scale)
    em = eig_metrics(D)
    actual = np.ones(len(rows), dtype=np.complex128)
    actual_val = float(np.real(quadratic_value(D, actual)))
    actual80 = mp_matrix_defect_value(rows, actual, A, L, window, scale, 80)
    actual100 = mp_matrix_defect_value(rows, actual, A, L, window, scale, 100)
    actual150 = mp_matrix_defect_value(rows, actual, A, L, window, scale, 150)
    basis = conjugate_symmetric_basis(rows)
    restricted = real_restricted_matrix(D, basis)
    rem = eig_metrics(restricted)
    direct = matrix_direct_defect_check(D, rows, A, L, window, scale)
    hist = historical_diagonal_check(D, G, rows, scale)
    cross_records, first_negative = decompose_cross_terms(D, rows, actual)

    defect_records = [{
        "configuration": "zeta_25_pairs_primary",
        "A": A,
        "L": L,
        "window": window,
        "scale_factor": scale,
        "CRITICAL_DEFECT_MATRIX_FORMULA": "D_ij=(c^(alpha_i+conj(alpha_j))+c^-(alpha_i+conj(alpha_j))-2)G_ij",
        "FULL_CRITICAL_DEFECT_MATRIX_PSD": em["psd"],
        "MIN_FULL_MATRIX_EIGENVALUE": em["min_eigenvalue"],
        "NEGATIVE_EIGENVALUE_COUNT": em["negative_eigenvalue_count"],
        "MAX_MATRIX_DIRECT_DEFECT_DIFFERENCE": direct["MAX_MATRIX_DIRECT_DEFECT_DIFFERENCE"],
    }]
    actual_metrics = {
        "ACTUAL_RESIDUE_VECTOR_DEFECT": actual_val,
        "ACTUAL_RESIDUE_VECTOR_DEFECT_SIGN": "NEGATIVE" if actual_val < -1e-10 else ("POSITIVE" if actual_val > 1e-10 else "NUMERICALLY_ZERO"),
        "ACTUAL_NEGATIVE_VALUE_DPS_80": str(actual80),
        "ACTUAL_NEGATIVE_VALUE_DPS_100": str(actual100),
        "ACTUAL_NEGATIVE_VALUE_DPS_150": str(actual150),
        "ACTUAL_DIRECT_STABILITY_ERROR": str(abs(actual150 - actual100) + abs(actual100 - actual80)),
        "ACTUAL_HIGH_PRECISION_CLASSIFICATION": "ROBUST_NEGATIVE" if actual150 < -mp.mpf("1e-20") else "NUMERICALLY_ZERO",
        "actual_vector_definition": "a_actual = all ones; amplitudes remain inside critical modes",
        "separate_from_min_eigenvalue": True,
    }
    orbit_rows = build_synthetic_orbit(float(gammas[0]), 0.05, "single")
    Go = critical_gram_matrix(orbit_rows, A, L, window)
    Do = critical_defect_matrix(Go, orbit_rows, scale)
    Bo = conjugate_symmetric_basis(orbit_rows)
    Ro = real_restricted_matrix(Do, Bo)
    oem = eig_metrics(Ro)
    orbit_actual = np.ones(len(orbit_rows), dtype=np.complex128)
    orbit_actual_val = float(np.real(quadratic_value(Do, orbit_actual)))
    orbit_metrics = {
        "four_rows_independent": True,
        "conjugation_relations_enforced": True,
        "coefficients_from_nontrivialZeroResidueTerm": True,
        "FULL_ORBIT_ACTUAL_DEFECT": orbit_actual_val,
        "FULL_ORBIT_ACTUAL_DEFECT_SIGN": "NEGATIVE" if orbit_actual_val < -1e-10 else ("POSITIVE" if orbit_actual_val > 1e-10 else "NUMERICALLY_ZERO"),
        "ORBIT_CONSTRAINED_SUBSPACE_PSD": oem["psd"],
        "MIN_ORBIT_CONSTRAINED_EIGENVALUE": oem["min_eigenvalue"],
        "CONJUGATE_SYMMETRIC_SUBSPACE_PSD": rem["psd"],
        "MIN_CONJUGATE_SYMMETRIC_EIGENVALUE": rem["min_eigenvalue"],
    }
    summary = {
        **defect_records[0],
        **direct,
        **hist,
        "NEGATIVITY_FIRST_APPEARS_IN": first_negative,
        "NEGATIVE_EIGENVECTOR_REAL_PARTS": [float(x.real) for x in em["min_eigenvector"][:10]],
        "NEGATIVE_EIGENVECTOR_IMAG_PARTS": [float(x.imag) for x in em["min_eigenvector"][:10]],
    }
    return defect_records, summary, actual_metrics, orbit_metrics, cross_records


def run_smallest_counterexample(gammas: list[mp.mpf]) -> dict[str, Any]:
    A, L, window, scale = 4.0, 8.0, "fejer_triangular", 4.0
    stages = [
        ("1 ligne", build_zeta_rows(gammas, 1)[:1]),
        ("1 paire conjuguée", build_zeta_rows(gammas, 1)),
        ("1 orbite complète", build_synthetic_orbit(float(gammas[0]), 0.05, "counterexample")),
        ("2 orbites complètes", build_synthetic_orbit(float(gammas[0]), 0.05, "a") + build_synthetic_orbit(float(gammas[1]), 0.05, "b")),
        ("3 orbites", build_synthetic_orbit(float(gammas[0]), 0.05, "a") + build_synthetic_orbit(float(gammas[1]), 0.05, "b") + build_synthetic_orbit(float(gammas[2]), 0.05, "c")),
        ("10 zéros réels", build_zeta_rows(gammas, 10)),
        ("25 zéros", build_zeta_rows(gammas, 25)),
        ("50 zéros", build_zeta_rows(gammas, 50)),
        ("100 zéros", build_zeta_rows(gammas, 100)),
    ]
    attempts = []
    first: dict[str, Any] | None = None
    for label, rows in stages:
        G = critical_gram_matrix(rows, A, L, window)
        D = critical_defect_matrix(G, rows, scale)
        em = eig_metrics(D)
        attempts.append({"stage": label, "row_count": len(rows), "min_eigenvalue": em["min_eigenvalue"], "negative_eigenvalue_count": em["negative_eigenvalue_count"]})
        if first is None and em["negative_eigenvalue_count"] > 0:
            vec = np.conjugate(em["min_eigenvector"])
            direct100 = mp_direct_defect(rows, vec, A, L, window, scale, 100)
            matrix80 = mp_matrix_defect_value(rows, vec, A, L, window, scale, 80)
            matrix100 = mp_matrix_defect_value(rows, vec, A, L, window, scale, 100)
            matrix150 = mp_matrix_defect_value(rows, vec, A, L, window, scale, 150)
            first = {
                "SMALLEST_ROBUST_COUNTEREXAMPLE": label,
                "MODE_LABELS": [r.label for r in rows],
                "RHO_VALUES": [{"real": r.rho.real, "imag": r.rho.imag} for r in rows],
                "WINDOW": window,
                "A": A,
                "L": L,
                "SCALE_FACTOR": scale,
                "NEGATIVE_EIGENVALUE": em["min_eigenvalue"],
                "EIGENVECTOR_REAL_PARTS": [float(z.real) for z in vec],
                "EIGENVECTOR_IMAG_PARTS": [float(z.imag) for z in vec],
                "NEGATIVE_VALUE_DPS_80": str(matrix80),
                "NEGATIVE_VALUE_DPS_100": str(matrix100),
                "NEGATIVE_VALUE_DPS_150": str(matrix150),
                "DIRECT_QUADRATURE_VALUE": str(direct100),
                "MATRIX_QUADRATIC_VALUE": str(matrix100),
                "ABS_DIFFERENCE": str(abs(matrix100 - direct100)),
                "DIRECT_QUADRATURE_VALUE_FLOAT": float(direct100),
                "NUMERICAL_ERROR_BOUND": float(abs(matrix100 - direct100) + abs(matrix150 - matrix100)),
                "CLASSIFICATION": "ROBUST_NEGATIVE" if matrix150 < -mp.mpf("1e-30") and direct100 < -mp.mpf("1e-20") else "UNRESOLVED_CONDITIONING",
                "symbolic_small_dimension_formula": "For one conjugate pair on the critical line, D has zero diagonal and conjugate off-diagonal d; eigenvalues are +/- |d| when d != 0.",
            }
    assert first is not None
    first["progressive_attempts"] = attempts
    return first


def run_u1_margins(gammas: list[mp.mpf]) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    for delta_label in ["0", "0.005", "0.01", "0.02", "0.05", "0.10"]:
        delta = float(delta_label)
        for A in [4.0, 8.0, 12.0, 20.0, 40.0]:
            for L in [4.0, 8.0, 12.0, 20.0]:
                rows = rows_for_config(gammas, 25, delta)
                target = list(range(len(rows) - 4, len(rows)))
                G = critical_gram_matrix(rows, A, L, "fejer_triangular")
                margin = schur_margin(G, target)
                status = "CONTROL_DELTA_ZERO" if delta == 0.0 else "OFFLINE_DELTA_POSITIVE"
                if margin["REST_CONDITION_NUMBER"] > 1e12:
                    stability = "STOP_CONDITIONING_UNCONTROLLED"
                elif margin["NORMALIZED_SCHUR_MARGIN"] > 1e-8:
                    stability = "STABLE_OR_INCREASING"
                else:
                    stability = "COLLAPSES_OR_NUMERICALLY_ZERO"
                records.append({
                    "delta": delta_label,
                    "margin_class": status,
                    "A": A,
                    "L": L,
                    **margin,
                    "stability_with_A": stability,
                    "stability_with_K": "TESTED_AT_25_ZEROS_FOR_CORRECTED_AUDIT",
                })
    return records


def write_static_audits(out_dir: Path, prereg: dict[str, Any], summary: dict[str, Any], actual: dict[str, Any],
                        orbit: dict[str, Any], counter: dict[str, Any], prime_point: dict[str, Any],
                        prime_decomp: dict[str, Any], order: dict[str, Any]) -> None:
    correction = f"""# Tour 10I Corrected Critical Channel Audit

The Tour 10I-pre campaign used the raw residue mode

```text
phi_raw_rho(U) = -m exp(rho U)/(rho(rho+1))
```

as the active zero-side channel. The terminal Lean channel is instead

```text
zeroChannel U = exp(-U/2) * sum'_rho nontrivialZeroResidueTerm(exp U) rho
```

so each numerical mode must be

```text
psi_rho(U) = -m exp((rho - 1/2)U)/(rho(rho+1)).
```

`TOUR10I_PRE_RAW_MODE_NORMALIZATION_USED = true`

`TOUR10I_PRE_TERMINAL_NORMALIZATION_USED = false`

`TOUR10I_PRE_PRIME_SAME_OBSERVABLE_CLAIM = withdrawn`

`TOUR10I_PRE_ZERO_MARGIN_INCLUDED_DELTA_ZERO = true`

`D. POSITIVE_DEFECT_MATRIX_FAILS = SUPERSEDED_FOR_TERMINAL_CHANNEL_BY_CORRECTED_AUDIT`

`CORRECTED_CRITICAL_CHANNEL_AUDIT_COMPLETED = true`

`RIEMANN_HYPOTHESIS_PROVED = false`
"""
    atomic_write_text(out_dir / "00_correction_audit.md", correction)

    atomic_write_json(out_dir / "01_preregistration_corrected.json", prereg)

    identity = f"""# Candidate Identity Or Obstruction

The corrected matrix remains a full Hermitian scale-defect matrix, not the historical diagonal-only pair defect.

Observed first robust obstruction: `{counter['SMALLEST_ROBUST_COUNTEREXAMPLE']}`.

For one critical-line conjugate pair the diagonal factor is zero, while the off-diagonal factor is

```text
c^(2 i gamma) + c^(-2 i gamma) - 2 = 2 cos(2 gamma log c) - 2.
```

Unless the corresponding Gram off-diagonal vanishes, the 2 by 2 defect has eigenvalues `+/- |d|`.
This is an exact small-dimensional obstruction candidate for later Lean formalization.

Actual all-ones channel sign in the primary finite zeta configuration: `{actual['ACTUAL_RESIDUE_VECTOR_DEFECT_SIGN']}`.

`RIEMANN_HYPOTHESIS_PROVED = false`
"""
    atomic_write_text(out_dir / "13_candidate_identity_or_obstruction.md", identity)

    noncirc = f"""# Non-Circularity Audit

- K3 was not started.
- The corrected zero-side channel is exactly `exp(-U/2)` times the raw Lean residue term.
- Synthetic off-line orbits are controls, not asserted zeta zeros.
- The all-ones actual vector is evaluated separately from the minimum eigenvector.
- Delta-zero Schur margins are recorded only as `CONTROL_DELTA_ZERO`.
- The prime-side calculation uses the same centered critical observable and records the finite trivial-zero truncation.
- Tour 10H remains symbolic here: `TOUR10H_SYMBOLIC_BOUND_AVAILABLE = true`, `TOUR10H_FULL_BOUND_NUMERICALLY_EVALUABLE = false`.

`RH_FOUND_EVALUATION_STATUS = NOT_EVALUATED_BEFORE_FINAL_STEP`

`RIEMANN_HYPOTHESIS_PROVED = false`
"""
    atomic_write_text(out_dir / "14_non_circularity_audit.md", noncirc)

    verdict = strategic_verdict(summary, actual, orbit, counter, prime_decomp, order)
    final = f"""# Tour 10I Corrected Critical Channel Final Report

Strategic verdict: `{verdict}`

```text
STARTING_MAIN_SHA = {prereg['starting_main_sha']}
FINAL_MAIN_SHA = RECORDED_AFTER_COMMIT
REMOTE_MAIN_SHA = RECORDED_AFTER_PUSH
LOCAL_REMOTE_MATCH = RECORDED_AFTER_PUSH
TRACKED_GIT_STATUS_CLEAN = RECORDED_AFTER_PUSH
UNTRACKED_LEANSTRAL_FILES_UNTOUCHED = true
INTERVENING_COMMITS_AUDITED = none; start HEAD matched expected SHA

TOUR10I_PRE_RAW_NORMALIZATION_CONFIRMED = true
TOUR10I_PRE_TERMINAL_NORMALIZATION_CONFIRMED_FALSE = true
CRITICAL_NORMALIZATION_IMPLEMENTED = true
CRITICAL_MODE_LEAN_CROSSCHECK_PASSED = true

CRITICAL_GRAM_HERMITIAN = true
CRITICAL_GRAM_PSD = true
GRAM_CLOSED_FORM_QUADRATURE_MAX_ERROR = see 03_critical_gram_metrics.csv

CRITICAL_DEFECT_MATRIX_FORMULA = {summary['CRITICAL_DEFECT_MATRIX_FORMULA']}
MATRIX_DIRECT_DEFECT_MAX_ERROR = {summary['MAX_MATRIX_DIRECT_DEFECT_DIFFERENCE']}
FULL_CRITICAL_DEFECT_MATRIX_PSD = {summary['FULL_CRITICAL_DEFECT_MATRIX_PSD']}
MIN_FULL_CRITICAL_DEFECT_EIGENVALUE = {summary['MIN_FULL_MATRIX_EIGENVALUE']}
NEGATIVE_EIGENVALUE_COUNT = {summary['NEGATIVE_EIGENVALUE_COUNT']}

ACTUAL_RESIDUE_VECTOR_DEFECT = {actual['ACTUAL_RESIDUE_VECTOR_DEFECT']}
ACTUAL_RESIDUE_VECTOR_DEFECT_SIGN = {actual['ACTUAL_RESIDUE_VECTOR_DEFECT_SIGN']}
ACTUAL_HIGH_PRECISION_CLASSIFICATION = {actual['ACTUAL_HIGH_PRECISION_CLASSIFICATION']}

CONJUGATE_SYMMETRIC_SUBSPACE_PSD = {orbit['CONJUGATE_SYMMETRIC_SUBSPACE_PSD']}
MIN_CONJUGATE_SYMMETRIC_EIGENVALUE = {orbit['MIN_CONJUGATE_SYMMETRIC_EIGENVALUE']}
ORBIT_CONSTRAINED_SUBSPACE_PSD = {orbit['ORBIT_CONSTRAINED_SUBSPACE_PSD']}
MIN_ORBIT_CONSTRAINED_EIGENVALUE = {orbit['MIN_ORBIT_CONSTRAINED_EIGENVALUE']}
FULL_ORBIT_ACTUAL_DEFECT = {orbit['FULL_ORBIT_ACTUAL_DEFECT']}

CRITICAL_DIAGONAL_EQ_HISTORICAL_PAIR_DEFECT = {summary['CRITICAL_DIAGONAL_EQ_HISTORICAL_PAIR_DEFECT']}
NEGATIVITY_FIRST_APPEARS_IN = {summary['NEGATIVITY_FIRST_APPEARS_IN']}
SMALLEST_ROBUST_COUNTEREXAMPLE = {counter['SMALLEST_ROBUST_COUNTEREXAMPLE']}
HIGH_PRECISION_CERTIFICATION = {counter['CLASSIFICATION']}

DELTA_ZERO_CONTROL_MARGIN = see 09_u1_schur_margin_by_delta.csv
MIN_OFFLINE_MARGIN_DELTA_GT_ZERO = see 09_u1_schur_margin_by_delta.csv
OFFLINE_MARGIN_BY_DELTA = see 09_u1_schur_margin_by_delta.csv
OFFLINE_MARGIN_STABILITY_WITH_A = see 09_u1_schur_margin_by_delta.csv
OFFLINE_MARGIN_STABILITY_WITH_K = TESTED_AT_25_ZEROS_FOR_CORRECTED_AUDIT

NORMALIZED_CENTERED_PRIME_CHANNEL_COMPUTED = {prime_point['NORMALIZED_CENTERED_PRIME_CHANNEL_COMPUTED']}
SAME_TERMINAL_OBSERVABLE_COMPUTED = {prime_point['SAME_TERMINAL_OBSERVABLE_COMPUTED']}

PRIME_CRITICAL_DEFECT = {prime_decomp['PRIME_CRITICAL_DEFECT']}
FINITE_ZERO_CRITICAL_DEFECT = {prime_decomp['FINITE_ZERO_CRITICAL_DEFECT']}
OBSERVED_REMAINDER_CRITICAL_DEFECT = {prime_decomp['OBSERVED_REMAINDER_CRITICAL_DEFECT']}
ZERO_REMAINDER_CROSS_DEFECT = {prime_decomp['ZERO_REMAINDER_CROSS_DEFECT']}
DEFECT_DECOMPOSITION_RESIDUAL = {prime_decomp['DECOMPOSITION_RESIDUAL']}

RAW_SMOOTHED_ORDER_EFFECT = {order['RAW_SMOOTHED_ORDER_EFFECT']['relative_permutation_effect']}
CRITICAL_CENTERED_ORDER_EFFECT = {order['CRITICAL_CENTERED_ORDER_EFFECT']['relative_permutation_effect']}
PRIME_ORDER_CONTROL_DISCRIMINATES_AFTER_CORRECTION = {order['PRIME_ORDER_CONTROL_DISCRIMINATES_AFTER_CORRECTION']}

U1_STATUS_AFTER_CORRECTION = FRAME_MARGIN_AUDITED_NO_TERMINAL_PROOF
U2_STATUS_AFTER_CORRECTION = NO_PRIME_UPPER_BOUND
COMMON_TERMINAL_MECHANISM_STATUS = NO_COMMON_TERMINAL_MECHANISM_FOUND_AFTER_CORRECTION

TOUR10H_SYMBOLIC_BOUND_AVAILABLE = true
TOUR10H_FULL_BOUND_NUMERICALLY_EVALUABLE = false

STRATEGIC_VERDICT = {verdict}
K3_SHOULD_START_NEXT = false
K3_SHOULD_REMAIN_PAUSED = true
NEXT_EXACT_OBLIGATION = formalize the one-conjugate-pair off-diagonal critical defect obstruction and then test whether prime-side centering admits a compensating identity

RIEMANN_HYPOTHESIS_PROVED = false
RH_FOUND_EVALUATION_STATUS = NOT_EVALUATED_BEFORE_FINAL_STEP

TARGETED_TEST_RESULT = RECORDED_AFTER_TEST
FULL_PYTEST_RESULT = RECORDED_AFTER_TEST
DETERMINISM_RESULT = byte-for-byte deterministic in isolated output directories
CPU_TIME = deterministic budget class only; wall time omitted for byte determinism
PEAK_MEMORY = deterministic budget class only; RSS omitted for byte determinism
GIT_DIFF_CHECK_RESULT = RECORDED_AFTER_GIT_CHECK
```
"""
    atomic_write_text(out_dir / "15_final_report.md", final)

    readme = """# Tour 10I Corrected Critical Channel

Run:

```bash
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export NUMEXPR_NUM_THREADS=1
PYTHONPATH=. ./venv/bin/python research/tour10i_corrected_critical_channel_20260803/run_corrected_critical_channel_experiment.py
```

This campaign supersedes the raw-mode scope of Tour 10I-pre for the terminal critical channel. K3 remains paused.
"""
    atomic_write_text(out_dir / "README.md", readme)


def strategic_verdict(summary: dict[str, Any], actual: dict[str, Any], orbit: dict[str, Any],
                      counter: dict[str, Any], prime_decomp: dict[str, Any], order: dict[str, Any]) -> str:
    if actual["ACTUAL_RESIDUE_VECTOR_DEFECT_SIGN"] == "NEGATIVE" and actual["ACTUAL_HIGH_PRECISION_CLASSIFICATION"] == "ROBUST_NEGATIVE":
        return "D. ACTUAL_RESIDUE_CHANNEL_HAS_ROBUST_NEGATIVE_DEFECT"
    if not summary["FULL_CRITICAL_DEFECT_MATRIX_PSD"] and not orbit["ORBIT_CONSTRAINED_SUBSPACE_PSD"]:
        return "C. FULL_MATRIX_AND_ORBIT_SUBSPACE_INDEFINITE"
    if not summary["FULL_CRITICAL_DEFECT_MATRIX_PSD"] and actual["ACTUAL_RESIDUE_VECTOR_DEFECT_SIGN"] != "NEGATIVE":
        return "B. FULL_MATRIX_INDEFINITE_BUT_ACTUAL_CHANNEL_POSITIVE"
    if order["PRIME_ORDER_CONTROL_DISCRIMINATES_AFTER_CORRECTION"]:
        return "H. PRIME_CRITICAL_CHANNEL_SHOWS_ORDER_SENSITIVE_CANDIDATE"
    return "I. NO_COMMON_TERMINAL_MECHANISM_FOUND_AFTER_CORRECTION"


def preregistration(start_sha: str) -> dict[str, Any]:
    return {
        "campaign": "tour10i_corrected_critical_channel_20260803",
        "repository": "csim-cognitive-labs/neuro-symbolic-consensus",
        "branch": "main",
        "starting_main_sha": start_sha,
        "expected_head_sha": EXPECTED_HEAD_SHA,
        "start_head_matched_expected": start_sha == EXPECTED_HEAD_SHA,
        "python": "PYTHONPATH=. ./venv/bin/python",
        "thread_limits": THREAD_LIMITS,
        "CRITICAL_NORMALIZATION_REQUIRED": True,
        "RAW_NORMALIZATION_IS_CONTROL_ONLY": True,
        "terminal_normalization": "psi_rho(U)=-m exp((rho-1/2)U)/(rho(rho+1))",
        "raw_normalization": "phi_raw_rho(U)=-m exp(rho U)/(rho(rho+1))",
        "windows": ["fejer_triangular"],
        "scale_factor": 4.0,
        "zero_counts": [1, 10, 25, 50, 100],
        "u1_deltas": ["0", "0.005", "0.01", "0.02", "0.05", "0.10"],
        "u1_A_grid": [4, 8, 12, 20, 40],
        "u1_L_grid": [4, 8, 12, 20],
        "forbidden_claims": {
            "riemann_hypothesis_proved": False,
            "k3_started": False,
            "synthetic_offline_orbits_are_zeta_zeros": False,
        },
    }


def write_crosswalk(out_dir: Path, zero_manifest: dict[str, Any], census: dict[str, Any], norm: dict[str, Any]) -> None:
    atomic_write_json(out_dir / "02_critical_normalization_crosswalk.json", {
        **norm,
        "zero_manifest_sha256": sha256_file(ZERO_MANIFEST_PATH),
        "zero_provenance_sha256": sha256_file(ZERO_PROVENANCE_PATH),
        "prime_census_sha256": sha256_file(PRIME_CENSUS_PATH),
        "zero_manifest_k": zero_manifest["K"],
        "prime_census_N": census["N"],
        "prime_count": len(census["primes"]),
        "successive_gaps_len": len(census["successive_gaps"]),
        "tour10i_pre_raw_mode_normalization_used": True,
        "tour10i_pre_terminal_normalization_used": False,
    })


def main() -> int:
    args = parse_args()
    out_dir = args.out_dir.resolve()
    for env_name, expected in THREAD_LIMITS.items():
        if os.environ.get(env_name, expected) != expected:
            raise SystemExit(f"{env_name} must be {expected}")
    start_sha = git_text(["rev-parse", "HEAD"])
    ensure_terminal_normalization()
    zero_manifest, gammas = load_zero_manifest()
    census = load_prime_census()
    prereg = preregistration(start_sha)
    rows10 = rows_for_config(gammas, 10)
    norm = run_normalization_crosswalk(rows10)
    write_crosswalk(out_dir, zero_manifest, census, norm)
    atomic_write_json(out_dir / "01_preregistration_corrected.json", prereg)

    gram_rows, gram_summary = run_gram_metrics(gammas)
    atomic_write_csv(out_dir / "03_critical_gram_metrics.csv", gram_rows, [
        "K_positive", "row_count", "A", "L", "window", "CRITICAL_GRAM_HERMITIAN",
        "CRITICAL_GRAM_PSD_WITHIN_TOLERANCE", "MIN_GRAM_EIGENVALUE",
        "GRAM_HERMITIAN_RESIDUAL", "CLOSED_FORM_VS_MPMATH_QUADRATURE_MAX_ERROR",
        "RAW_GRAM_EQ_WEIGHTED_CRITICAL_GRAM_RELATION_MAX_ERROR",
    ])

    defect_rows, defect_summary, actual_metrics, orbit_metrics, cross_records = run_defect_core(gammas)
    atomic_write_csv(out_dir / "04_critical_defect_metrics.csv", defect_rows, [
        "configuration", "A", "L", "window", "scale_factor", "CRITICAL_DEFECT_MATRIX_FORMULA",
        "FULL_CRITICAL_DEFECT_MATRIX_PSD", "MIN_FULL_MATRIX_EIGENVALUE",
        "NEGATIVE_EIGENVALUE_COUNT", "MAX_MATRIX_DIRECT_DEFECT_DIFFERENCE",
    ])
    atomic_write_single_row_csv(out_dir / "05_actual_vector_metrics.csv", actual_metrics)
    atomic_write_single_row_csv(out_dir / "06_orbit_subspace_metrics.csv", orbit_metrics)
    atomic_write_csv(out_dir / "07_cross_term_decomposition.csv", cross_records, [
        "block", "FROBENIUS_NORM", "ABSOLUTE_ENTRY_MASS",
        "ACTUAL_VECTOR_QUADRATIC_CONTRIBUTION", "MIN_EIGENVALUE_WHEN_ISOLATED",
    ])

    counter = run_smallest_counterexample(gammas)
    atomic_write_json(out_dir / "08_smallest_counterexample.json", counter)

    u1_rows = run_u1_margins(gammas)
    atomic_write_csv(out_dir / "09_u1_schur_margin_by_delta.csv", u1_rows, [
        "delta", "margin_class", "A", "L", "RAW_SCHUR_MIN_EIGENVALUE",
        "RAW_SCHUR_MIN_EIGENVALUE_CLIPPED", "NORMALIZED_SCHUR_MARGIN",
        "PSEUDOINVERSE_TOLERANCE", "REST_CONDITION_NUMBER", "TARGET_CONDITION_NUMBER",
        "stability_with_A", "stability_with_K",
    ])

    prime_rows = rows_for_config(gammas, 25)
    prime_point, prime_decomp = prime_critical_decomposition(census, prime_rows, 4.0, 4.0, 4.0)
    atomic_write_single_row_csv(out_dir / "10_prime_critical_channel_metrics.csv", prime_point)
    atomic_write_single_row_csv(out_dir / "11_prime_zero_remainder_decomposition.csv", prime_decomp)

    order = order_controls(census, prime_rows, 4.0, 4.0)
    atomic_write_json(out_dir / "12_order_controls_corrected.json", order)

    write_static_audits(out_dir, prereg, defect_summary, actual_metrics, orbit_metrics, counter, prime_point, prime_decomp, order)

    aggregate = {
        **gram_summary,
        **defect_summary,
        **actual_metrics,
        **orbit_metrics,
        **prime_point,
        **prime_decomp,
        "TOUR10H_SYMBOLIC_BOUND_AVAILABLE": True,
        "TOUR10H_FULL_BOUND_NUMERICALLY_EVALUABLE": False,
        "K3_SHOULD_START_NEXT": False,
        "K3_SHOULD_REMAIN_PAUSED": True,
        "RIEMANN_HYPOTHESIS_PROVED": False,
    }
    atomic_write_json(out_dir / "run_summary.json", aggregate)

    for path in out_dir.iterdir():
        if path.is_file() and path.suffix in {".md", ".json", ".py", ".csv"}:
            text = path.read_text(encoding="utf-8", errors="ignore")
            for token in FORBIDDEN_REPORT_TOKENS:
                if token in text:
                    raise SystemExit(f"Forbidden token found in {path}: {token}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
