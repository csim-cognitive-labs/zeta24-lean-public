"""Tour 10X: complex-pole retrieval for the same-height multiplicity diagnostic.

This module does NOT modify the canonical Tour 10T pipeline. It imports it for the
prime-only signal construction and replaces ONLY the final step of
`esprit_frequencies`, which throws the pole modulus away and deduplicates on the
argument alone:

    freqs = np.array(sorted(set(np.round(freqs, 6))))

That operation merges exactly the two poles this tour must distinguish. Here the
full complex pole is kept and deduplication, when applied at all, is on the
complex pole.

PURITY: no zeta-zero routine, no zero manifest, no height table. Only the Tour 10T
library and universal numerics.
"""

from __future__ import annotations

import math
import sys
from pathlib import Path

import numpy as np

TOUR10T = Path(__file__).resolve().parents[1] / "tour10t_prime_to_zero_recovery_20260806"
if str(TOUR10T) not in sys.path:
    sys.path.insert(0, str(TOUR10T))

import prime_zero_recovery as pzr  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Exact forward model derived in PREREGISTRATION.md §2
# ---------------------------------------------------------------------------

def r_of_member(gamma: float, delta: float) -> complex:
    """r-coordinate of the member rho = (1/2 + delta) + i*gamma."""
    return complex(gamma, -delta)


def orbit_r_values(gamma: float, delta: float) -> list[complex]:
    """r-coordinates of the full reflection/conjugation orbit of a member.

    delta == 0 collapses the orbit to two distinct members {rho, conj rho};
    delta != 0 gives four distinct members.
    """
    if delta == 0.0:
        return [complex(gamma, 0.0), complex(-gamma, 0.0)]
    return [
        complex(gamma, -delta),   # rho
        complex(-gamma, -delta),  # conj rho
        complex(-gamma, delta),   # 1 - rho
        complex(gamma, delta),    # 1 - conj rho
    ]


def synthetic_O(u, members, sigma: float) -> np.ndarray:
    """O(u) = sum over members of h_u(r) = 2 cos(r u) exp(-sigma^2 r^2 / 2).

    `members` is a list of (gamma, delta, weight). The result is real up to
    round-off because every orbit is closed under r -> conj(r).
    """
    u = np.asarray(u, dtype=np.float64)
    total = np.zeros_like(u, dtype=np.complex128)
    for gamma, delta, weight in members:
        for r in orbit_r_values(gamma, delta):
            total += weight * 2.0 * np.cos(r * u) * np.exp(-(sigma ** 2) * (r ** 2) / 2.0)
    imag_scale = float(np.max(np.abs(total.imag)))
    real_scale = float(np.max(np.abs(total.real))) or 1.0
    assert imag_scale / real_scale < 1e-9, f"orbit not conjugate-closed: {imag_scale/real_scale}"
    return total.real


def expected_poles(gamma: float, delta: float, du: float) -> list[complex]:
    """Poles predicted by the derivation, on the positive-argument side."""
    if delta == 0.0:
        return [complex(math.cos(gamma * du), math.sin(gamma * du))]
    out = []
    for sign in (+1.0, -1.0):
        modulus = math.exp(sign * delta * du)
        out.append(modulus * complex(math.cos(gamma * du), math.sin(gamma * du)))
    return out


# ---------------------------------------------------------------------------
# 2. Complex-pole ESPRIT (Tour 10T matrix pencil, modulus retained)
# ---------------------------------------------------------------------------

def esprit_complex_poles(signal, order: int, use_longdouble: bool = False):
    """Matrix-pencil poles of a real signal, WITHOUT discarding the modulus.

    Identical Hankel/SVD/pencil construction to `pzr.esprit_frequencies`; the
    only difference is that the complex eigenvalues are returned as-is.
    """
    dtype = np.longdouble if use_longdouble else np.float64
    x = np.asarray(signal, dtype=dtype)
    nsig = len(x)
    L = min(order * 3, nsig // 2 - 1)
    L = max(L, order + 2)
    K = nsig - L
    if K < L:
        L = nsig // 2
        K = nsig - L

    H = np.empty((L, K), dtype=dtype)
    for i in range(L):
        H[i, :] = x[i:i + K]

    # SVD/lstsq/eig are float64 kernels; longdouble only stabilises the Hankel
    # assembly, which is where catastrophic cancellation would bite first.
    H64 = np.asarray(H, dtype=np.float64)
    U, S, _ = np.linalg.svd(H64, full_matrices=False)
    m = min(order, len(S))
    Us = U[:, :m]
    Phi, *_ = np.linalg.lstsq(Us[:-1, :], Us[1:, :], rcond=None)
    return np.linalg.eigvals(Phi), S


def poles_to_records(poles, du: float, band=(0.0, np.inf), min_modulus=1e-8):
    """Full per-pole record. No deduplication, no frequency rounding."""
    out = []
    for z in poles:
        modulus = abs(z)
        if modulus <= min_modulus:
            continue
        argument = math.atan2(z.imag, z.real)
        gamma = argument / du
        if gamma <= 0 or not (band[0] <= gamma <= band[1]):
            continue
        out.append({
            "pole_real": float(z.real),
            "pole_imag": float(z.imag),
            "pole_argument": float(argument),
            "pole_modulus": float(modulus),
            "log_pole_modulus": float(math.log(modulus)),
            "frequency": float(gamma),
            # transverse parameter delta implied by the derivation: log|z| = delta*du
            "transverse_parameter": float(math.log(modulus) / du),
        })
    out.sort(key=lambda rec: rec["frequency"])
    return out


def dedup_complex(records, tol_arg=1e-9, tol_mod=1e-9):
    """Deduplicate on the COMPLEX pole, never on the argument alone."""
    kept = []
    for rec in records:
        dup = any(
            abs(rec["pole_argument"] - k["pole_argument"]) < tol_arg
            and abs(rec["pole_modulus"] - k["pole_modulus"]) < tol_mod
            for k in kept
        )
        if not dup:
            kept.append(rec)
    return kept


def group_by_angle(records, du: float, angle_tol_rad: float = 1e-3):
    """Cluster poles sharing an argument. One group == one recovered height."""
    groups = []
    for rec in sorted(records, key=lambda r: r["pole_argument"]):
        placed = False
        for g in groups:
            if abs(rec["pole_argument"] - g["angle"]) <= angle_tol_rad:
                g["members"].append(rec)
                g["angle"] = float(np.mean([m["pole_argument"] for m in g["members"]]))
                placed = True
                break
        if not placed:
            groups.append({"angle": rec["pole_argument"], "members": [rec]})
    for g in groups:
        mods = [m["pole_modulus"] for m in g["members"]]
        g["height"] = g["angle"] / du
        g["multiplicity"] = len(g["members"])
        g["moduli"] = sorted(mods)
        g["modulus_product"] = float(np.prod(mods))
        g["max_abs_log_modulus"] = float(max(abs(math.log(m)) for m in mods))
    return groups


# ---------------------------------------------------------------------------
# 3. Amplitude / residual bookkeeping
# ---------------------------------------------------------------------------

def amplitude_and_residual(u, y, records, sigma):
    """Least-squares amplitude of each recovered frequency and the fit residual."""
    if not records:
        return records, float(np.linalg.norm(y))
    gammas = np.array([r["frequency"] for r in records], dtype=np.float64)
    coef, pred, resid = pzr.linear_amplitude_fit(u, y, gammas, sigma)
    n = len(gammas)
    amp = np.sqrt(coef[:n] ** 2 + coef[n:] ** 2)
    for rec, a in zip(records, amp):
        rec["amplitude"] = float(a)
    return records, float(np.linalg.norm(resid) / max(np.linalg.norm(y), 1e-300))
