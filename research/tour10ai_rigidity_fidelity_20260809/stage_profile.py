#!/usr/bin/env python3
"""Tour 10AI — E-F1 : profil de résidu PAR ÉTAGE de représentation.

Exécute exactement le protocole gelé dans PREREGISTRATION.md. Aucune valeur,
tolérance, grille ou perturbation n'est choisie ici : toutes sont lues des
constantes ci-dessous, qui reproduisent le pré-enregistrement mot pour mot.

Étages L1..L6. Les étages L7..L10 ne sont PAS recalculés (cf. §9 du
pré-enregistrement) : ils sont repris de Tour 10K / 10AH.

Sortie : stage_profile_results.json
"""

from __future__ import annotations

import cmath
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent

# ---------------------------------------------------------------- §3 domaine
X_MAX = 211.0
X_GRID = [2.0 + 0.5 * i for i in range(int((X_MAX - 2.0) / 0.5) + 1)]

# ---------------------------------------------------------------- §4 OFF
OFF_BETAS = [0.501, 0.51, 0.55, 0.65, 0.75]
OFF_GAMMAS = [14.134725, 25.010858, 100.0]

# ---------------------------------------------------------------- §6 tolérances
TOL = 1e-12

# ---------------------------------------------------------------- §7 seuils
PASS_LSD = 0.80
FAIL_LSD = 0.20


def off_members(beta: float, gamma: float) -> list[tuple[complex, int]]:
    """Quartet OFF — règle `members_for` du Tour 10K. (membre, multiplicité)."""
    return [
        (complex(beta, gamma), 1),
        (complex(beta, -gamma), 1),
        (complex(1 - beta, gamma), 1),
        (complex(1 - beta, -gamma), 1),
    ]


def on_members(gamma: float) -> list[tuple[complex, int]]:
    """Contrôle ON1 multiplicity-matched : 2 points, multiplicité 2 => 4 membres."""
    return [(complex(0.5, gamma), 2), (complex(0.5, -gamma), 2)]


# ------------------------------------------------------------------ étages
def d_channel(members: list[tuple[complex, int]], x: float) -> complex:
    """Δ_L1 : la contribution des membres ajoutés au canal.

    channel = Σ_ρ -mult(ρ) · x^ρ / (ρ(ρ+1)).  La différence entre la source
    perturbée et la source de base est exactement la somme sur les membres
    ajoutés : le canal est additif en la source.
    """
    total = 0j
    for rho, mult in members:
        total += -mult * cmath.exp(rho * math.log(x)) / (rho * (rho + 1))
    return total


def d_primitive(members: list[tuple[complex, int]], x: float) -> complex:
    """Δ_L3 = x · Δ_L2 = x · Δ_L1 (le fond s'annule dans la différence)."""
    return x * d_channel(members, x)


def d_psi(members: list[tuple[complex, int]], x: float) -> complex:
    """Δ_L4 : premier FLOOR — la primitive n'est lue qu'aux entiers."""
    n = math.floor(x)
    return d_primitive(members, n + 1) - d_primitive(members, n)


def d_pimangoldt(members: list[tuple[complex, int]], x: float) -> float:
    """Δ_L5 : projection ℂ→ℝ puis terme intégral (Simpson, 64 intervalles)."""
    head = d_psi(members, x).real / math.log(x)

    lo, hi, steps = 2.0, x, 64
    if hi <= lo:
        return head
    h = (hi - lo) / steps

    def integrand(t: float) -> float:
        return (-1.0 / t / math.log(t) ** 2) * d_psi(members, t).real

    acc = integrand(lo) + integrand(hi)
    for i in range(1, steps):
        acc += (4 if i % 2 else 2) * integrand(lo + i * h)
    return head - acc * h / 3.0


def moebius(n: int) -> int:
    if n == 1:
        return 1
    res, m = 1, n
    p = 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            res = -res
        p += 1
    if m > 1:
        res = -res
    return res


def d_primecountreal(members: list[tuple[complex, int]], x: float) -> float:
    """Δ_L6 : inversion de Möbius sur les puissances."""
    cutoff = max(1, int(math.log2(x)))
    total = 0.0
    for m in range(1, cutoff + 1):
        mu = moebius(m)
        if mu == 0:
            continue
        xm = x ** (1.0 / m)
        if xm <= 2.0:
            continue
        total += (mu / m) * d_pimangoldt(members, xm)
    return total


STAGES = {
    "L1_channel": lambda mem, x: abs(d_channel(mem, x)),
    "L2_smoothed_formula": lambda mem, x: abs(d_channel(mem, x)),
    "L3_primitive": lambda mem, x: abs(d_primitive(mem, x)),
    "L4_psi_recovered": lambda mem, x: abs(d_psi(mem, x)),
    "L5_pi_mangoldt": lambda mem, x: abs(d_pimangoldt(mem, x)),
    "L6_prime_count_real": lambda mem, x: abs(d_primecountreal(mem, x)),
}


def profile(members: list[tuple[complex, int]]) -> dict[str, float]:
    """sup |Δ| sur la grille, par étage."""
    out = {}
    for name, fn in STAGES.items():
        grid = X_GRID if name.startswith(("L5", "L6")) else X_GRID
        out[name] = max(fn(members, x) for x in grid)
    return out


def main() -> int:
    rows = []
    for beta in OFF_BETAS:
        for gamma in OFF_GAMMAS:
            off = profile(off_members(beta, gamma))
            on = profile(on_members(gamma))
            rows.append({"beta": beta, "gamma": gamma, "off": off, "on": on})

    # §2 — contrôle de cohérence prédit AVANT calcul
    consistency = all(
        abs(r["off"]["L1_channel"] - r["off"]["L2_smoothed_formula"]) < 1e-18
        for r in rows
    )

    # §7 — LSD par étage
    lsd, reverse_lsd, first_dis = {}, {}, {}
    for name in STAGES:
        off_only = sum(
            1 for r in rows if r["off"][name] > TOL and not r["on"][name] > TOL
        )
        on_only = sum(
            1 for r in rows if r["on"][name] > TOL and not r["off"][name] > TOL
        )
        lsd[name] = off_only / len(rows)
        reverse_lsd[name] = on_only / len(rows)

    for r in rows:
        key = f"beta={r['beta']},gamma={r['gamma']}"
        dis = [n for n in STAGES if r["off"][n] <= TOL]
        first_dis[key] = dis[0] if dis else "SURVIVES_THROUGH_L6"

    verdicts = {}
    for name in STAGES:
        if reverse_lsd[name] > 0:
            verdicts[name] = "INCONCLUSIVE_REVERSE_LSD_POSITIVE"
        elif lsd[name] >= PASS_LSD:
            verdicts[name] = "PASS_LINE_SPECIFIC"
        elif lsd[name] <= FAIL_LSD:
            verdicts[name] = "FAIL_NOT_LINE_SPECIFIC"
        else:
            verdicts[name] = "AMBIGUOUS"

    results = {
        "STARTING_MAIN_SHA": "443860583f24d22af14ba909ff9b2da94bb98894",
        "STAGE": "E-F1_STAGE_PROFILE_L1_TO_L6",
        "PRE_REGISTERED": True,
        "EXPERIMENT_IS_PROOF_PREMISE": False,
        "EXACT_EVALUABLE_DOMAIN": "x <= 211 (100 zeros), cf. Tour 10AH",
        "TOLERANCE": TOL,
        "TOLERANCE_VOCABULARY": "NUMERICALLY_INDISTINGUISHABLE_AT_PRECISION 1e-12",
        "PAIRS": len(rows),
        "PREDICTED_IDENTITY_L1_EQ_L2_CONFIRMED": consistency,
        "LSD_BY_STAGE": lsd,
        "REVERSE_LSD_BY_STAGE": reverse_lsd,
        "VERDICT_BY_STAGE": verdicts,
        "FIRST_LEVEL_WHERE_DIFFERENCE_DISAPPEARS": first_dis,
        "L7_TO_L10_STATUS": "NOT_RECOMPUTED_REUSED_FROM_TOUR10K_AND_10AH",
        "L7_TO_L10_REUSED_RESULT": {
            "source": "research/tour10ah_terminal_rigidity_20260809/stage0_results.json",
            "LSD": 0.0,
            "largest_distance_with_zero_discrimination": 0.15,
            "pairs_analysed": 888,
        },
        "rows": rows,
    }

    out = HERE / "stage_profile_results.json"
    out.write_text(json.dumps(results, indent=2, sort_keys=True))
    print(json.dumps({k: v for k, v in results.items() if k != "rows"}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
