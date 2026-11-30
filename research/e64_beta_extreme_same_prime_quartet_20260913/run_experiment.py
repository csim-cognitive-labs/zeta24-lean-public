#!/usr/bin/env python3
"""E64 — beta-extreme envelope for same-prime mirror collision.

This is a geometric falsification/control experiment. It never asserts a synthetic
beta as a zeta zero. The beta->0+ and beta->1- limits are used only to compute
the maximal cell envelope allowed by 0<Re(rho)<1 at fixed true-zero height T.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

ROWS = [
    (1,14.13472514173469379045725198356247027078,3,4),
    (2,21.02203963877155499262847959389690277733,5,10),
    (3,25.01085758014568876321379099256282181866,7,14),
    (4,30.42487612585951321031189753058409132018,11,22),
    (5,32.93506158773918969066236896407490348881,13,26),
    (6,37.58617815882567125721776348070533282141,17,33),
    (7,40.91871901214749518739812691463325439573,19,37),
    (8,43.32707328091499951949612216540680578265,23,42),
    (9,48.00515088116715972794247274942751604169,29,50),
    (10,49.77383247767230218191678467856372405772,31,53),
    (11,52.97032147771446064414729660888099006383,37,60),
    (12,56.44624769706339480436775947670612755278,41,66),
    (13,59.3470440026023530796536486749922190311,43,70),
    (14,60.83177852460980984425990182452400380291,47,74),
    (15,65.11254404808160666087505425318370502935,53,81),
]

def is_prime(n: int) -> bool:
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d*d <= n:
        if n % d == 0: return False
        d += 2
    return True


def primes_in(a: float, b: float) -> list[int]:
    return [n for n in range(math.floor(a)+1, math.floor(b)+1) if is_prime(n)]


def phase(beta: float, T: float) -> float:
    if beta == 0.0:
        return math.pi/2
    return math.atan(T/beta)


def contact(beta: float, T: float, k: int) -> float:
    return math.exp((phase(beta,T)+k*math.pi)/T)


def cell(beta: float, T: float, k: int, m: int=1) -> tuple[float,float]:
    a = contact(beta,T,k)
    b = contact(beta,T,k+m)
    return (min(a,b),max(a,b))


def all_beta_intersection(T: float, k: int, m: int=1) -> tuple[float,float]:
    # max left edge occurs at beta->0+; min right edge at beta->1-
    return cell(0.0,T,k,m)[0], cell(1.0,T,k,m)[1]


def beta_critical_right(T: float, p: int, k: int) -> float | None:
    """Solve R_beta=p when the solution lies on the physical branch 0<beta<1."""
    theta = T*math.log(p) - (k+1)*math.pi
    b = T/math.tan(theta)
    return b if 0.0 < b < 1.0 else None


def run() -> dict:
    rows=[]
    all_stage1=0
    all_stage2=0
    singleton_stage2=0
    for idx,T,p,k in ROWS:
        lo1,hi1=all_beta_intersection(T,k,1)
        ps1=primes_in(lo1,hi1)
        safe1=lo1 < p <= hi1
        all_stage1 += int(safe1)

        lo2,hi2=all_beta_intersection(T,k,2)
        ps2=primes_in(lo2,hi2)
        safe2=lo2 < p <= hi2
        all_stage2 += int(safe2)
        singleton_stage2 += int(ps2 == [p])

        bc=beta_critical_right(T,p,k)
        pair_window = None
        if bc is not None:
            pair_window=[1.0-bc,bc]

        rows.append({
            "zero_index":idx,"T":T,"pivot":p,"k":k,
            "max_full_beta_shift_fraction_of_unit_width":math.atan(1.0/T)/math.pi,
            "stage1_all_beta_intersection":[lo1,hi1],
            "stage1_intersection_primes":ps1,
            "stage1_pivot_in_all_beta_cells":safe1,
            "beta_critical_right":bc,
            "mirror_pair_safe_beta_window":pair_window,
            "stage2_all_beta_intersection":[lo2,hi2],
            "stage2_intersection_primes":ps2,
            "stage2_pivot_in_all_beta_cells":safe2,
            "stage2_intersection_singleton_pivot":ps2 == [p],
        })

    result={
        "experiment":"E64 beta-extreme same-prime quartet envelope",
        "proof_premise":False,
        "interpretation":"limits beta->0+,1- bound geometry only; they are not asserted zeros",
        "stage1_pivot_in_all_beta_cells":f"{all_stage1}/15",
        "stage2_pivot_in_all_beta_cells":f"{all_stage2}/15",
        "stage2_intersection_singleton_pivot":f"{singleton_stage2}/15",
        "quartet":"beta+iT, (1-beta)+iT, beta-iT, (1-beta)-iT",
        "rows":rows,
    }
    out=Path(__file__).with_name("RESULTS.json")
    out.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    return result

if __name__ == "__main__":
    r=run()
    print(json.dumps({k:r[k] for k in (
        "stage1_pivot_in_all_beta_cells",
        "stage2_pivot_in_all_beta_cells",
        "stage2_intersection_singleton_pivot")},indent=2))
