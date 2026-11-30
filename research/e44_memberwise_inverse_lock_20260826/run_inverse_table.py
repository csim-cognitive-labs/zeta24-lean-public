from __future__ import annotations

import json
from pathlib import Path
import mpmath as mp

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "RESULTS.json"
mp.mp.dps = 80

GAMMAS = [mp.mpf(x) for x in [
    "14.13472514173469379045725198356247027078",
    "21.02203963877155499262847959389690277733",
    "25.01085758014568876321379099256282181866",
    "30.42487612585951321031189753058409132018",
    "32.93506158773918969066236896407490348881",
    "37.58617815882567125721776348070533282141",
    "40.91871901214749518739812691463325439573",
    "43.32707328091499951949612216540680578265",
    "48.00515088116715972794247274942751604169",
    "49.77383247767230218191678467856372405772",
    "52.97032147771446064414729660888099006383",
    "56.44624769706339480436775947670612755278",
    "59.34704400260235307965364867499221903110",
    "60.83177852460980984425990182452400380291",
    "65.11254404808160666087505425318370502935",
]]
PRIMES = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
BETAS = [("off_0_6", mp.mpf("0.6")), ("on_0_5", mp.mpf("0.5")), ("off_0_4", mp.mpf("0.4"))]

def phase(beta, gamma):
    return mp.atan2(gamma, beta)

def branch_containing(beta, gamma, m, x):
    return int(mp.floor((gamma * mp.log(x) / m - phase(beta, gamma)) / mp.pi))

def contacts(beta, gamma, m, k):
    ph = phase(beta, gamma)
    return (mp.exp(m * (ph + k * mp.pi) / gamma),
            mp.exp(m * (ph + (k + 1) * mp.pi) / gamma))

def sieve(limit):
    keep = [True] * (limit + 1)
    keep[:2] = [False, False]
    for p in range(2, int(limit**0.5)+1):
        if keep[p]:
            for q in range(p*p, limit+1, p):
                keep[q] = False
    return [n for n, ok in enumerate(keep) if ok]

ALL_PRIMES = sieve(1000)

def primes_in(L, R):
    return [p for p in ALL_PRIMES if L < p <= R]

rows = []
for n, (gamma, target) in enumerate(zip(GAMMAS, PRIMES), 1):
    row = {"n": n, "gamma": mp.nstr(gamma, 50), "prime_target": target,
           "target_conditioned": {}, "zero_only_first_prime": {}}
    for label, beta in BETAS:
        # Control A: target-conditioned inversion. This is NOT a zero-only recovery
        # because target is used to choose the branch.
        k = branch_containing(beta, gamma, 1, target)
        L, R = contacts(beta, gamma, 1, k)
        row["target_conditioned"][label] = {
            "branch": k, "left": mp.nstr(L, 30), "right": mp.nstr(R, 30),
            "primes": primes_in(L, R)
        }

        # Control B: target-free natural rule = first prime-bearing cell.
        # Since cells are ordered, this is the cell containing 2.
        k2 = branch_containing(beta, gamma, 1, 2)
        L2, R2 = contacts(beta, gamma, 1, k2)
        row["zero_only_first_prime"][label] = {
            "branch": k2, "left": mp.nstr(L2, 30), "right": mp.nstr(R2, 30),
            "primes": primes_in(L2, R2)
        }
    rows.append(row)

summary = {
    "target_conditioned_same_branch_all_15": all(
        len({r["target_conditioned"][label]["branch"] for label, _ in BETAS}) == 1
        for r in rows),
    "target_conditioned_same_unique_target_prime_all_15": all(
        all(r["target_conditioned"][label]["primes"] == [r["prime_target"]]
            for label, _ in BETAS) for r in rows),
    "target_conditioned_branch_sequence":
        [r["target_conditioned"]["on_0_5"]["branch"] for r in rows],
    "zero_only_first_prime_rule_returns_2_all_45": all(
        all(r["zero_only_first_prime"][label]["primes"] == [2]
            for label, _ in BETAS) for r in rows),
    "memberwise_zero_to_prime_recovery_proved": False,
    "rh_proved": False,
}
OUT.write_text(json.dumps({
    "experiment": "E44 inverse-table memberwise placement audit",
    "stage": 1,
    "rows": rows,
    "summary": summary,
}, indent=2), encoding="utf-8")
print(json.dumps(summary, indent=2))
