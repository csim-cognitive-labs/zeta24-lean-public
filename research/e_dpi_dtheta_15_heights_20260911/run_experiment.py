from __future__ import annotations
import json
from pathlib import Path
import mpmath as mp
from sympy import primerange, isprime

mp.mp.dps = 50

GAMMAS = [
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
    "59.3470440026023530796536486749922190311",
    "60.83177852460980984425990182452400380291",
    "65.11254404808160666087505425318370502935",
]
PRIMES_TARGET = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

STAGE = 1
BRANCH = 0  # kappa=0, principal-branch control diagnostic -- same convention
            # already used by every prior E44 script in this repository.
            # The Lean master itself notes this is NOT the verified
            # historical event address; this script is diagnostic only,
            # never a Lean production input (no kappa is chosen inside Lean).

BETA_ON = mp.mpf(1) / 2
BETA_DIRECT = mp.mpf(3) / 5      # beta = .6
BETA_REFLECTED = mp.mpf(2) / 5   # beta = .4


def contacts(beta, gamma, stage=STAGE, branch=BRANCH):
    phase = mp.atan2(gamma, beta)
    a = mp.exp(stage * (phase + branch * mp.pi) / gamma)
    b = mp.exp(stage * (phase + (branch + 1) * mp.pi) / gamma)
    return a, b


def primes_in(lo: mp.mpf, hi: mp.mpf):
    """Primes p with lo < p <= hi (float bracket, safe for these magnitudes)."""
    lo_f, hi_f = float(lo), float(hi)
    lo_i = int(mp.floor(lo))
    hi_i = int(mp.ceil(hi)) + 1
    found = []
    for p in primerange(max(2, lo_i), hi_i + 1):
        if lo_f < p <= hi_f:
            found.append(p)
    return found


def theta_weight(lo, hi):
    return sum(mp.log(p) for p in primes_in(lo, hi))


def main():
    rows = []
    for n, (gamma_text, p_target) in enumerate(zip(GAMMAS, PRIMES_TARGET), 1):
        gamma = mp.mpf(gamma_text)

        a_direct, b_direct = contacts(BETA_DIRECT, gamma)      # beta=.6
        a_on, b_on = contacts(BETA_ON, gamma)                  # beta=.5
        a_refl, b_refl = contacts(BETA_REFLECTED, gamma)       # beta=.4

        # A = direct cell (.6), J = on cell (.5), B = reflected cell (.4)
        # ordering check
        ordered = a_direct < a_on < a_refl and b_direct < b_on < b_refl

        primes_A = primes_in(a_direct, b_direct)
        primes_J = primes_in(a_on, b_on)
        primes_B = primes_in(a_refl, b_refl)

        # left/right difference bands between the OFF mirror pair (.6 vs .4)
        left_band = (min(a_direct, a_refl), max(a_direct, a_refl))
        right_band = (min(b_direct, b_refl), max(b_direct, b_refl))

        D_pi_L = len(primes_in(*left_band))
        D_pi_R = len(primes_in(*right_band))
        D_theta_L = float(theta_weight(*left_band))
        D_theta_R = float(theta_weight(*right_band))

        rows.append({
            "n": n,
            "gamma": gamma_text,
            "target_prime": p_target,
            "ordered_direct_lt_on_lt_reflected": bool(ordered),
            "N_A": len(primes_A), "primes_A": primes_A,
            "N_J": len(primes_J), "primes_J": primes_J,
            "N_B": len(primes_B), "primes_B": primes_B,
            "D_pi_L": D_pi_L, "D_pi_R": D_pi_R,
            "D_theta_L": D_theta_L, "D_theta_R": D_theta_R,
            "D_theta_R_minus_D_theta_L": D_theta_R - D_theta_L,
        })

    n_J_hit = sum(1 for r in rows if r["primes_J"] == [r["target_prime"]])
    n_A_empty = sum(1 for r in rows if r["N_A"] == 0)
    n_B_empty = sum(1 for r in rows if r["N_B"] == 0)
    n_Dpi_eq = sum(1 for r in rows if r["D_pi_L"] == r["D_pi_R"])
    n_Dpi_le1 = sum(1 for r in rows if r["D_pi_L"] <= 1 and r["D_pi_R"] <= 1)

    summary = {
        "experiment": "D_pi / D_theta diagnostic on 15 real zero heights, branch=0 control",
        "scientific_scope": "COUNTERFACTUAL_DIAGNOSTIC_NOT_ZETA_ZERO_PRODUCTION",
        "beta_direct": "3/5", "beta_on": "1/2", "beta_reflected": "2/5",
        "branch_kappa": BRANCH,
        "note": "branch=0 is the principal-branch control used by every prior "
                "E44 script in this repo; the Lean master flags it as NOT the "
                "verified historical event address. Never used as a Lean "
                "production input.",
        "J_hits_target_prime_count": f"{n_J_hit}/15",
        "A_empty_count": f"{n_A_empty}/15",
        "B_empty_count": f"{n_B_empty}/15",
        "D_pi_L_eq_D_pi_R_count": f"{n_Dpi_eq}/15",
        "D_pi_both_le_1_count": f"{n_Dpi_le1}/15",
        "rows": rows,
    }
    out = Path("RESULTS.json")
    out.write_text(json.dumps(summary, indent=2, default=str), encoding="utf-8")
    print(json.dumps({k: v for k, v in summary.items() if k != "rows"}, indent=2))
    for r in rows:
        print(f"n={r['n']:2d} gamma={float(mp.mpf(r['gamma'])):8.3f} p*={r['target_prime']:3d} "
              f"N_A={r['N_A']} N_J={r['N_J']} N_B={r['N_B']} "
              f"D_pi_L={r['D_pi_L']} D_pi_R={r['D_pi_R']} "
              f"D_th_L={r['D_theta_L']:.4f} D_th_R={r['D_theta_R']:.4f}")


if __name__ == "__main__":
    main()
