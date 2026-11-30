from __future__ import annotations

import math

# TRUE-ZERO-ONLY dataset.  beta = 1/2 for the 15 externally cross-checked
# nontrivial zeta zeros used by the project.  C_minus is the frozen corrected
# true-contact left endpoint from E45; C_plus at stage 1 is reconstructed only
# from the exact tangent width law log(C_plus/C_minus) = pi/T.
ROWS = [
    (1, 14.13472514173469379045725198356247027078, 3, 2.71195878535671347873929),
    (2, 21.02203963877155499262847959389690277733, 5, 4.79713227445535778991462),
    (3, 25.01085758014568876321379099256282181866, 7, 6.17515219595166496651429),
    (4, 30.42487612585951321031189753058409132018, 11, 10.2037030468185244738199),
    (5, 32.93506158773918969066236896407490348881, 13, 12.5197501184103126439632),
    (6, 37.58617815882567125721776348070533282141, 17, 16.4397267689328268433142),
    (7, 40.91871901214749518739812691463325439573, 19, 17.793212164200738722974),
    (8, 43.32707328091499951949612216540680578265, 23, 21.7879323065745949278663),
    (9, 48.00515088116715972794247274942751604169, 29, 27.23888823076773467772),
    (10, 49.77383247767230218191678467856372405772, 31, 29.270397379050759035448),
    (11, 52.97032147771446064414729660888099006383, 37, 36.1612727147333637648356),
    (12, 56.44624769706339480436775947670612755278, 41, 40.4874067892833605352445),
    (13, 59.3470440026023530796536486749922190311, 43, 41.7559981802716184114394),
    (14, 60.83177852460980984425990182452400380291, 47, 46.8681497413547159700484),
    (15, 65.11254404808160666087505425318370502935, 53, 51.0164140411903470572989),
]

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]


def prime_powers(a: float, b: float):
    out = []
    for q in PRIMES:
        if q > b:
            break
        v = q
        k = 1
        while v <= b:
            if a < v <= b:
                out.append((v, q, k))
            v *= q
            k += 1
    return sorted(out)


def main():
    bracket_count = 0
    theta_exact_count = 0
    psi_pivot_only_count = 0
    for z, T, pivot, cminus in ROWS:
        j = PRIMES.index(pivot)
        pred, succ = PRIMES[j - 1], PRIMES[j + 1]
        cplus = cminus * math.exp(math.pi / T)
        bracket = pred < cminus < pivot < cplus < succ
        bracket_count += int(bracket)

        pp = prime_powers(cminus, cplus)
        prime_terms = [(v, q, k) for (v, q, k) in pp if k == 1]
        theta_exact = prime_terms == [(pivot, pivot, 1)]
        theta_exact_count += int(theta_exact)
        psi_pivot_only = pp == [(pivot, pivot, 1)]
        psi_pivot_only_count += int(psi_pivot_only)

        print(
            z, f"T={T:.12f}", pred, f"C-={cminus:.12f}", pivot,
            f"C+={cplus:.12f}", succ, f"prime_powers={pp}"
        )

    print("BRACKET_PRED_CMINUS_PIVOT_CPLUS_SUCC", bracket_count, "/15")
    print("THETA_INCREMENT_IS_LOG_PIVOT", theta_exact_count, "/15")
    print("PSI_INCREMENT_IS_LOG_PIVOT_ONLY", psi_pivot_only_count, "/15")


if __name__ == "__main__":
    main()
