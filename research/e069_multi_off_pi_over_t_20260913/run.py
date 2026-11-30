import math

TS = [
    14.134725141735, 21.022039638772, 25.010857580146,
    30.424876125860, 32.935061587739, 37.586178158826,
    40.918719012147, 43.327073280915, 48.005150881167,
    49.773832477672, 52.970321477714, 56.446247697063,
    59.347044002602, 60.831778524610, 65.112544048082,
]

KS = [4, 10, 14, 22, 26, 33, 37, 42, 50, 53, 60, 66, 70, 74, 81]
PIVOTS = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
LAMBDAS = [0.25, 0.5, 0.75, 1.0]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def primes_in(a: float, b: float):
    return [
        n for n in range(max(2, math.ceil(a - 1e-12)), math.floor(b + 1e-12) + 1)
        if is_prime(n)
    ]


def contacts(T: float, beta: float, k: int):
    c_minus = math.exp((math.atan(T / beta) + k * math.pi) / T)
    c_plus = math.exp((math.atan(T / beta) + (k + 1) * math.pi) / T)
    return c_minus, c_plus


def beta_grid(T: float):
    step = math.pi / T
    values = {0.5}
    for lam in LAMBDAS:
        unit = lam * step
        for j in range(-20, 21):
            beta = 0.5 + j * unit
            if 0.4 - 1e-12 <= beta <= 0.6 + 1e-12:
                values.add(round(beta, 15))
    return sorted(values)


def main():
    total = 0
    retained = 0
    for idx, (T, k, pivot) in enumerate(zip(TS, KS, PIVOTS), start=1):
        local = []
        for beta in beta_grid(T):
            c_minus, c_plus = contacts(T, beta, k)
            primes = primes_in(c_minus, c_plus)
            total += 1
            ok = primes == [pivot]
            retained += int(ok)
            local.append((beta, c_minus, c_plus, primes, ok))
        min_margin = min(min(pivot - x[1], x[2] - pivot) for x in local)
        print(
            idx, T, math.pi / T, len(local), local[0][0], local[-1][0],
            pivot, min_margin, all(x[4] for x in local)
        )
    print('TOTAL', total)
    print('RETAINED', retained)
    assert total == 163
    assert retained == 163


if __name__ == '__main__':
    main()
