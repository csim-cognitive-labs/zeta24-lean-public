import mpmath as mp
from sympy import primepi, nextprime
mp.mp.dps = 30
N = 200
q = 2; eq = 0; first_ne = None; ranks = []
for n in range(1, N+1):
    T = mp.im(mp.zetazero(n)); phi = mp.atan(T/mp.mpf("0.5"))
    k = int(mp.ceil((T*mp.log(q) - phi)/mp.pi)) - 1
    Cp = mp.exp((phi + (k+1)*mp.pi)/T)
    r = int(primepi(q)) - 1   # 0-based rank of anchor
    ranks.append((n, q, r, k))
    if r == n-1: eq += 1
    elif first_ne is None: first_ne = (n, q, r)
    q = int(nextprime(int(mp.floor(Cp))))
print("rank(q_n) = n-1 :", eq, "/", N, " first mismatch:", first_ne)
print("rank(q_200) =", ranks[-1][2], " chainAddress k_200 =", ranks[-1][3])
print("sample:", ranks[:8], ranks[95:100])
