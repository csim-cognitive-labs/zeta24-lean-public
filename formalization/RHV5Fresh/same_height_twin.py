"""Deux zéros de même hauteur T : z = (1/2, T) sur la chaîne réelle, jumeau w = (β_w, T).
Lecture (a) même barreau : cellule de w à l'adresse k_z (lue, clause ii).
Lecture (b) chaîne : q_w = premier premier > C+(z), cellule de w contenant q_w.
Pour chaque lecture on compare ce que « pointe » la cellule : y = π(C+), plus grand
premier ≤ C+ (p(y-1)), bloc de premiers de la cellule, ancre suivante p(y).
"""
import mpmath as mp
from sympy import prime, primepi, nextprime, primerange
mp.mp.dps = 30
N = 200
betas_w = [mp.mpf(b) for b in ("0.1", "0.25", "0.4", "0.6", "0.75", "0.9")]

def contacts(T, phi, k):
    return mp.exp((phi + k * mp.pi) / T), mp.exp((phi + (k + 1) * mp.pi) / T)

def cell_of(T, phi, p):
    k = int(mp.ceil((T * mp.log(p) - phi) / mp.pi)) - 1
    Cm, Cp = contacts(T, phi, k)
    assert Cm < p <= Cp
    return k, Cm, Cp

def pointed(Cm, Cp):
    y = int(primepi(int(mp.floor(Cp))))
    block = list(primerange(int(mp.floor(Cm)) + 1, int(mp.floor(Cp)) + 1))
    return y, (int(prime(y)) if y >= 1 else None), block, int(prime(y + 1))

# chaîne réelle sur la ligne
chain = []
q = 2
for n in range(1, N + 1):
    T = mp.im(mp.zetazero(n)); phi = mp.atan(T / mp.mpf("0.5"))
    k, Cm, Cp = cell_of(T, phi, q)
    chain.append((n, T, phi, q, k, Cm, Cp))
    q = int(nextprime(int(mp.floor(Cp))))

print("Lecture (a) — même barreau k_z pour le jumeau :")
print("β_w    y égal   p(y-1) égal  bloc égal   fenêtre max |C+(z)-C+(w)|")
for bw in betas_w:
    same_y = same_left = same_block = 0; wmax = 0
    for (n, T, phi, q, k, Cm, Cp) in chain:
        phiw = mp.atan(T / bw)
        Cmw, Cpw = contacts(T, phiw, k)
        yz, lz, bz, _ = pointed(Cm, Cp); yw, lw, bwk, _ = pointed(Cmw, Cpw)
        same_y += yz == yw; same_left += lz == lw; same_block += bz == bwk
        wmax = max(wmax, abs(Cp - Cpw))
    print(f"{float(bw):<6} {same_y}/{N}   {same_left}/{N}      {same_block}/{N}     {float(wmax):.4f}")

print("\nLecture (b) — chaîne (q_w = premier premier > C+(z)) :")
print("β_w    k_w=k_z  k_w=k_z+1  k_w>k_z+1   y_w=y_z   p(y-1) égal   ancre suivante égale")
for bw in betas_w:
    eq = p1 = gt = sy = sl = sn = 0
    for (n, T, phi, q, k, Cm, Cp) in chain:
        phiw = mp.atan(T / bw)
        qw = int(nextprime(int(mp.floor(Cp))))
        kw, Cmw, Cpw = cell_of(T, phiw, qw)
        yz, lz, bz, nz = pointed(Cm, Cp); yw, lw, bwk, nw = pointed(Cmw, Cpw)
        eq += kw == k; p1 += kw == k + 1; gt += kw > k + 1
        sy += yz == yw; sl += lz == lw; sn += nz == nw
    print(f"{float(bw):<6} {eq:<8} {p1:<10} {gt:<10}  {sy}/{N}     {sl}/{N}        {sn}/{N}")

# lecture (a) : les exceptions (y différent) — un premier tombe dans la fenêtre
print("\nExceptions lecture (a), β_w = 0.9 :")
for (n, T, phi, q, k, Cm, Cp) in chain:
    phiw = mp.atan(T / mp.mpf("0.9"))
    Cmw, Cpw = contacts(T, phiw, k)
    yz = int(primepi(int(mp.floor(Cp)))); yw = int(primepi(int(mp.floor(Cpw))))
    if yz != yw:
        print(f"  n={n} T={float(T):.3f} C+(z)={float(Cp):.4f} C+(w)={float(Cpw):.4f} y_z={yz} y_w={yw}")
