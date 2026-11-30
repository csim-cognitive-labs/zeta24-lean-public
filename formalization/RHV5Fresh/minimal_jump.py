"""Saut minimal imposé par la grammaire d'écarts (écart AVANT, 0-basé, rang 0 = 2).

Chaîne (lecture B) : q_1 = 2 ; cellule de z(n) = C- < q_n ≤ C+ ; y = π(C+(n)) ;
q_{n+1} = p(y) (0-basé : p(0)=2) = premier premier > C+(n).
Écart engagé par C+(n) : g = nPrimeGap(y-1) = p(y) - p(y-1), avec p(y-1) ≤ C+(n) < p(y).
Saut minimal J(n) = q_{n+1} - C+(n) = p(y) - C+(n)  (0 < J ≤ g).
Avance réelle du contact : A(n) = C+(n+1) - C+(n)  (théorème : A ≥ J car q_{n+1} ≤ C+(n+1)).
Avance du contact inférieur : B(n) = C-(n+1) - C+(n)  (non-chevauchement ⇔ B > 0).
"""
import mpmath as mp
from sympy import prime, primepi, nextprime, prevprime
mp.mp.dps = 25
beta = mp.mpf(1) / 2
N = 200

def cell(T, phi, p):
    x = (T * mp.log(p) - phi) / mp.pi
    k = int(mp.ceil(x)) - 1
    Cm = mp.exp((phi + k * mp.pi) / T); Cp = mp.exp((phi + (k + 1) * mp.pi) / T)
    assert Cm < p <= Cp
    return k, Cm, Cp

rows = []
q = 2
for n in range(1, N + 1):
    T = mp.im(mp.zetazero(n)); phi = mp.atan(T / beta)
    k, Cm, Cp = cell(T, phi, q)
    y = int(primepi(int(mp.floor(Cp))))          # nombre de premiers ≤ C+ = rang 0-basé du suivant
    pnext = int(prime(y + 1))                    # sympy 1-basé : prime(y+1) = p_0based(y)
    pleft = int(prime(y))                        # p_0based(y-1) ≤ C+
    assert pleft <= Cp < pnext and pnext == nextprime(int(mp.floor(Cp)))
    g = pnext - pleft
    J = pnext - Cp
    rows.append((n, T, q, k, Cm, Cp, y, pleft, pnext, g, J))
    q = pnext

# somme des écarts : q_n = 2 + Σ_{i<rang(q_n)} g(i)
from sympy import primerange
for n, T, q, k, Cm, Cp, y, pl, pn, g, J in rows[:50]:
    r = int(primepi(q)) - 1
    s = 2 + sum(int(prime(i + 2)) - int(prime(i + 1)) for i in range(r))
    assert s == q, (n, q, s)

print("n    T_n       q_n   C+(n)      p(y-1) p(y)  g    J=p(y)-C+   A=C+(n+1)-C+(n)  A≥J   B=C-(n+1)-C+(n)")
fails_A = 0; fails_B = 0; J_eq_g = 0; ratios = []
for i, (n, T, q, k, Cm, Cp, y, pl, pn, g, J) in enumerate(rows):
    if i + 1 < len(rows):
        n2, T2, q2, k2, Cm2, Cp2 = rows[i + 1][:6]
        A = Cp2 - Cp; B = Cm2 - Cp
        okA = A >= J
        if not okA: fails_A += 1
        if B <= 0: fails_B += 1
        ratios.append(float(A / J))
        if n <= 20 or not okA:
            print(f"{n:<4} {float(T):<9.3f} {q:<5} {float(Cp):<10.3f} {pl:<6} {pn:<5} {g:<4} {float(J):<11.3f} {float(A):<16.3f} {str(okA):<5} {float(B):.3f}")
print(f"\nA ≥ J (C+ avance d'au moins le saut minimal) échoue : {fails_A}/{N-1}")
print(f"B > 0 (non-chevauchement) échoue : {fails_B}/{N-1}")
print(f"0 < J ≤ g : {sum(1 for r in rows if 0 < r[10] <= r[9])}/{N}")
print(f"min A/J = {min(ratios):.4f}, médiane = {sorted(ratios)[len(ratios)//2]:.3f}, max = {max(ratios):.3f}")
