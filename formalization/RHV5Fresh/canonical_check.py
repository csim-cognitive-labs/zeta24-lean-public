import mpmath as mp
from sympy import prime
mp.mp.dps=25; beta=mp.mpf(1)/2
print("Condition compilée (thm_canonicalLaw_anchorsSeparate): C+(a) < p_{n+1}, avec p_n dans [C-(a), C+(a)).")
print("n   T_n        p_n  p_n+1   k*   C-(a)      C+(a)      p_n∈cell  C+(a)<p_n+1")
fails=0; N=60
for n in range(1,N+1):
    T=mp.im(mp.zetazero(n)); p=prime(n); q=prime(n+1)
    phi=mp.atan(T/beta); k=int(mp.floor((T*mp.log(p)-phi)/mp.pi))
    Cm=mp.exp((phi+k*mp.pi)/T); Cp=mp.exp((phi+(k+1)*mp.pi)/T)
    inside = Cm<=p<Cp; ok = Cp<q
    if not ok: fails+=1
    if n<=12 or not ok and fails<=8:
        print(f"{n:<3} {float(T):<10.4f} {p:<4} {q:<5}  {k:<4} {float(Cm):<10.4f} {float(Cp):<10.4f} {str(inside):<9} {ok}")
print(f"\nÉchecs de C+(a) < p_(n+1) sur n=1..{N} : {fails}/{N}")
