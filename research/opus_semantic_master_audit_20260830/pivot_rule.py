from mpmath import mp, mpf, atan, exp, pi, log, nstr
from sympy import primerange, isprime
mp.dps=40

rows=[  # gamma, historical L, historical R, historical pivot, historical window
 ('Z1', mpf('14.134725141735'), mpf('2.711958785357'), mpf('3.386956682246'), 3,  '2,3,5'),
 ('Z2', mpf('21.022039638772'), mpf('4.797132274455'), mpf('5.570367919385'), 5,  '3,5,7'),
 ('Z3', mpf('25.010857580146'), mpf('6.175152195952'), mpf('7.001627926974'), 7,  '5,7,11'),
 ('Z4', mpf('30.424876125860'), mpf('10.203703046819'),mpf('11.313628568043'),11, '7,11,13'),
]
def th(be,g): return atan(g/be)

print("=== 1. Recover (branch, stage) from the historical contacts (beta=1/2) ===")
for name,g,L,R,piv,win in rows:
    t=th(mpf('0.5'),g)
    b=(g*log(L)-t)/pi; bs=(g*log(R)-t)/pi
    print(f"  {name}: branch={float(b):.6f}  branch+stage={float(bs):.6f}  -> b={round(float(b))}, s={round(float(bs))-round(float(b))}")

print()
print("=== 2. USER'S RULE vs the /2 rule, on the historical rows ===")
print(f"  {'':4} {'cell (L,R]':>34} {'primes inside':>16} {'middle':>7} {'pivot':>6} {'OK?':>4} | {'(L+R)/2':>10} {'=pivot?':>8}")
for name,g,L,R,piv,win in rows:
    ps=[p for p in primerange(2,int(R)+2) if L<p<=R]
    mid = ps[len(ps)//2] if ps else None
    mean=(L+R)/2
    print(f"  {name}: ({nstr(L,12):>15},{nstr(R,12):>15}] {str(ps):>16} {str(mid):>7} {piv:>6} {'YES' if mid==piv else 'NO':>4} | {float(mean):>10.4f} {'YES' if abs(mean-piv)<1e-9 else 'NO':>8}")
