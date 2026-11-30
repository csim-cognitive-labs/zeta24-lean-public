from mpmath import mp, mpf, atan, exp, pi, log, nstr
from sympy import primerange
mp.dps=50
def th(be,g): return atan(g/be)
def cell(be,g,b,s):
    t=th(be,g); return exp((t+b*pi)/g), exp((t+(b+s)*pi)/g)
def pivot(be,g,b,s):
    L,R=cell(be,g,b,s)
    if R>10**7: return ('TOO_BIG',None,None)
    ps=[p for p in primerange(2,int(R)+2) if L<p<=R]
    return (ps, ps[len(ps)//2] if ps else None, len(ps))

g=mpf('14.134725141735')
print("=== STEP F under the CORRECTED rule: does member pivot differ from mirror pivot? ===")
print("gamma=14.1347 (Z1), stage s=1, OFF beta=0.25 (mirror 0.75)")
print(f"{'b':>4} {'member cell':>26} {'primes':>14} {'piv':>5} | {'mirror cell':>26} {'primes':>14} {'piv':>5} | {'DISTINCT?':>9}")
be=mpf('0.25')
for b in [4,10,22,40,60,80,100,120,150,200,260,300]:
    Lm,Rm=cell(be,g,b,1); Lx,Rx=cell(1-be,g,b,1)
    pm,vm,cm=pivot(be,g,b,1); px,vx,cx=pivot(1-be,g,b,1)
    if pm=='TOO_BIG': print(f"{b:>4}  (cells beyond 1e7, stopped)"); break
    d = 'YES' if vm!=vx else 'no'
    print(f"{b:>4} ({float(Lm):>11.3f},{float(Rm):>11.3f}] {str(pm)[:14]:>14} {str(vm):>5} | ({float(Lx):>11.3f},{float(Rx):>11.3f}] {str(px)[:14]:>14} {str(vx):>5} | {d:>9}")

print()
print("=== INHABITATION: is the cell ever EMPTY (pivot undefined)? beta=1/2, s=1 ===")
empty=0; tot=0
for b in range(1,120):
    ps,v,c = pivot(mpf('0.5'),g,b,1); tot+=1
    if c==0: empty+=1
    if b<=30: print(f"  b={b:>3}: primes in cell = {str(ps):<22} count={c}  {'<-- EMPTY, pivot UNDEFINED' if c==0 else ''}")
print(f"  ... over b=1..119 (gamma=14.13, s=1): {empty}/{tot} cells are EMPTY -> pivot undefined")
