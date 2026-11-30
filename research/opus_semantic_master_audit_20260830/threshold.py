from mpmath import mp, mpf, atan, exp, pi, log
from sympy import primerange
mp.dps=50
def th(be,g): return atan(g/be)
def piv(be,g,b,s=1):
    t=th(be,g); L,R=exp((t+b*pi)/g), exp((t+(b+s)*pi)/g)
    if R>2*10**7: return 'BIG'
    ps=[p for p in primerange(2,int(R)+2) if L<p<=R]
    return ps[len(ps)//2] if ps else None

g=mpf('14.134725141735')
print("=== Branch b at which member/mirror pivots FIRST differ (step F), s=1, gamma=14.1347 ===")
print("Predicted: need L*|k-1| > log L, i.e. L > gamma*log(L)/|theta-theta'|")
print(f"{'beta':>6} {'|dtheta|':>14} {'|k-1|':>12} {'first b with F':>15} {'predicted b':>12}")
for bes in ['0.10','0.20','0.25','0.30','0.40','0.45','0.48','0.49']:
    be=mpf(bes); d=abs(th(be,g)-th(1-be,g)); k=d/g
    first=None
    for b in range(1,300):
        a,c = piv(be,g,b), piv(1-be,g,b)
        if a=='BIG' or c=='BIG': break
        if a is not None and c is not None and a!=c: first=b; break
    # predicted: solve L = g*log L / d  -> then b = (g*log L - theta)/pi
    Lp=mpf(10)
    for _ in range(200): Lp = g*log(Lp)/d
    bp=(g*log(Lp)-th(be,g))/pi
    print(f"{float(be):>6.2f} {float(d):>14.6f} {float(k):>12.6f} {str(first):>15} {float(bp):>12.1f}")

print()
print("=== 'about 3 primes in the cell': for which branches does the count equal 3? (gamma=14.1347,s=1) ===")
cnt={}
for b in range(1,60):
    t=th(mpf('0.5'),g); L,R=exp((t+b*pi)/g), exp((t+(b+1)*pi)/g)
    if R>2*10**7: break
    n=len([p for p in primerange(2,int(R)+2) if L<p<=R]); cnt[b]=n
print("  b:count ->", ", ".join(f"{b}:{n}" for b,n in list(cnt.items())[:34]))
print(f"  branches with EXACTLY 3 primes: {[b for b,n in cnt.items() if n==3]}")
print(f"  branches with 0 primes (pivot UNDEFINED): {[b for b,n in cnt.items() if n==0]}")
print(f"  max count seen up to b={max(cnt)}: {max(cnt.values())}")
