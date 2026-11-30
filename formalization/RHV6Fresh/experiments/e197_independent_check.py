import csv, math, random
from mpmath import mp, mpf, mpc, zeta, diff, log, exp, atan, pi, sqrt, re
mp.dps = 30
D = "e197_window_comparison/"
pts = list(csv.DictReader(open(D+"e197_points_36.csv")))
mem = list(csv.DictReader(open(D+"e197_membres.csv")))
pri = list(csv.DictReader(open(D+"e197_premiers.csv")))
gam = [mpf(l.strip()) for l in open("data/odlyzko_zeros1_first5000.txt") if l.strip()]
NS = 80000
lam = [0.0]*(NS+1)
isp = [True]*(NS+1); isp[0]=isp[1]=False
for i in range(2,int(NS**.5)+1):
    if isp[i]:
        for j in range(i*i,NS+1,i): isp[j]=False
for p in range(2,NS+1):
    if isp[p]:
        q=p
        while q<=NS: lam[q]=math.log(p); q*=p
lam = [mpf(v) if False else v for v in lam]
L0 = diff(zeta,0)/zeta(0); L1 = diff(zeta,-1)/zeta(-1)
def S(x):
    x=mpf(x); N=int(mp.ceil(x))-1
    return sum(mpf(lam[n])*(1-n/x) for n in range(1,N+1) if lam[n])
def B(x):
    x=mpf(x)
    return x/2-L0+L1/x+sum(-x**(-2*n-2)/((-2*n-2)*(-2*n-1)) for n in range(60))
rho=[mpc(mpf(1)/2,g) for g in gam]
def t(n,x):
    r=rho[n-1]; return 2*re(-mp.power(x,r)/(r*(r+1)))
res=[]; npass=nfail=0
def rep(name,ok,msg):
    global npass,nfail
    res.append(f"{name}: {'PASS' if ok else 'FAIL'} | {msg}")
    if ok: npass+=1
    else: nfail+=1
# check 1
rng=random.Random(197)
bypos={}
for r in pts: bypos.setdefault(r['position'],[]).append(r)
for pos,rows in bypos.items():
    samp=rng.sample(rows,60)
    mx={c:mpf(0) for c in "R G P_cert P_hist H K eps".split()}
    for r in samp:
        x=mpf(r['x']); n0=int(r['n0']); d=int(r['dernier'])
        Rv=S(x)-B(x)
        ts=[None]+[t(n,x) for n in range(1,5001)]
        G=sum(ts[n0:d+1]); Pc=sum(ts[1:4]); Ph=sum(ts[1:n0]) if n0>1 else mpf(0)
        H=Rv-Ph; K=H-G; eps=Rv-sum(ts[1:])
        for c,v in zip(mx,[Rv,G,Pc,Ph,H,K,eps]):
            mx[c]=max(mx[c],abs(v-mpf(r[c])))
    ok=all(mx[c]<=1e-8 for c in mx if c!='eps') and mx['eps']<=1e-7
    rep(f"check1[{pos}]",ok,"n=60 "+" ".join(f"{c}={float(v):.2e}" for c,v in mx.items()))
# check 2
m1=m2=m3=0.0
for r in pts:
    f=lambda c:float(r[c])
    s=lambda a,b:abs(a-b)/max(1,abs(b))
    m1=max(m1,s(f('H'),f('R')-f('P_hist'))); m2=max(m2,s(f('K'),f('H')-f('G'))); m3=max(m3,s(f('somme_premiers'),f('R')+f('fond')))
rep("check2",max(m1,m2,m3)<=1e-12,f"rows={len(pts)} H={m1:.2e} K={m2:.2e} somme_premiers={m3:.2e}")
# check 3
c=0; mx=mpf(0)
for r in pts:
    if r['type']=="contact":
        c+=1; g=gam[int(r['membre'])-1]; ex=exp((atan(2*g)+int(r['k'])*pi)/g)
        mx=max(mx,abs(mpf(r['x'])-ex)/ex)
rep("check3",mx<=1e-11,f"contact_rows={c} max_rel={float(mx):.2e}")
# check 4
mx=mpf(0); mT=mpf(0)
for r in mem:
    g=gam[int(r['member'])-1]; T=mpf(r['T']); rh=mpc(0.5,g)
    mT=max(mT,abs(T-g))
    for col,ex in (('phase',atan(2*g)),('pas_log',pi/g),('enveloppe_brute',2/abs(rh)),('enveloppe_lissee',2/(abs(rh)*abs(rh+1)))):
        mx=max(mx,abs(mpf(r[col])-ex)/abs(ex))
rep("check4",mx<=1e-12 and mT<=1e-8 if False else (mx<=1e-12 and mT<=1e-8),f"rows={len(mem)} max_rel={float(mx):.2e} max|T-gamma|={float(mT):.2e} (T given to 9 decimals; tolerance 1e-8 for T)")
# check 5
st=lambda p:"A" if p%6==5 else ("B" if p%6==1 else "-")
bad=0; cnt={}
for r in pri:
    p=int(r['p']); q=int(r['p_suivant']); e=int(r['ecart'])
    ok=isp[p] and isp[q] and q>p and not any(isp[k] for k in range(p+1,q)) and e==q-p and int(r['magnitude_a'])==e//6 and int(r['classe_r'])==e%6 and abs(float(r['Lambda'])-math.log(p))<1e-12 and r['transition']==st(p)+st(q)
    bad+=not ok
    k=(r['position'],r['m']); a=cnt.setdefault(k,[0,0])
    if r['transition']=="AB": a[0]+=1
    if r['transition']=="BA": a[1]+=1
rep("check5a",bad==0,f"rows={len(pri)} bad={bad}")
w=max(abs(a-b) for a,b in cnt.values())
rep("check5b",w<=1,f"groups={len(cnt)} max|AB-BA|={w}")
res.append(f"TOTAL PASS={npass} FAIL={nfail}")
open(D+"e197_independent_check.out","w").write("\n".join(res)+"\n")
print("\n".join(res))
