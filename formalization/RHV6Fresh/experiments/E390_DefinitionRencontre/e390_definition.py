import numpy as np, math, mpmath, json, time
t0=time.time()
X1=300_000; P0=200
Z=np.loadtxt('../data/odlyzko_zeros1_first5000.txt')
N=X1+1
sv=np.ones(N,bool); sv[:2]=False
for i in range(2,int(N**0.5)+1):
    if sv[i]: sv[i*i::i]=False
pr=np.nonzero(sv)[0]
Lam=np.zeros(N)
for p in pr:
    q=p; lp=math.log(p)
    while q<N: Lam[q]=lp; q*=p
m=np.arange(N,dtype=np.float64); A=np.cumsum(Lam); B=np.cumsum(m*Lam)
P=pr[pr>=P0].astype(np.float64)
S=A[P.astype(int)]-B[P.astype(int)]/P
c1=float(mpmath.diff(mpmath.zeta,-1)/mpmath.zeta(-1))
bg=P/2-math.log(2*math.pi)+c1/P-sum(P**(-2*n-2)/((2*n+1)*(2*n+2)) for n in range(8))
R_real=S-bg; logP=np.log(P)
def zsum(g,x):
    o=np.zeros_like(x)
    for i in range(0,len(g),250):
        rho=0.5+1j*g[i:i+250,None]
        o+=np.sum(-2*np.real(np.exp(rho*np.log(x)[None,:])/(rho*(rho+1))),axis=0)
    return o
def basis(w):
    z=np.exp((0.5+1j*w)*logP); return np.diff(z.real),np.diff(z.imag)
def fit(y,w):
    dr,di=basis(w); M=np.stack([dr,-di],1)
    s,*_=np.linalg.lstsq(M,y,rcond=None); pred=M@s
    return complex(s[0],s[1]),1-np.sum((y-pred)**2)/np.sum(y**2)
def meet_sign(r):
    s=np.sign(r); i=np.nonzero(s[:-1]*s[1:]<0)[0]
    return logP[i]+(logP[i+1]-logP[i])*(-r[i])/(r[i+1]-r[i])
out={}
# Etape 1 reconstitution
yR=np.diff(R_real); rec=[]
for n in (8,100,1000,5000):
    e=np.diff(zsum(Z[:n],P)); rec.append({'N':n,'erreur_relative_incrementsL2':float(np.linalg.norm(yR-e)/np.linalg.norm(yR))})
    print('RECONSTITUTION',rec[-1],flush=True)
out['reconstitution']=rec
def run(R,label):
    rows=[]
    for k in range(8):
        r=R-(zsum(Z[:k],P) if k else 0); y=np.diff(r)
        # A
        mt=meet_sign(r); wA=math.pi/float(np.median(np.diff(mt)))
        # B: balayage grossier puis fin
        ws=np.arange(2.0,60.0,0.02); sc=[fit(y,w)[1] for w in ws]; w0=ws[int(np.argmax(sc))]
        wf=np.arange(w0-0.04,w0+0.04,0.001); sf=[fit(y,w)[1] for w in wf]; wB=float(wf[int(np.argmax(sf))])
        c,ex=fit(y,wB); rho=0.5+1j*wB; cf=-2/(rho*(rho+1))
        # C: part exacte de la formule a la frequence lue : reliquat
        dr,di=basis(wB); part=np.real(cf)*dr-np.imag(cf)*di
        reliq=float(np.linalg.norm(y-part)/np.linalg.norm(y))
        rows.append({'k':k,'A_freq':wA,'B_freq':wB,'B_part_expliquee':ex,'B_rapport_amplitude':abs(c)/abs(cf),
                     'B_decalage_calage_rad':float(np.angle(c/cf)),'B_espacement_rencontres_log':math.pi/wB,'C_reliquat_relatif':reliq})
        print(label,rows[-1],flush=True)
    return rows
out['reel']=run(R_real,'REEL'); out['jumeau']=run(zsum(Z[:5000],P),'JUMEAU')
out['controle']=[]
for k in range(8):
    g=float(Z[k]); r=out['reel'][k]
    out['controle'].append({'k':k,'hauteur_reelle':g,'erreur_A':abs(r['A_freq']-g)/g,'erreur_B':abs(r['B_freq']-g)/g})
    print('CONTROLE',out['controle'][-1])
out['duree_s']=round(time.time()-t0,1)
json.dump(out,open('e390_results.json','w'),indent=1); print('duree',out['duree_s'])
