import numpy as np, math, mpmath, json, time
t0=time.time(); X1=300_000; P0=200; NB=4
Z=np.loadtxt('../data/odlyzko_zeros1_first5000.txt')
N=X1+1; sv=np.ones(N,bool); sv[:2]=False
for i in range(2,int(N**0.5)+1):
    if sv[i]: sv[i*i::i]=False
pr=np.nonzero(sv)[0]; Lam=np.zeros(N)
for p in pr:
    q=p; lp=math.log(p)
    while q<N: Lam[q]=lp; q*=p
m=np.arange(N,dtype=np.float64); A=np.cumsum(Lam); B=np.cumsum(m*Lam)
P=pr[pr>=P0].astype(np.float64); S=A[P.astype(int)]-B[P.astype(int)]/P
c1=float(mpmath.diff(mpmath.zeta,-1)/mpmath.zeta(-1))
bg=P/2-math.log(2*math.pi)+c1/P-sum(P**(-2*n-2)/((2*n+1)*(2*n+2)) for n in range(8))
R=S-bg; logP=np.log(P)
def zpart(g,x):
    rho=0.5+1j*g[:,None]; return -2*np.real(np.exp(rho*np.log(x)[None,:])/(rho*(rho+1)))
def zsum(g,x):
    o=np.zeros_like(x)
    for i in range(0,len(g),250): o+=zpart(g[i:i+250],x).sum(0)
    return o
def fit(y,w):
    z=np.exp((0.5+1j*w)*logP); M=np.stack([np.diff(z.real),-np.diff(z.imag)],1)
    s,*_=np.linalg.lstsq(M,y,rcond=None); return complex(s[0],s[1])
y=np.diff(R); edges=np.linspace(logP[0],logP[-1],NB+1); blk=np.minimum(np.searchsorted(edges,logP[1:],side='right')-1,NB-1)
out={'M1':[]}
for n in (8,100,1000,5000):
    e=np.diff(zsum(Z[:n],P)); r=y-e
    out['M1'].append({'N':n,'erreur_par_bloc':[float(np.linalg.norm(r[blk==b])/np.linalg.norm(y[blk==b])) for b in range(NB)]})
    print('M1',out['M1'][-1],flush=True)
Ztot=zsum(Z[:5000],P)
def m2(Rv,label):
    rows=[]
    for k in range(8):
        part_k=zpart(Z[k:k+1],P)[0]
        others=(Ztot if label=='JUMEAU' else Ztot)-part_k
        yy=np.diff(Rv-others)
        ws=np.arange(Z[k]-1.0,Z[k]+1.0,0.01)
        def expl(w):
            z=np.exp((0.5+1j*w)*logP); M=np.stack([np.diff(z.real),-np.diff(z.imag)],1)
            s,*_=np.linalg.lstsq(M,yy,rcond=None); return 1-np.sum((yy-M@s)**2)/np.sum(yy**2)
        sc=[expl(w) for w in ws]; w0=ws[int(np.argmax(sc))]
        wf=np.arange(w0-0.01,w0+0.01,0.0005); wB=float(wf[int(np.argmax([expl(w) for w in wf]))])
        c=fit(yy,wB); rho=0.5+1j*wB; cf=-2/(rho*(rho+1))
        ypart=np.diff(part_k)
        rows.append({'k':k,'freq_lue':wB,'rapport_amplitude':abs(c)/abs(cf),'decalage_calage_rad':float(np.angle(c/cf)),
                     'erreur_relative_reste_vs_part_exacte':float(np.linalg.norm(yy-ypart)/np.linalg.norm(ypart))})
        print(label,rows[-1],flush=True)
    return rows
out['M2_reel']=m2(R,'REEL')
# jumeau: monde construit par la formule sur 5000 zeros (queue nulle)
out['M2_jumeau']=m2(Ztot,'JUMEAU')
out['duree_s']=round(time.time()-t0,1); json.dump(out,open('e391_results.json','w'),indent=1); print('duree',out['duree_s'])
