import numpy as np, math, mpmath, json, time, sys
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
def zpart(g,x,beta=0.5):
    rho=beta+1j*g[:,None]; return -2*np.real(np.exp(rho*np.log(x)[None,:])/(rho*(rho+1)))
def zsum(g,x):
    o=np.zeros_like(x)
    for i in range(0,len(g),250): o+=zpart(g[i:i+250],x).sum(0)
    return o
def cexact(beta,T): rho=beta+1j*T; return -2/(rho*(rho+1))
edges=np.linspace(logP[0],logP[-1],NB+1); blk=np.minimum(np.searchsorted(edges,logP[1:],side='right')-1,NB-1)
rowsets=[np.nonzero(blk==b)[0] for b in range(NB)]+[np.arange(len(logP)-1)]  # derniers = global
LAB=['bloc%d'%b for b in range(NB)]+['global']
def cols(beta,w):
    z=np.exp((beta+1j*w)*logP); return np.diff(z.real),-np.diff(z.imag)
def fitrows(cl,yy,idx):
    M=np.stack([c[idx] for c in cl],1); s,*_=np.linalg.lstsq(M,yy[idx],rcond=None)
    res=yy[idx]-M@s; return s,1-np.sum(res**2)/np.sum(yy[idx]**2),np.linalg.cond(M)
# ---- hauteurs synthetiques
Ts=[]
for k in (1,10,100,1000):
    a,b=Z[k-1],Z[k]; T=(a+b)/2; sp=b-a
    d=float(np.min(np.abs(Z-T)))
    print(f'T* k={k}: gamma_k={a:.6f} gamma_k+1={b:.6f} T*={T:.6f} espacement={sp:.6f} dist_zero_plus_proche={d:.6f} ratio={d/sp:.4f}',flush=True)
    if d<0.25*sp or T in Z: print('ECHEC: T* trop proche d un zero connu'); sys.exit(1)
    Ts.append((k,T,sp,d))
DELTAS=(0.01,0.05,0.10)
Ztot=zsum(Z[:5000],P)
rr=R-Ztot   # reste reel
def read_on(yy,T):
    ws=np.arange(T-1.0,T+1.0,0.01); ex=np.zeros((len(ws),len(rowsets)))
    for i,w in enumerate(ws):
        cl=cols(0.5,w)
        for j,idx in enumerate(rowsets): ex[i,j]=fitrows(cl,yy,idx)[1]
    out=[]; cref=cexact(0.5,T)
    for j,idx in enumerate(rowsets):
        w0=ws[int(np.argmax(ex[:,j]))]; wf=np.arange(w0-0.01,w0+0.01,0.0005)
        sc=[fitrows(cols(0.5,w),yy,idx)[1] for w in wf]; wB=float(wf[int(np.argmax(sc))])
        s,e,_=fitrows(cols(0.5,wB),yy,idx); c=complex(s[0],s[1])
        out.append({'portee':LAB[j],'freq_lue':wB,'ecart_freq_a_Tstar':wB-T,'rapport_amplitude':abs(c)/abs(cref),
                    'decalage_calage_rad':float(np.angle(c/cref)),'non_explique':float(1-e)})
    return out
def read_on_fixed(yy,w,T):
    out=[]
    for j,idx in enumerate(rowsets):
        s,e,_=fitrows(cols(0.5,w),yy,idx); out.append(abs(complex(s[0],s[1])))
    return out
def read_two_fixed(yy,w,delta):
    cl=list(cols(0.5-delta,w))+list(cols(0.5+delta,w)); out=[]
    for idx in rowsets:
        s,e,cd=fitrows(cl,yy,idx); out.append((float(math.hypot(abs(complex(s[0],s[1])),abs(complex(s[2],s[3])))),float(cd)))
    return out
res={'M1':[],'M2':[],'M3':[],'M4':[],'T_etoiles':[{'k':k,'T':T,'espacement':sp,'dist_plus_proche':d} for k,T,sp,d in Ts]}
M1ok=True
for k,T,sp,d in Ts:
    for dl in DELTAS:
        pair=zpart(np.array([T]),P,0.5-dl)[0]+zpart(np.array([T]),P,0.5+dl)[0]
        yy=np.diff(Ztot+pair-Ztot)   # JUMEAU : reste apres retrait des 5000 parts ON
        cl=list(cols(0.5-dl,T))+list(cols(0.5+dl,T))
        s,e,cd=fitrows(cl,yy,rowsets[-1])
        cm=complex(s[0],s[1]); cp=complex(s[2],s[3]); ce1=cexact(0.5-dl,T); ce2=cexact(0.5+dl,T)
        r={'k':k,'delta':dl,'monde':'JUMEAU','rapport_amp_moins':abs(cm)/abs(ce1),'rapport_amp_plus':abs(cp)/abs(ce2),
           'calage_moins_rad':float(np.angle(cm/ce1)),'calage_plus_rad':float(np.angle(cp/ce2)),'cond':float(cd)}
        r['ok']=bool(abs(r['rapport_amp_moins']-1)<1e-9 and abs(r['rapport_amp_plus']-1)<1e-9 and abs(r['calage_moins_rad'])<1e-9 and abs(r['calage_plus_rad'])<1e-9)
        M1ok&=r['ok']; res['M1'].append(r); print('M1 JUMEAU',r,flush=True)
if not M1ok:
    print('M1 NON EXACT: script faux, rien d autre lu'); json.dump(res,open('e393_results.json','w'),indent=1); sys.exit(2)
for k,T,sp,d in Ts:
    for dl in DELTAS:
        pair=zpart(np.array([T]),P,0.5-dl)[0]+zpart(np.array([T]),P,0.5+dl)[0]
        yj=np.diff(pair); yo=read_on(yj,T)
        res['M2'].append({'k':k,'delta':dl,'monde':'JUMEAU','lectures':yo})
        for o in yo: print('M2 JUMEAU',k,dl,o,flush=True)
        # M3 : reste reel
        yr=np.diff(rr)
        ref_on=read_on_fixed(yj,T,T); ref_two=math.hypot(abs(cexact(0.5-dl,T)),abs(cexact(0.5+dl,T)))
        a_on=read_on_fixed(yr,T,T); a_two=read_two_fixed(yr,T,dl)
        noise_on=[read_on_fixed(yr,T+o,T) for o in (-1.0,-0.5,0.5,1.0)]
        noise_two=[read_two_fixed(yr,T+o,dl) for o in (-1.0,-0.5,0.5,1.0)]
        m3=[]
        for j in range(len(rowsets)):
            non=float(np.mean([n[j] for n in noise_on])); ntw=float(np.mean([n[j][0] for n in noise_two]))
            m3.append({'portee':LAB[j],'ON_amp_reelle_a_Tstar':a_on[j],'ON_amp_couple_synth':ref_on[j],'ON_rapport_au_couple':a_on[j]/ref_on[j],
                       'ON_bruit_moyen_Tstar_pm':non,'ON_rapport_au_bruit':a_on[j]/non,
                       'DEUX_amp_reelle_a_Tstar':a_two[j][0],'DEUX_cond':a_two[j][1],'DEUX_rapport_au_couple_exact':a_two[j][0]/ref_two,
                       'DEUX_bruit_moyen':ntw,'DEUX_rapport_au_bruit':a_two[j][0]/ntw})
        res['M3'].append({'k':k,'delta':dl,'monde':'REEL','lectures':m3}); print('M3 REEL',k,dl,m3[-1],flush=True)
        # M4
        y4=np.diff(rr+pair); r4=read_on(y4,T)
        diffs=[{'portee':a['portee'],'d_freq':b['freq_lue']-a['freq_lue'],'d_rapport_amplitude':b['rapport_amplitude']-a['rapport_amplitude'],
                'd_calage_rad':float(np.angle(np.exp(1j*(b['decalage_calage_rad']-a['decalage_calage_rad'])))),'d_non_explique':b['non_explique']-a['non_explique']} for a,b in zip(yo,r4)]
        res['M4'].append({'k':k,'delta':dl,'monde':'SYNTHETIQUE_SUR_REEL','lectures':r4,'ecart_a_M2':diffs})
        for o,dd in zip(r4,diffs): print('M4 SYNTHETIQUE_SUR_REEL',k,dl,o,'ecartM2',dd,flush=True)
res['duree_s']=round(time.time()-t0,1); json.dump(res,open('e393_results.json','w'),indent=1); print('duree',res['duree_s'])
