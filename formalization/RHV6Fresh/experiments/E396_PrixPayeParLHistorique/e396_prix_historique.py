# E396 : le prix d'un couple hors ligne est-il payable par l'historique ON seul ? (voir E396_PREREG.md, commit 35e22c21)
# Aucun ajustement de part : chaque zéro contribue exactement -2 Re(x^rho/(rho(rho+1))). Seule régression : pente log-log des résumés par bloc.
import numpy as np, math, mpmath, json, time, sys
t0=time.time(); X1=32_452_843; P0=200; NB=8; LAST=(4,5,6,7)
Z1=np.loadtxt('../data/odlyzko_zeros1_first5000.txt'); Z=np.loadtxt('../data/odlyzko_zeros6_2001052.txt')
assert len(Z1)==5000 and len(Z)==2001052 and np.all(np.diff(Z)>0) and np.allclose(Z[:5000],Z1)
N=X1+1; sv=np.ones(N,bool); sv[:2]=False
for i in range(2,int(N**0.5)+1):
    if sv[i]: sv[i*i::i]=False
pr=np.nonzero(sv)[0]; Lam=np.zeros(N); Lam[pr]=np.log(pr)
for p in pr[pr<=int(N**0.5)+1]:
    q=p*p; lp=math.log(p)
    while q<N: Lam[q]=lp; q*=p
A=np.cumsum(Lam); B=np.cumsum(np.arange(N,dtype=np.float64)*Lam); del Lam
c1=float(mpmath.diff(mpmath.zeta,-1)/mpmath.zeta(-1))
def bg(x): return x/2-math.log(2*math.pi)+c1/x-sum(x**(-2*n-2)/((2*n+1)*(2*n+2)) for n in range(8))
def Rf(x):
    k=np.floor(x).astype(np.int64); return A[k]-B[k]/x-bg(x)
P=pr[pr>=P0].astype(np.float64); p=P[:-1]; pn=P[1:]
print('crible fait',len(P),'premiers',round(time.time()-t0,1),'s',flush=True)
edges=np.linspace(math.log(P0),math.log(X1),NB+1); blk_all=np.minimum(np.searchsorted(edges,np.log(pn),side='right')-1,NB-1)
# échantillon : 1500 rencontres tirées uniformément en rang (graine 396), ordre du tirage conservé ; les 300 premières du tirage pour N=2 001 052
rng=np.random.default_rng(396); draw=rng.choice(len(p),1500,replace=False)
X=pn[draw]; LX=np.log(X); BLK=blk_all[draw]; SQ=np.sqrt(X); S300=slice(0,300)
Rlev=Rf(X)/SQ   # demande relative R(x)/sqrt(x), RÉEL premiers seuls
def blocks(a,x,blk):
    out=[]
    for b in range(NB):
        m=blk==b; n=int(m.sum())
        out.append({'bloc':b,'n':n,'x_median':float(np.median(x[m])) if n else None,'rms':float(np.sqrt(np.mean(a[m]**2))) if n else None,'max':float(a[m].max()) if n else None})
    return out
def slope(bl,key='rms'):
    for b in LAST:
        if bl[b]['n']==0: raise SystemExit('bloc vide parmi 4-7')
    xx=np.log([bl[b]['x_median'] for b in LAST]); yy=np.log([bl[b][key] for b in LAST])
    return float(np.polyfit(xx,yy,1)[0])   # seule régression : résumés par bloc
def pairlev(T,beta,lx):   # part exacte relative d'un zéro synthétique (beta+iT) : -2 Re(x^(beta-1/2+iT)/(rho(rho+1)))
    rho=beta+1j*T; return -2*np.real(np.exp((beta-0.5)*lx+1j*T*lx)/(rho*(rho+1)))
# ---- hauteurs synthétiques (règle E393)
def Tstar(k):
    a,b=Z1[k-1],Z1[k]; T=(a+b)/2; sp=b-a; d=float(np.min(np.abs(Z1-T)))
    if not(a<T<b) or d<0.25*sp or T in Z1: print('ECHEC T* trop proche d un zero connu',k); sys.exit(1)
    return T,sp,d
KS=(1,10,100,1000); DELTAS=(0.01,0.05,0.10); KP={1:100,10:100,100:10,1000:100}
TS={}
for k in set(KS)|set(KP.values()): TS[k]=Tstar(k)
res={'parametres':{'X1':X1,'P0':P0,'NB':NB,'blocs_pente':list(LAST),'graine':396,'nb_echantillon':1500,'nb_echantillon_N2M':300,'echantillon_N2M':'300 premiers du tirage (ordre du tirage, non trié)'},
     'T_etoiles':[{'k':k,'T':TS[k][0],'espacement':TS[k][1],'dist_plus_proche':TS[k][2],'ratio':TS[k][2]/TS[k][1]} for k in sorted(TS)]}
print('T*',[(k,round(TS[k][0],4)) for k in sorted(TS)],'effectif par bloc (1500)',[int((BLK==b).sum()) for b in range(NB)],'(300)',[int((BLK[S300]==b).sum()) for b in range(NB)],flush=True)
# ---- sommes ON par paquets : niveaux relatifs cumulés aux points de contrôle
CPS=[1,10,100,1000,5000,100000]
def step(acc,lx,g):
    rho=0.5+1j*g; c=1/(rho*(rho+1)); th=np.outer(g,lx)
    return acc-2*(c.real@np.cos(th)-c.imag@np.sin(th)), float(np.sum(1/(np.abs(rho)*np.abs(rho+1))))
ON={}; BND={}; acc=np.zeros(len(LX)); bnd=0.0; i0=0
for cp in CPS:
    while i0<cp:
        i1=min(i0+400,cp); acc,bb=step(acc,LX,Z[i0:i1]); bnd+=bb; i0=i1
    ON[cp]=acc.copy(); BND[cp]=bnd
print('ON <=100000 fait',round(time.time()-t0,1),'s',flush=True)
acc3=acc[S300].copy(); lx3=LX[S300]; bnd3=bnd; i0=100000
while i0<len(Z):
    i1=min(i0+2000,len(Z)); acc3,bb=step(acc3,lx3,Z[i0:i1]); bnd3+=bb; i0=i1
NFULL=len(Z); ON3=acc3; BND3=bnd3
print('ON 2M fait',round(time.time()-t0,1),'s',flush=True)
# ================= M0 : jumeaux (rien n'est lu avant leur succès) =================
m0={'a':[],'b':[],'c':[],'d':[]}; ok=True
rj=np.random.default_rng(3960); ia=rj.choice(1500,20,replace=False); xa=X[ia]; lxa=LX[ia]
for k in sorted(TS):
    for dl in DELTAS:
        rho=0.5+dl+1j*TS[k][0]; lev=np.abs(np.exp(rho*lxa)/(rho*(rho+1)))/np.sqrt(xa); th=xa**dl/(abs(rho)*abs(rho+1))
        e=float(np.max(np.abs(lev-th)/th)); m0['a'].append({'k':k,'delta':dl,'err_rel_max':e,'ok':bool(e<1e-10)}); ok&=e<1e-10
for N_,lev,bd in ((5000,ON[5000],BND[5000]),(100000,ON[100000],BND[100000]),(NFULL,ON3,BND3)):
    mx=float(np.max(np.abs(lev))); m0['b'].append({'N':N_,'max_niveau':mx,'borne_somme':bd,'rapport':mx/bd,'ok':bool(mx<=bd)}); ok&=mx<=bd
for k in sorted(TS):
    for dl in DELTAS:
        T=TS[k][0]; pr_=pairlev(T,0.5-dl,LX)+pairlev(T,0.5+dl,LX); kp=KP[k]; pr2=pairlev(TS[kp][0],0.5-dl,LX)+pairlev(TS[kp][0],0.5+dl,LX)
        for N_,onv in ((1000,ON[1000]),(100000,ON[100000])):
            man=Rlev-pr_-onv; err=float(np.max(np.abs(man+pr_+onv-Rlev)/(np.abs(man)+np.abs(pr_)+np.abs(onv)+np.abs(Rlev)))); m0['c'].append({'k':k,'delta':dl,'N':N_,'err':err}); ok&=err<1e-12
        man=Rlev[S300]-pr_[S300]-pr2[S300]-ON3; err=float(np.max(np.abs(man+pr_[S300]+pr2[S300]+ON3-Rlev[S300])/(np.abs(man)+np.abs(pr_[S300])+np.abs(pr2[S300])+np.abs(ON3)+np.abs(Rlev[S300])))); m0['c'].append({'k':k,'delta':dl,'N':'M4','err':err}); ok&=err<1e-12
        bl=blocks(np.abs(pr_),X,BLK); s=slope(bl,'max'); m0['d'].append({'k':k,'delta':dl,'pente_enveloppe':s,'ecart_a_delta':s-dl,'n_blocs_4_7':[bl[b]['n'] for b in LAST],'ok':bool(abs(s-dl)<=0.02)}); ok&=abs(s-dl)<=0.02
m0['ok']=bool(ok); res['M0']=m0
for key in 'abcd':
    print('M0',key,[ (v.get('ok'),{kk:(round(vv,6) if isinstance(vv,float) else vv) for kk,vv in v.items() if kk not in('ok',)}) for v in m0[key]] if key in 'abd' else ('max err',max(v['err'] for v in m0[key])),flush=True)
if not ok:
    res['duree_s']=round(time.time()-t0,1); json.dump(res,open('e396_results.json','w'),indent=1); print('M0 ECHEC, rien lu, exit 2'); sys.exit(2)
print('M0 OK',flush=True)
# ================= M1 : totalité ON, RÉEL Odlyzko =================
res['M1']=[]
for N_,lev,idx,xs,bk in ((5000,ON[5000],slice(None),X,BLK),(100000,ON[100000],slice(None),X,BLK),(NFULL,ON3,S300,X[S300],BLK[S300])):
    bl=blocks(np.abs(lev),xs,bk); res['M1'].append({'monde':'REEL_ZEROS_ODLYZKO','N':N_,'nb_rencontres':len(xs),'blocs':bl,'pente_blocs_4_7':slope(bl),'borne_somme_1_sur_|rho||rho+1|':BND[N_] if N_ in BND else BND3})
    print('M1 N',N_,'pente',res['M1'][-1]['pente_blocs_4_7'],'rms',[None if b['rms'] is None else round(b['rms'],5) for b in bl],flush=True)
# ================= M2, M3, M4 =================
def verdict(s,dl): return {'pente':s,'delta':dl,'ecart_a_delta':s-dl,'regle_pente_inferieure_a_delta_moins_002':bool(s<dl-0.02)}
res['M2']=[]; res['M3']=[]; res['M4']=[]
for k in KS:
    T=TS[k][0]
    for dl in DELTAS:
        pr_=pairlev(T,0.5-dl,LX)+pairlev(T,0.5+dl,LX)
        bl=blocks(np.abs(Rlev-pr_-ON[k]),X,BLK); e=verdict(slope(bl),dl); e.update({'monde':'SYNTHETIQUE+REEL_PREMIERS+REEL_ZEROS_ODLYZKO','k':k,'N_historique':k,'nb_rencontres':1500,'blocs':bl}); res['M2'].append(e)
        for N_,onv,sl in ((100000,ON[100000],slice(None)),(NFULL,ON3,S300)):
            bl=blocks(np.abs(Rlev[sl]-pr_[sl]-onv),X[sl],BLK[sl]); e=verdict(slope(bl),dl); e.update({'monde':'SYNTHETIQUE+REEL_PREMIERS+REEL_ZEROS_ODLYZKO','k':k,'N':N_,'nb_rencontres':len(X[sl]),'blocs':bl}); res['M3'].append(e)
        kp=KP[k]; pr2=pairlev(TS[kp][0],0.5-dl,LX)+pairlev(TS[kp][0],0.5+dl,LX)
        bl=blocks(np.abs(Rlev[S300]-pr_[S300]-pr2[S300]-ON3),X[S300],BLK[S300]); e=verdict(slope(bl),dl); e.update({'monde':'SYNTHETIQUE+REEL_PREMIERS+REEL_ZEROS_ODLYZKO','k':k,'k_prime':kp,'N':NFULL,'nb_rencontres':300,'blocs':bl}); res['M4'].append(e)
        print('k',k,'delta',dl,'M2',round(res['M2'][-1]['pente'],4),'M3(1e5)',round(res['M3'][-2]['pente'],4),'M3(2M)',round(res['M3'][-1]['pente'],4),'M4',round(e['pente'],4),flush=True)
res['duree_s']=round(time.time()-t0,1); json.dump(res,open('e396_results.json','w'),indent=1); print('duree',res['duree_s'])
