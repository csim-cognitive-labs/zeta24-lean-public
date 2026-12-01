import numpy as np, math, mpmath, json, time, sys
t0=time.time(); X1=32_452_843; P0=200; NB=8
rng=np.random.default_rng(395)
N=X1+1; sv=np.ones(N,bool); sv[:2]=False
for i in range(2,int(N**0.5)+1):
    if sv[i]: sv[i*i::i]=False
pr=np.nonzero(sv)[0]; Lam=np.zeros(N); Lam[pr]=np.log(pr)
for p in pr[pr<=int(N**0.5)+1]:
    q=p*p; lp=math.log(p)
    while q<N: Lam[q]=lp; q*=p
A=np.cumsum(Lam); B=np.cumsum(np.arange(N,dtype=np.float64)*Lam); del Lam
isprimepow=np.zeros(N,bool); isprimepow[np.nonzero(A!=np.concatenate(([0.],A[:-1])))[0]]=True
c1=float(mpmath.diff(mpmath.zeta,-1)/mpmath.zeta(-1))
def bg(x): return x/2-math.log(2*math.pi)+c1/x-sum(x**(-2*n-2)/((2*n+1)*(2*n+2)) for n in range(8))
def Rf(x):   # demande en tout réel x (formule du plancher)
    k=np.floor(x).astype(np.int64); return A[k]-B[k]/x-bg(x)
P=pr[pr>=P0].astype(np.float64); print('nb premiers',len(P),'dernier',P[-1],flush=True)
p=P[:-1]; pn=P[1:]; g=pn-p; Rp=Rf(p)
edges=np.linspace(math.log(P0),math.log(X1),NB+1); blk=np.minimum(np.searchsorted(edges,np.log(pn),side='right')-1,NB-1)
rows=[np.nonzero(blk==b)[0] for b in range(NB)]
def blocks(a,xref):
    out=[]
    for b,idx in enumerate(rows):
        out.append({'bloc':b,'p_median':float(np.median(xref[idx])),'n':int(len(idx)),'rms':float(np.sqrt(np.mean(a[idx]**2))),'max':float(a[idx].max())})
    return out
def slope(bl):
    x=np.log([b['p_median'] for b in bl]); y=np.log([b['rms'] for b in bl]); return float(np.polyfit(x,y,1)[0])
res={'parametres':{'X1':X1,'P0':P0,'NB':NB,'nb_premiers':int(len(P)),'nb_ecarts':int(len(g))}}
# ---- M0
m0={}; ok=True
sel=rng.choice(len(p),20,replace=False); xs=p[sel]+rng.uniform(0.1,0.9,20)*g[sel]; errs=[]
for x in xs:
    k=int(math.floor(x)); n=np.arange(1,k+1); direct=np.sum((x-n)*np.where(isprimepow[1:k+1],1.0,0.0))  # placeholder
    # boucle directe exacte avec von Mangoldt reconstruit par différences de A
    lam=np.diff(np.concatenate(([0.],A[:k+1])))[1:]; direct=np.sum((x-n)*lam)/x
    errs.append(abs(direct-(A[k]-B[k]/x))/abs(A[k]-B[k]/x))
m0['a_plancher_vs_boucle_err_rel_max']=float(max(errs)); ok&=max(errs)<1e-9
# (b) intérieur fixé par l'état au début de l'écart (écarts sans puissance de premier)
f=0.5; x=p+f*g; kx=np.floor(x).astype(np.int64); kp=p.astype(np.int64)
haspow=A[kx]!=A[kp]; m0['nb_ecarts_avec_puissance_interieure']=int(haspow.sum())
inc_state=B[kp]*(x-p)/(p*x)-(bg(x)-bg(p)); inc_true=Rf(x)-Rp
scale=(np.abs(A[kp])+np.abs(B[kp]/p))[~haspow]; e=np.abs(inc_state-inc_true)[~haspow]/scale
m0['b_interieur_fixe_par_etat_err_abs_max']=float(np.abs(inc_state-inc_true)[~haspow].max()); m0['b_interieur_fixe_par_etat_err_sur_echelle_max']=float(e.max()); ok&=e.max()<1e-12
m0['b_etat_identique_A_et_B']=bool(np.all(A[kx][~haspow]==A[kp][~haspow]) and np.all(B[kx][~haspow]==B[kp][~haspow])); ok&=m0['b_etat_identique_A_et_B']
D=Rf(pn)-Rp; tele=[]
for idx in rows:
    lhs=np.sum(D[idx]); rhs=Rf(np.array([pn[idx[-1]]]))[0]-Rp[idx[0]]; tele.append(abs(lhs-rhs)/abs(rhs))
m0['c_telescopage_err_rel_max']=float(max(tele)); ok&=max(tele)<1e-9
m0['ok']=bool(ok); res['M0']=m0; print('M0',m0,flush=True)
if not ok:
    json.dump(res,open('e395_results.json','w'),indent=1); print('M0 ECHEC, rien lu'); sys.exit(2)
# ---- M1 rencontre
a1=np.abs(D)*np.sqrt(pn)/g; b1=blocks(a1,pn); res['M1']={'monde':'REEL_PREMIERS_SEULS','blocs':b1,'pente':slope(b1),'rapport_rms_dernier_premier':b1[-1]['rms']/b1[0]['rms']}
print('M1',[round(b['rms'],4) for b in b1],'pente',res['M1']['pente'],flush=True)
# ---- M2 intérieur
res['M2']=[]
for f in (0.25,0.5,0.75,1.0):
    x=p+f*g; a=np.abs(Rf(x)-Rp)*np.sqrt(x)/(x-p); bl=blocks(a,pn)
    res['M2'].append({'monde':'REEL_PREMIERS_SEULS','fraction':f,'blocs':bl,'pente':slope(bl),'rapport_a_la_rencontre_par_bloc':[u['rms']/v['rms'] for u,v in zip(bl,b1)]})
    print('M2 f',f,[round(b['rms'],4) for b in bl],'pente',slope(bl),flush=True)
# ---- M3/M4 exactitude, zéros d'Odlyzko
Z=np.loadtxt('../data/odlyzko_zeros6_2001052.txt'); print('zeros',len(Z),flush=True)
samp=np.sort(rng.choice(len(p),1500,replace=False)); samp300=samp[np.sort(rng.choice(1500,300,replace=False))]
def recon(x,Nz,chunk=2000):
    out=np.zeros_like(x); lx=np.log(x)
    for i in range(0,Nz,chunk):
        rho=0.5+1j*Z[i:min(i+chunk,Nz),None]; out+=(-2*np.real(np.exp(rho*lx[None,:])/(rho*(rho+1)))).sum(0)
    return out
def blocks_s(a,xref,idx_s):
    out=[]
    for b in range(NB):
        m=blk[idx_s]==b
        out.append({'bloc':b,'n':int(m.sum()),'rms':float(np.sqrt(np.mean(a[m]**2))) if m.any() else None})
    return out
res['M3']=[]; res['M4']=[]; prev=None
for Nz in (100,1000,10000,100000,2001052):
    idx=samp if Nz<2001052 else samp300
    xp=p[idx]; xm=p[idx]+0.5*g[idx]; xn=pn[idx]
    Rpp=Rf(xp); Rmm=Rf(xm); Rnn=Rf(xn)
    rp=Rpp-recon(xp,Nz); rm=Rmm-recon(xm,Nz); rn=Rnn-recon(xn,Nz)
    ap=np.abs(rp)/np.sqrt(xp); am=np.abs(rm)/np.sqrt(xm); an=np.abs(rn)/np.sqrt(xn)
    bp=blocks_s(ap,xp,idx); bm=blocks_s(am,xm,idx); bn=blocks_s(an,xn,idx)
    glob={'rencontre_prec':float(np.sqrt(np.mean(ap**2))),'milieu':float(np.sqrt(np.mean(am**2))),'rencontre':float(np.sqrt(np.mean(an**2)))}
    e={'monde':'REEL_ODLYZKO','N':Nz,'nb_ecarts':int(len(idx)),'global':glob,'rapport_rencontre_sur_milieu':glob['rencontre']/glob['milieu'],
       'blocs_rencontre_prec':bp,'blocs_milieu':bm,'blocs_rencontre':bn,
       'decroissance_depuis_N_precedent':(glob['rencontre']/prev if prev else None)}
    prev=glob['rencontre']; res['M3'].append(e); print('M3 N',Nz,glob,'r/m',round(e['rapport_rencontre_sur_milieu'],4),'decr',e['decroissance_depuis_N_precedent'],flush=True)
    # M4 : résidu de l'incrément p→p' dans la normalisation E394, rapporté à la demande
    dres=np.abs(rn-rp)*np.sqrt(xn)/g[idx]; dem=np.abs(Rnn-Rpp)*np.sqrt(xn)/g[idx]
    bres=blocks_s(dres,xn,idx); bdem=blocks_s(dem,xn,idx)
    res['M4'].append({'N':Nz,'rapport_residu_sur_demande_par_bloc':[(u['rms']/v['rms'] if u['rms'] and v['rms'] else None) for u,v in zip(bres,bdem)],
                      'global':float(np.sqrt(np.mean(dres**2))/np.sqrt(np.mean(dem**2)))})
    print('M4 N',Nz,res['M4'][-1],flush=True)
res['duree_s']=round(time.time()-t0,1); json.dump(res,open('e395_results.json','w'),indent=1); print('duree',res['duree_s'])
