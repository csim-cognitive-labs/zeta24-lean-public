import numpy as np, math, mpmath, json, time, sys
t0=time.time(); X1=10_000_000; P0=200; NB=8; X4=300_000; NB4=4
rng=np.random.default_rng(394)
Z=np.loadtxt('../data/odlyzko_zeros1_first5000.txt')
# ---- crible, somme lissée de von Mangoldt divisée par x, fond (code E391/E393)
N=X1+1; sv=np.ones(N,bool); sv[:2]=False
for i in range(2,int(N**0.5)+1):
    if sv[i]: sv[i*i::i]=False
pr=np.nonzero(sv)[0]; Lam=np.zeros(N)
for p in pr:
    q=p; lp=math.log(p)
    while q<N: Lam[q]=lp; q*=p
m=np.arange(N,dtype=np.float64); A=np.cumsum(Lam); B=np.cumsum(m*Lam)
P=pr[pr>=P0].astype(np.float64); Pi=P.astype(int); S=A[Pi]-B[Pi]/P
c1=float(mpmath.diff(mpmath.zeta,-1)/mpmath.zeta(-1))
def background(x): return x/2-math.log(2*math.pi)+c1/x-sum(x**(-2*n-2)/((2*n+1)*(2*n+2)) for n in range(8))
R=S-background(P); logP=np.log(P)
g=np.diff(P); Pn=P[1:]; D=np.diff(R)            # demande par écart, lue à la rencontre Pn
norm=np.sqrt(Pn)/g                                # amplitude relative = |D|·sqrt(p_suivant)/écart
edges=np.linspace(math.log(P0),math.log(X1),NB+1); blk=np.minimum(np.searchsorted(edges,np.log(Pn),side='right')-1,NB-1)
rows=[np.nonzero(blk==b)[0] for b in range(NB)]
def blocks(y):
    out=[]
    for b,idx in enumerate(rows):
        a=np.abs(y[idx])*norm[idx]
        out.append({'bloc':b,'p_median':float(np.median(Pn[idx])),'n':int(len(idx)),'rms':float(np.sqrt(np.mean(a**2))),'max':float(a.max())})
    return out
def slope(bl):
    x=np.log([b['p_median'] for b in bl]); y=np.log([b['rms'] for b in bl]); return float(np.polyfit(x,y,1)[0])
def share(beta,T,x):   # part d'un membre (hauteurs ±T, facteur 2 Re), canal lissé divisé par x, multiplicité 1
    rho=beta+1j*T; return -2*np.real(np.exp(rho*np.log(x))/(rho*(rho+1)))
res={'parametres':{'X1':X1,'P0':P0,'NB':NB,'nb_premiers':int(len(P))}}
# ---- M0 jumeaux
ok=True; m0={}
sel=rng.choice(len(P),20,replace=False); errs=[]
for i in sel:
    p=Pi[i]; n=np.arange(1,p+1); direct=np.sum((p-n)*Lam[1:p+1])/p
    errs.append(abs(direct-S[i])/abs(S[i]))
m0['a_boucle_directe_err_rel_max']=float(max(errs)); ok&=max(errs)<1e-9
tele=[]
for b,idx in enumerate(rows):
    lhs=np.sum(D[idx]); rhs=R[idx[-1]+1]-R[idx[0]]; tele.append(abs(lhs-rhs)/max(abs(rhs),1e-300))
m0['b_telescopage_err_rel_max']=float(max(tele)); ok&=max(tele)<1e-9
m0['c_pentes_formule']=[]
for beta in (0.40,0.45,0.50,0.55,0.60):
    s=slope(blocks(np.diff(share(beta,Z[0],P)))); m0['c_pentes_formule'].append({'beta':beta,'pente':s,'attendu':beta-0.5,'ok':bool(abs(s-(beta-0.5))<0.02)})
    ok&=abs(s-(beta-0.5))<0.02
m0['ok']=bool(ok); res['M0']=m0; print('M0',m0,flush=True)
if not ok:
    print('M0 ECHEC: pipeline ou normalisation faux, rien d autre lu'); json.dump(res,open('e394_results.json','w'),indent=1); sys.exit(2)
# ---- M1 réel, premiers seuls
b1=blocks(D); res['M1']={'monde':'REEL_PREMIERS_SEULS','blocs':b1,'pente':slope(b1),'rapport_rms_dernier_premier':b1[-1]['rms']/b1[0]['rms']}
print('M1 REEL',res['M1'],flush=True)
# ---- hauteurs synthétiques
Ts=[]
for k in (1,10,100,1000):
    a,b=Z[k-1],Z[k]; T=(a+b)/2; sp=b-a; d=float(np.min(np.abs(Z-T)))
    print(f'T* k={k} T*={T:.6f} espacement={sp:.6f} dist={d:.6f} ratio={d/sp:.4f}',flush=True)
    if d<0.25*sp or T in Z: print('ECHEC: T* trop proche d un zero connu'); sys.exit(1)
    Ts.append((k,T,sp,d))
res['T_etoiles']=[{'k':k,'T':T,'espacement':sp,'dist_plus_proche':d} for k,T,sp,d in Ts]
# ---- M2 jumeau formule
res['M2']=[]
for k in (1,10,100,1000):
    bl=blocks(np.diff(share(0.5,Z[k-1],P))); res['M2'].append({'monde':'JUMEAU_ON','k':k,'T':float(Z[k-1]),'blocs':bl,'pente':slope(bl)})
    print('M2 JUMEAU_ON',k,'pente',slope(bl),flush=True)
pairs={}
for k,T,sp,d in Ts:
    for dl in (0.01,0.05,0.10):
        y=np.diff(share(0.5-dl,T,P)+share(0.5+dl,T,P)); pairs[(k,dl)]=y; bl=blocks(y)
        res['M2'].append({'monde':'SYNTHETIQUE_COUPLE','k':k,'T':T,'delta':dl,'blocs':bl,'pente':slope(bl)})
        print('M2 SYNTHETIQUE_COUPLE',k,dl,'pente',slope(bl),flush=True)
# ---- M3 réel contre synthétique
res['M3']=[]; s1=res['M1']['pente']; rms1=[b['rms'] for b in b1]; pm=[b['p_median'] for b in b1]
for (k,dl),y in pairs.items():
    bl=blocks(y); ratio=[b['rms']/r for b,r in zip(bl,rms1)]
    first=next((b['bloc'] for b,r in zip(bl,ratio) if r>1),None)
    s2=slope(bl); 
    # extrapolation : log ratio(p) = log ratio(p_last) + (s2-s1)(log p - log p_last)
    lr=math.log(ratio[-1]); ds=s2-s1
    extrap=math.exp(math.log(pm[-1])+(-lr)/ds) if ds>0 and lr<0 else (pm[-1] if lr>=0 else None)
    res['M3'].append({'k':k,'delta':dl,'rapport_rms_couple_sur_reel_par_bloc':ratio,'premier_bloc_ou_couple_depasse':first,
                      'premier_extrapole_depassement':extrap,'pente_couple':s2,'pente_reel':s1})
    print('M3',k,dl,'ratios',[round(r,4) for r in ratio],'bloc',first,'extrap',extrap,flush=True)
# ---- M4 réel, zéros d'Odlyzko ≤ 300 000
P4=P[P<=X4]; R4=R[:len(P4)]; g4=np.diff(P4); Pn4=P4[1:]; n4=np.sqrt(Pn4)/g4
Z4=np.zeros_like(P4)
for i in range(0,5000,250):
    rho=0.5+1j*Z[i:i+250,None]; Z4+=(-2*np.real(np.exp(rho*np.log(P4)[None,:])/(rho*(rho+1)))).sum(0)
e4=np.linspace(math.log(P0),math.log(X4),NB4+1); blk4=np.minimum(np.searchsorted(e4,np.log(Pn4),side='right')-1,NB4-1)
def blocks4(y):
    out=[]
    for b in range(NB4):
        idx=np.nonzero(blk4==b)[0]; a=np.abs(y[idx])*n4[idx]
        out.append({'bloc':b,'p_median':float(np.median(Pn4[idx])),'rms':float(np.sqrt(np.mean(a**2))),'max':float(a.max())})
    return out
dm=blocks4(np.diff(R4)); on=blocks4(np.diff(Z4)); rest=blocks4(np.diff(R4-Z4))
res['M4']={'monde':'REEL_ODLYZKO_5000','demande':dm,'parts_ON_5000':on,'reste':rest,
           'rapport_reste_sur_demande':[r['rms']/d['rms'] for r,d in zip(rest,dm)],'rapport_ON_sur_demande':[o['rms']/d['rms'] for o,d in zip(on,dm)]}
print('M4',res['M4']['rapport_reste_sur_demande'],res['M4']['rapport_ON_sur_demande'],flush=True)
res['duree_s']=round(time.time()-t0,1); json.dump(res,open('e394_results.json','w'),indent=1); print('duree',res['duree_s'])
