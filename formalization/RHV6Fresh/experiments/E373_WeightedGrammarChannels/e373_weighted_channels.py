#!/usr/bin/env python3
"""E373 canaux grammaticaux ponderes. Canal psi brut: w_n(rho)=-2Re[(p_{n+1}^rho-p_n^rho)/rho] (zeroTerm pris en difference aux deux bornes).
Controles etiquetes: deplacement / insertion / poids libres = CONTROLES, jamais de vrais zeros."""
import numpy as np, json, os, time, csv, math
t0=time.time(); rng=np.random.default_rng(20261025)
HERE=os.path.dirname(os.path.abspath(__file__))
NZ=300; XMAX=10**6
# zeros
zf=os.path.join(HERE,'zeros300.json')
if os.path.exists(zf): T=np.array(json.load(open(zf)))
else:
    import mpmath; T=np.array([float(mpmath.zetazero(n).imag) for n in range(1,NZ+1)]); json.dump(T.tolist(),open(zf,'w'))
# primes
L=XMAX+2000
s=np.ones(L+1,bool); s[:2]=False
for i in range(2,int(L**.5)+1):
    if s[i]: s[i*i::i]=False
all_primes=np.nonzero(s)[0]
P=all_primes[all_primes>=5]; P=P[P<=L]
pn=P[:-1]; pn1=P[1:]; keep=pn<=XMAX; pn=pn[keep]; pn1=pn1[keep]; M=len(pn)
a=pn%6; b=pn1%6; lp=np.log(P.astype(float))
c15=(a==1)&(b==5); c51=(a==5)&(b==1); c11=(a==1)&(b==1); c55=(a==5)&(b==5)
N={'N11':int(c11.sum()),'N15':int(c15.sum()),'N51':int(c51.sum()),'N55':int(c55.sum())}
assert sum(N.values())==M
sig=np.where(a==1,1.0,-1.0); sig_next=np.where(b==1,1.0,-1.0)
cO=(sig-sig_next)/2; chi=sig
lP=np.log(P[:M+1].astype(float))
def wev(rho):
    f=np.exp(rho*lP)/rho
    return -2*np.real(f[1:]-f[:-1])
def chans(w):
    O=np.cumsum(w*cO); W=np.cumsum(w*chi)
    B=np.cumsum(w*(c11.astype(float)-c55)); return O,B,W
XG=np.array([10**(4+k*0.25) for k in range(9)]); IDX=np.searchsorted(pn,XG,side='right')-1
def at(arr,idx): return arr[idx]
def abel(w,idx):
    # sur transitions 0..idx
    ww=w[:idx+1]; N_=len(ww)
    sg=np.append(sig[:idx+1],sig_next[idx])
    O_exact=np.sum(cO[:idx+1]*ww)
    bound=(abs(ww[0])+abs(ww[-1])+np.sum(np.abs(np.diff(ww))))/2
    O_abel=0.5*(sg[0]*ww[0]-sg[N_]*ww[-1]+np.sum(sg[1:N_]*(ww[1:]-ww[:-1])))
    return O_exact,O_abel,bound
def slope(vals):
    rm=np.maximum.accumulate(np.abs(vals)); y=np.log(rm[IDX]+1e-300)
    return float(np.polyfit(np.log(XG),y,1)[0])
# per-zero ON
R_I=[];rows=[];maxid=0;maxab=0;maxrat=0;maxabel_eq=0
Wmat=np.zeros((NZ,M)); 
for j in range(NZ):
    w=wev(0.5+1j*T[j]); Wmat[j]=w
    for nm,idx in (('1e5',np.searchsorted(pn,1e5,side='right')-1),('1e6',M-1)):
        Oc,Bc,Wc=chans(w)
        O,B,W=Oc[idx],Bc[idx],Wc[idx]
        W1=np.sum(w[:idx+1][a[:idx+1]==1]);W5=np.sum(w[:idx+1][a[:idx+1]==5])
        maxid=max(maxid,abs(B-((W1-W5)-O))/(abs(B)+abs(O)+abs(W)+1e-300)); 
        assert abs(W-(W1-W5))<=1e-9*(abs(W)+abs(W1)+abs(W5)+1e-12)
        Oe,Oa,bd=abel(w,idx); maxabel_eq=max(maxabel_eq,abs(Oe-Oa)/(abs(Oe)+1e-12)); maxrat=max(maxrat,abs(Oe)/bd)
        rows.append(dict(j=j+1,T=T[j],X=nm,O=O,B=B,W1mW5=W,abel_bound=bd,ratio=abs(O)/bd,
             slopeO=slope(Oc) if nm=='1e6' else '',slopeB=slope(Bc) if nm=='1e6' else '',slopeW=slope(Wc) if nm=='1e6' else ''))
print('ON done',time.time()-t0,flush=True)
res={'formula':'w_n(rho)=-2Re[(p_{n+1}^rho-p_n^rho)/rho]; Lean: ExplicitFormulaLink.zeroTerm (q^rho/rho) en difference aux deux bornes (FixedGapRaccords: primitive aux deux bornes); gapTerm/countingGapTerm = autres canaux, non utilises',
 'grammar_counts_raw':N,'M_transitions':int(M),'identity_max_rel_dev':maxid,'abel_equality_max_rel_dev':maxabel_eq,'abel_bound_max_ratio':maxrat}
onS=dict(O=[],B=[],W=[])
for j in range(NZ):
    Oc,Bc,Wc=chans(Wmat[j]); onS['O'].append(slope(Oc));onS['B'].append(slope(Bc));onS['W'].append(slope(Wc))
res['ON_slopes_median']={k:float(np.median(v)) for k,v in onS.items()}
# direct events
Lam=np.zeros(L+1)
for p in all_primes[all_primes<=int(L**.5)+1]:
    q=int(p)**2
    while q<=L: Lam[q]=math.log(p); q*=int(p)
cs=np.concatenate([[0],np.cumsum(Lam)])
pw=cs[pn1]-cs[pn+1]   # puissances strictement entre
Dn=(lp[:0].sum() if False else 0)+ (np.log(pn)+np.log(pn1))/2 + pw-(pn1-pn)
corr=lambda x: -0.5*np.log1p(-1.0/x.astype(float)**2)
direct=Dn-(corr(pn1)-corr(pn))
tot=Wmat.sum(0)
iA=np.searchsorted(pn,1e5,side='right')
rs={}
for nm,idx in (('1e5',iA-1),('1e6',M-1)):
    dd={}
    for cn,wt in (('O',cO),('B',c11.astype(float)-c55),('W1mW5',chi)):
        dirv=np.sum(direct[:idx+1]*wt[:idx+1]); zs=np.sum(tot[:idx+1]*wt[:idx+1])
        dd[cn]=dict(direct=float(dirv),sum300=float(zs),resid=float(dirv-zs))
    dd['rms_event_resid_over_rms_direct']=float(np.sqrt(np.mean((direct[:idx+1]-tot[:idx+1])**2))/np.sqrt(np.mean(direct[:idx+1]**2)))
    rs[nm]=dd
res['collective_truncation']=rs
# controls: displacement
def wpair(d,Tj): return wev(0.5-d+1j*Tj)+wev(0.5+d+1j*Tj)
disp=[];ins=[]
# index: n<=1e5 -> [:iA]
for j in (1,10,100):
  for d in (0.05,0.1,0.25):
    wp=wpair(d,T[j-1]); won=Wmat[j-1]; Dw=wp-won
    row=dict(j=j,d=d,kind='deplacement')
    for cn,wt in (('O',cO),('B',c11.astype(float)-c55),('W',chi)):
        cp=np.cumsum(wp*wt);co=np.cumsum(won*wt)
        row['slope_'+cn+'_pair']=slope(cp);row['slope_'+cn+'_ON']=slope(co);row['dslope_'+cn]=slope(cp)-slope(co)
        row['amp_ratio_1e6_'+cn]=float(abs(cp[IDX[-1]])/(abs(co[IDX[-1]])+1e-300))
        row['rms_ratio_'+cn]=float(np.sqrt(np.mean((wp*wt)[:IDX[-1]]**2))/np.sqrt(np.mean((won*wt)[:IDX[-1]]**2)))
        # quadrature: pair/ON per-event rms in dyadic blocks slope
    # block rms slope of |w|
    edges=np.searchsorted(pn,[1e4,3e4,1e5,3e5,1e6]); 
    def bs(w):
        y=[np.sqrt(np.mean(w[edges[i]:edges[i+1]]**2)) for i in range(4)]; x=[math.sqrt(a_*b_) for a_,b_ in zip([1e4,3e4,1e5,3e5],[3e4,1e5,3e5,1e6])]
        return float(np.polyfit(np.log(x),np.log(y),1)[0])
    row['event_rms_slope_pair']=bs(wp);row['event_rms_slope_ON']=bs(won);row['event_rms_dslope']=bs(wp)-bs(won)
    for nm,idx in (('1e5',iA-1),('1e6',M-1)):
        for cn,wt in (('O',cO),('B',c11.astype(float)-c55),('W',chi)):
            row[f'defect_{cn}_{nm}']=float(np.sum(Dw[:idx+1]*wt[:idx+1]))
    # absorption by free weights of other 299 zeros (CONTROLE)
    oth=[i for i in range(NZ) if i!=j-1]
    A=Wmat[oth][:,:iA].T; sc=np.linalg.norm(A,axis=0); c=np.linalg.lstsq(A/sc,Dw[:iA],rcond=None)[0]/sc
    fit_in=Dw[:iA]-A@c; fit_out=Dw[iA:]-Wmat[oth][:,iA:].T@c
    row['abs_resid_rel_in']=float(np.linalg.norm(fit_in)/np.linalg.norm(Dw[:iA]))
    row['abs_resid_rel_transport']=float(np.linalg.norm(fit_out)/np.linalg.norm(Dw[iA:]))
    row['abs_max_coef']=float(np.max(np.abs(c)))
    for cn,wt in (('O',cO),('B',c11.astype(float)-c55),('W',chi)):
        row['abs_chan_resid_over_defect_1e5_'+cn]=float(abs(np.sum(fit_in*wt[:iA]))/(abs(np.sum(Dw[:iA]*wt[:iA]))+1e-300))
        row['abs_chan_resid_over_defect_1e6_'+cn]=float(abs(np.sum(fit_out*wt[iA:]))/(abs(np.sum(Dw[iA:]*wt[iA:]))+1e-300))
    disp.append(row)
for j in (10,100):
    Ts=0.5*(T[j-1]+T[j]); wp=wpair(0.1,Ts); row=dict(j_between=f'{j},{j+1}',Tstar=float(Ts),d=0.1,kind='insertion')
    for cn,wt in (('O',cO),('B',c11.astype(float)-c55),('W',chi)):
        cp=np.cumsum(wp*wt); row['slope_'+cn]=slope(cp); row['amp_1e6_'+cn]=float(abs(cp[IDX[-1]]))
        row['ON_neighbor_amp_1e6_'+cn]=float(abs(np.cumsum(Wmat[j-1]*wt)[IDX[-1]]))
    A=Wmat[:,:iA].T; sc=np.linalg.norm(A,axis=0); c=np.linalg.lstsq(A/sc,wp[:iA],rcond=None)[0]/sc
    row['abs_resid_rel_in']=float(np.linalg.norm(wp[:iA]-A@c)/np.linalg.norm(wp[:iA]))
    row['abs_resid_rel_transport']=float(np.linalg.norm(wp[iA:]-Wmat[:,iA:].T@c)/np.linalg.norm(wp[iA:]))
    ins.append(row)

# ===== Addendum auteur: reference = DOUBLE ON (2x ON, meme T); asymetrie de croissance =====
fam={'11':c11,'15':c15,'51':c51,'55':c55}
chw={'O':cO,'B':c11.astype(float)-c55,'W':chi}
dbl=[]
edges4=np.searchsorted(pn,[1e4,1e5,1e6],side='right')
for j in (1,10,100):
  won=Wmat[j-1]; dbw=2*won
  for d in (0.05,0.1,0.25):
    wp=wpair(d,T[j-1]); wm=wev(0.5+d+1j*T[j-1])+wev(0.5-d+1j*T[j-1])  # pair(-d)
    even_dev=float(np.max(np.abs(wp-wm))/np.max(np.abs(wp)))
    Dd=wp-dbw
    r=dict(j=j,d=d,even_in_delta_max_rel_dev=even_dev)
    for cn,wt in chw.items():
        for nm,idx in (('1e5',iA-1),('1e6',M-1)):
            r[f'defect_{cn}_{nm}']=float(np.sum(Dd[:idx+1]*wt[:idx+1])); r[f'double_{cn}_{nm}']=float(np.sum(dbw[:idx+1]*wt[:idx+1]))
    # familles: rapport L2 (pair-double)/double, L1 masse, par bloc de X
    for fn,m in fam.items():
        for bi,(lo,hi) in enumerate(((0,edges4[0]),(edges4[0],edges4[1]),(edges4[1],edges4[2]))):
            mm=m[lo:hi]; 
            r[f'L2ratio_{fn}_blk{bi}']=float(np.linalg.norm(Dd[lo:hi][mm])/np.linalg.norm(dbw[lo:hi][mm]))
            r[f'L1ratio_{fn}_blk{bi}']=float(np.sum(np.abs(Dd[lo:hi][mm]))/np.sum(np.abs(dbw[lo:hi][mm])))
            xm=math.sqrt(10**(4+bi)*10**(5+bi)) if bi<2 else 10**5.5
    # attendu: cosh(d log x)-1 au X geometrique de chaque bloc (valeur moyenne sur les premiers du bloc)
    for bi,(lo,hi) in enumerate(((0,edges4[0]),(edges4[0],edges4[1]),(edges4[1],edges4[2]))):
        lx=np.log(pn[lo:hi].astype(float)); r[f'pred_cosh_minus_1_blk{bi}']=float(np.mean(np.cosh(d*lx)-1)); r[f'pred_kappa_rms_blk{bi}']=float(np.sqrt(np.mean((np.cosh(d*lx)-1)**2)))
    # constance entre familles (L2, bloc 2): max/min
    v=[r[f'L2ratio_{fn}_blk2'] for fn in fam]; r['family_L2ratio_max_over_min_blk2']=max(v)/min(v)
    # absorption par poids libres des autres zeros sur Dd (CONTROLE)
    oth=[i for i in range(NZ) if i!=j-1]
    A=Wmat[oth][:,:iA].T; sc=np.linalg.norm(A,axis=0); c=np.linalg.lstsq(A/sc,Dd[:iA],rcond=None)[0]/sc
    fi=Dd[:iA]-A@c; fo=Dd[iA:]-Wmat[oth][:,iA:].T@c
    r['abs_resid_rel_in']=float(np.linalg.norm(fi)/np.linalg.norm(Dd[:iA])); r['abs_resid_rel_transport']=float(np.linalg.norm(fo)/np.linalg.norm(Dd[iA:]))
    for cn,wt in chw.items():
        r['abs_chan_resid_over_defect_1e5_'+cn]=float(abs(np.sum(fi*wt[:iA]))/(abs(np.sum(Dd[:iA]*wt[:iA]))+1e-300))
        r['abs_chan_resid_over_defect_1e6_'+cn]=float(abs(np.sum(fo*wt[iA:]))/(abs(np.sum(Dd[iA:]*wt[iA:]))+1e-300))
    dbl.append(r)
# ordre delta^2 : pente de ||pair-double||_2 en delta (petits d)
sm=[]
for j in (1,10,100):
  ds=np.array([0.005,0.01,0.02,0.04]); nr=[]
  for d in ds: nr.append(np.linalg.norm((wpair(d,T[j-1])-2*Wmat[j-1])[:iA]))
  sm.append(dict(j=j,loglog_slope_in_delta=float(np.polyfit(np.log(ds),np.log(nr),1)[0])))
res['double_reference']=dbl; res['small_delta_order']=sm

res['displacement']=disp;res['insertion']=ins
# grammar unchanged check (same transitions in all configs by construction): recount
assert (c11.sum(),c15.sum(),c51.sum(),c55.sum())==(N['N11'],N['N15'],N['N51'],N['N55'])
# contacts
Pf=P.astype(float); crow=[]
for d in (0.05,0.1,0.25):
    tot_c=0;chg=0;pred=0.0
    for j in range(NZ):
        Tj=T[j]; be=0.5-d
        k0=np.arange(0,int(Tj*math.log(XMAX)/math.pi)+2)
        def cont(beta): return np.exp((math.atan(Tj/beta)+k0*math.pi)/Tj)
        C0=cont(0.5);C1=cont(be); ok=(C0>5)&(C0<=XMAX)&(C1>5)&(C1<=XMAX)
        i0=np.searchsorted(pn,C0[ok],side='right')-1; i1=np.searchsorted(pn,C1[ok],side='right')-1
        tot_c+=ok.sum();chg+=(i0!=i1).sum(); pred+=np.sum(1-np.exp(-np.abs(C0[ok]-C1[ok])/np.log(C0[ok])))
    crow.append(dict(d=d,contacts=int(tot_c),frac_transition_changed=chg/tot_c,pred_poisson_density=pred/tot_c))
res['contacts']=crow
prow=[]
for j in (1,10,100):
  for d in (0.05,0.1,0.25):
    Tj=T[j-1];be=0.5-d; msk=Pf<=XMAX
    k0=np.floor((Tj*np.log(Pf[msk])-math.atan(2*Tj))/math.pi); k1=np.floor((Tj*np.log(Pf[msk])-math.atan(Tj/be))/math.pi)
    D=math.atan(2*Tj)-math.atan(Tj/be)
    prow.append(dict(j=j,d=d,frac_primes_cell_changed=float(np.mean(k0!=k1)),abs_D_over_pi=abs(D)/math.pi))
res['prime_cell_change']=prow
res['duration_s']=time.time()-t0
json.dump(res,open(os.path.join(HERE,'e373_results.json'),'w'),indent=1,default=float)
with open(os.path.join(HERE,'e373_per_zero.csv'),'w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(rows[0].keys()));w.writeheader();w.writerows(rows)
for nm,L_ in (('e373_double_reference.csv',dbl),('e373_displacement.csv',disp),('e373_insertion.csv',ins)):
    ks=sorted({k for r in L_ for k in r}); 
    with open(os.path.join(HERE,nm),'w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=ks);w.writeheader();w.writerows(L_)
assert maxid<1e-9 and maxrat<=1+1e-9 and maxabel_eq<1e-6
print(json.dumps({k:v for k,v in res.items() if k not in('displacement','insertion','double_reference')},indent=1,default=float)[:6000]); print('dur',time.time()-t0)
