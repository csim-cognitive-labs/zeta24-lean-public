#!/usr/bin/env python3
"""E378 — séries sur les grandes bases : premiers ≤ 10⁹ (base d'E327, crible segmenté) et 2 001 052 zéros (Odlyzko zeros6,
SHA-256 vérifié). Horloges : rang du zéro (2M), rang du premier (50,8 M), blocs de 1000 zéros (chemins E2M), u=log x sur [10⁷,10⁹].
Témoins : spacings GUE (surmise de Wigner), Poisson, permutés ; écarts de Cramér (géométriques de moyenne log p) ; marche ±1.
Chaque canal a sa référence déterministe (moyenne théorique) enregistrée dans metadata.json pour la comparaison internal-app.
"""
import numpy as np, math, json, time, pathlib, sys, hashlib
HERE=pathlib.Path(__file__).resolve().parent; EXP=HERE.parent
sys.path.insert(0,str(EXP/'E327_PrimeQuantitativeGrammar'))
from e327_common import sieve_primes
OUT=HERE/'series'; OUT.mkdir(exist_ok=True); t0=time.time(); rng=np.random.default_rng(378)
ZF=EXP/'data'/'odlyzko_zeros6_2001052.txt'
sha=hashlib.sha256(ZF.read_bytes()).hexdigest(); assert sha=='2ef7b752c2f17405222e670a61098250c8e4e09047f823f41e2b41a7b378e7c6', sha
T=np.loadtxt(ZF); NZ=len(T); assert NZ==2001052 and np.all(np.diff(T)>0)
NMAX=10**9; P=sieve_primes(NMAX); NP=len(P); print('primes',NP,f'{time.time()-t0:.0f}s',flush=True)
logP=np.log(P.astype(np.float64))
# ---------------- zéros : rang ----------------
n=np.arange(1,NZ+1,dtype=np.float64)
gapT=np.diff(T); Tm=T[:-1]
spacing=gapT*np.log(Tm/(2*np.pi))/(2*np.pi)                      # moyenne théorique 1
Nsmooth=T/(2*np.pi)*np.log(T/(2*np.pi*math.e))+7/8                 # Riemann–von Mangoldt (terme principal)
S=n-Nsmooth                                                         # fluctuation ≈ S(T)+O(1/T)
# témoins de même longueur (sur les fenêtres utilisées seulement : on génère tout, c'est 2M)
gue=np.sqrt(-4/np.pi*np.log(rng.random(NZ-1)))*0+rng.rayleigh(scale=np.sqrt(2/np.pi),size=NZ-1)  # Wigner GOE-surmise? -> on utilise GUE-like via Rayleigh? non : surmise GUE p(s)=32/π² s² e^{-4s²/π}
# échantillonnage exact de la surmise GUE par rejet vectorisé
def sample_gue(m):
    out=[]; need=m
    while need>0:
        s=rng.random(need*3)*4; u=rng.random(need*3)
        pdf=32/np.pi**2*s**2*np.exp(-4*s**2/np.pi); keep=s[u*0.9<pdf]   # max pdf ≈ 0.8 → borne 0.9
        out.append(keep[:need]); need-=len(keep[:need])
    return np.concatenate(out)
gue=sample_gue(NZ-1); poisson=rng.exponential(1.0,NZ-1); perm=rng.permutation(spacing)
Zr={'T':T,'gapT':np.r_[np.nan,gapT],'spacing':np.r_[np.nan,spacing],'S_fluct':S,'spacing_gue':np.r_[np.nan,gue],'spacing_poisson':np.r_[np.nan,poisson],'spacing_perm':np.r_[np.nan,perm]}
# ---------------- premiers : rang ----------------
g=np.diff(P).astype(np.float64); r=g-logP[:-1]                     # E327 : r_n = g_n − log p_n
cramer=rng.geometric(1/np.maximum(logP[:-1],1.01)).astype(np.float64)  # écart géométrique de moyenne log p
r_cramer=cramer-logP[:-1]
chi=np.where(P%6==1,1.0,np.where(P%6==5,-1.0,0.0))                 # canal différentiel χ₃
walk=rng.choice([-1.0,1.0],NP)
Pr={'p':P.astype(np.float64),'gap':np.r_[np.nan,g],'r_centered':np.r_[np.nan,r],'r_cramer':np.r_[np.nan,r_cramer],'gap_perm':np.r_[np.nan,rng.permutation(g)],
    'chi_cum_over_sqrtp':np.cumsum(chi)/np.sqrt(P),'walk_cum_over_sqrtp':np.cumsum(walk)/np.sqrt(P),'logp':logP}
# ---------------- chemins E2M par blocs de 1000 zéros ----------------
rep=np.load(EXP/'E2M_reproduction_20261027'/'all_zero_pair_paths.npz'); cnt=rep['edge_counts']  # (2001051,4) 11,15,51,55
nb=len(cnt)//1000; blk=cnt[:nb*1000].reshape(nb,1000,4).sum(1)
cum_signed=np.cumsum(cnt[:,1]-cnt[:,2]); assert np.all(np.abs(cum_signed)<=1)
Bk={'edges_per_block':blk.sum(1).astype(float),'n11':blk[:,0].astype(float),'n15':blk[:,1].astype(float),'n51':blk[:,2].astype(float),'n55':blk[:,3].astype(float),'signed_15_51':(blk[:,1]-blk[:,2]).astype(float)}
# ---------------- u = log x sur [10⁷, 10⁹] : reste lissé R/√x ----------------
DU=1e-3; u=np.arange(math.log(10**7),math.log(NMAX)+1e-12,DU); x=np.exp(u); sx=np.sqrt(x)
# puissances de premiers p^k ≤ NMAX, k≥2
pp=[]; ppw=[]
for p in P[P<=int(NMAX**0.5)+1]:
    q=int(p)*int(p); lp=math.log(p)
    while q<=NMAX: pp.append(q); ppw.append(lp); q*=int(p)
pp=np.array(pp,dtype=np.int64); ppw=np.array(ppw)
# Σ_{n<x} Λ(n) et Σ_{n<x} nΛ(n) : préfixes en long double
cL=np.cumsum(logP.astype(np.longdouble)); cnL=np.cumsum((P.astype(np.longdouble)*logP))
o=np.argsort(pp); pp=pp[o]; ppw=ppw[o]; cLpp=np.cumsum(ppw.astype(np.longdouble)); cnLpp=np.cumsum(pp.astype(np.longdouble)*ppw)
def A_over_x(xx):
    i=np.searchsorted(P,xx,side='left'); j=np.searchsorted(pp,xx,side='left')    # n<x
    L=np.where(i>0,cL[np.maximum(i-1,0)],0)+np.where(j>0,cLpp[np.maximum(j-1,0)],0)
    nL=np.where(i>0,cnL[np.maximum(i-1,0)],0)+np.where(j>0,cnLpp[np.maximum(j-1,0)],0)
    return (L-nL/xx.astype(np.longdouble)).astype(np.float64)
log2pi=math.log(2*math.pi); zpz_m1=(1/12-0.2487544770)/(-1/12)
Rar=(A_over_x(x)-(x/2-log2pi+zpz_m1/x))/sx
def spec(u,beta,gamma,chunk=200):
    out=np.zeros(len(u)); rho=beta+1j*gamma; c=1/(rho*(rho+1))
    for j in range(0,len(u),chunk):
        v=u[j:j+chunk,None]; out[j:j+chunk]=-2*np.real(np.sum(c[None,:]*np.exp(v*(rho[None,:]-0.5)),axis=1))
    return out
K=100_000; Rsp=spec(u,np.full(K,0.5),T[:K]); print('spectral 100k',f'{time.time()-t0:.0f}s',flush=True)
Ug={'u':u,'R_arith':Rar,'R_spec_100k':Rsp,'R_spec_50k':spec(u,np.full(50_000,0.5),T[:50_000])}
N0S=[10,1000,100000]; BET=[0.45,0.3]; shifts={}
for n0 in N0S:
    Tz=T[n0-1]; on=spec(u,np.array([0.5]),np.array([Tz]))
    for b in BET:
        q=spec(u,np.array([b,1-b]),np.array([Tz,Tz])); Ug[f'R_arith_OFF_n{n0}_b{b}']=Rar-on+q; shifts[f'n{n0}_b{b}']=float(np.max(np.abs(q-on)))
np.savez_compressed(OUT/'zeros_rank.npz',**Zr); np.savez_compressed(OUT/'primes_rank.npz',**Pr); np.savez_compressed(OUT/'blocks.npz',**Bk); np.savez_compressed(OUT/'u_series.npz',**Ug)
# contrôle de raccord avec E377 (x=10⁷ commun)
e377=np.load(EXP/'E377_TimesFM_CertificateCampaign'/'series'/'u_series.npz'); i377=np.argmin(np.abs(e377['u']-u[0]))
meta={'experiment':'E378','n_primes':int(NP),'p_max':int(P[-1]),'n_zeros':int(NZ),'T_max':float(T[-1]),'zeros_sha256':sha,'du':DU,'n_grid':len(u),'K_spectral':K,
      'det_refs':{'spacing_mean_theory':1.0,'spacing_mean_measured':float(np.nanmean(spacing)),'spacing_var_measured':float(np.nanvar(spacing)),'gue_var_theory':float(3*np.pi/8-1),'poisson_var':1.0,
                  'S_fluct_abs_mean':float(np.mean(np.abs(S))),'S_fluct_max':float(np.max(np.abs(S))),'r_centered_mean':float(r.mean()),'r_cramer_mean':float(r_cramer.mean()),
                  'chebyshev_bias_frac_chi_cum_negative':float(np.mean(np.cumsum(chi)<0)),'chi_cum_final':float(np.sum(chi)),
                  'e2m_counts_11_15_51_55':[int(v) for v in cnt.sum(0)],'cum_signed_15_51_max_abs':int(np.max(np.abs(cum_signed)))},
      'control_explicit_formula_max_abs_Rarith_minus_Rspec100k':float(np.max(np.abs(Rar-Rsp))),'control_truncation_100k_vs_50k':float(np.max(np.abs(Rsp-Ug['R_spec_50k']))),
      'control_join_E377_at_1e7_abs_diff':float(abs(Rar[0]-e377['R_arith'][i377])),'off_max_abs_shift':shifts,'sigma_R_arith':float(Rar.std()),'build_seconds':time.time()-t0,
      'warnings':['Quartets OFF synthétiques, jamais des zéros de ζ','Sommes spectrales tronquées à 100k zéros ; T>π/du replié','Aucune borne asymptotique n est déduite d une plage finie']}
(OUT/'metadata.json').write_text(json.dumps(meta,indent=2)); print(json.dumps(meta,indent=1))
