#!/usr/bin/env python3
"""E377 — construction des séries pour la campagne TimesFM unique (cinq vues, sept témoins).

Deux horloges :
  * u = log x, grille uniforme (du) sur [log 10^3, log 10^7] : canaux arithmétiques exacts
    (premiers ≤ 10^7, crible Λ), reconstruction spectrale finie (5000 zéros d'Odlyzko, ON),
    quartets OFF synthétiques {β+iT, 1−β+iT} remplaçant UN zéro authentique (contrefactuel),
    défauts demi-échelle, canaux de grammaire mod 6 et leurs témoins.
  * n = rang du zéro (1..5000) : T_n, écarts, Occ=p_n, p_min=p_{n+1}, marge Δ_n, cellule du
    pivot et contact C⁺ pour plusieurs positions radiales β.
Toutes les séries de type reste sont normalisées par √x (R(x)/√x).
Rien n'est fabriqué : aucun zéro OFF n'est présenté comme authentique ; la source des ordonnées
est experiments/data/odlyzko_zeros1_first5000.txt (Odlyzko, 5000 premiers zéros, ~9 décimales).
"""
import numpy as np, math, json, time, sys, pathlib
HERE=pathlib.Path(__file__).resolve().parent
DATA=HERE.parent/'data'/'odlyzko_zeros1_first5000.txt'
OUT=HERE/'series'; OUT.mkdir(exist_ok=True)
t0=time.time()
XMAX=10**7; DU=1e-3; U0=math.log(10**3); U1=math.log(XMAX)
BETAS=[0.45,0.40,0.30,0.10]; N0S=[1,10,1000]; KS=[500,1000,2000,5000]
zeros=np.loadtxt(DATA); assert len(zeros)==5000
# ---- crible Λ
N=XMAX+1
isp=np.ones(N,dtype=bool); isp[:2]=False
for i in range(2,int(N**0.5)+1):
    if isp[i]: isp[i*i::i]=False
primes=np.nonzero(isp)[0]
lam=np.zeros(N)
for p in primes:
    lp=math.log(p); q=p
    while q<N: lam[q]=lp; q*=p
cumL=np.cumsum(lam); cumnL=np.cumsum(lam*np.arange(N,dtype=float))
log2pi=math.log(2*math.pi); zpz_m1=(1/12-0.2487544770)/(-1/12)
def A_over_x(x):          # A(x)/x = Σ_{n<x} Λ(n)(1−n/x)
    m=np.ceil(x).astype(np.int64)-1
    return cumL[m]-cumnL[m]/x
def R_arith(x):           # reste lissé (convention PLAN_FABLE_20261027_off_window_check.py)
    triv=sum(-(x**(-2*k))/((2*k)*(2*k-1)) for k in range(1,6))
    return A_over_x(x)-(x/2-log2pi+zpz_m1/x+triv)
def E(x): return x*A_over_x(x)-x*x/2
# ---- grille u
u=np.arange(U0,U1+1e-12,DU); x=np.exp(u); sx=np.sqrt(x)
S={}
S['R_arith']=R_arith(x)/sx
S['E_norm']=E(x)/x**1.5
S['D4_norm']=(E(x)-4*E(x/2))/x**1.5
S['Dhalf_norm']=(E(x)-0.5*E(x/2))/x**1.5
# ---- spectral ON tronqué, par blocs
def spec(u,beta,gamma,mult=None,chunk=400):
    out=np.zeros(len(u))
    rho=beta+1j*gamma; c=1/(rho*(rho+1))
    if mult is not None: c=c*mult(rho)
    for j in range(0,len(u),chunk):
        v=u[j:j+chunk,None]
        out[j:j+chunk]=-2*np.real(np.sum(c[None,:]*np.exp(v*(rho[None,:]-0.5)),axis=1))
    return out
mD4=lambda r:1-2**(1-r); mDh=lambda r:1-2**(-r-2)
for K in KS: S[f'R_spec_{K}']=spec(u,np.full(K,0.5),zeros[:K])
S['R_spec_shift']=spec(u,np.full(5000,0.5),zeros+0.37)          # témoin fréquences déplacées
S['D4_spec_5000']=spec(u,np.full(5000,0.5),zeros,mD4)
S['Dhalf_spec_5000']=spec(u,np.full(5000,0.5),zeros,mDh)
# ---- quartets OFF synthétiques (contrefactuels) : remplacer ρ_{n0} par {β+iT, 1−β+iT}
for n0 in N0S:
    T=zeros[n0-1]
    on=spec(u,np.array([0.5]),np.array([T]))
    onD4=spec(u,np.array([0.5]),np.array([T]),mD4); onDh=spec(u,np.array([0.5]),np.array([T]),mDh)
    for b in BETAS:
        q=spec(u,np.array([b,1-b]),np.array([T,T]))
        S[f'R_arith_OFF_n{n0}_b{b}']=S['R_arith']-on+q
        S[f'R_spec_OFF_n{n0}_b{b}']=S['R_spec_5000']-on+q
        S[f'D4_OFF_n{n0}_b{b}']=S['D4_norm']-onD4+spec(u,np.array([b,1-b]),np.array([T,T]),mD4)
        S[f'Dhalf_OFF_n{n0}_b{b}']=S['Dhalf_norm']-onDh+spec(u,np.array([b,1-b]),np.array([T,T]),mDh)
# ---- grammaire mod 6 (premiers >3) et témoins
p3=primes[primes>3]; st=np.where(p3%6==1,1,-1)
rng=np.random.default_rng(377)
st_perm=rng.permutation(st)
idx=np.searchsorted(p3,x,side='right')   # nombre de premiers >3 ≤ x
def cum_at(v):
    c=np.concatenate([[0.0],np.cumsum(v)]); return c[idx]
S['G_diff']=cum_at(st)/sx                              # canal différentiel Σχ(p) (biais de Chebyshev)
S['G_diff_perm']=cum_at(st_perm)/sx                    # témoin grammaire permutée
S['G_sojourn']=cum_at(np.concatenate([[0],st[1:]*st[:-1]]))/sx     # N11+N55−N15−N51
S['G_sojourn_perm']=cum_at(np.concatenate([[0],st_perm[1:]*st_perm[:-1]]))/sx
S['G_noise']=rng.standard_normal(len(u))               # témoin sans information
gaps=np.diff(p3).astype(float)
S['Q_quad']=cum_at(np.concatenate([[0],gaps*gaps/(2*p3[:-1])]))
# ---- temps-indice : rang du zéro n = 1..5000
n=np.arange(1,5001); T=zeros
pn=primes[n-1].astype(float); pn1=primes[n].astype(float)
Z={'n':n.astype(float),'T':T,'gapT':np.concatenate([[np.nan],np.diff(T)]),'Occ':pn,'pmin':pn1,
   'log_gap_prime':np.log(pn1/pn),'Delta':np.log(pn1/pn)-np.pi/T}
for b in [0.5]+BETAS:
    phi=np.arctan(T/b)
    k=np.ceil((T*np.log(pn)-phi)/np.pi)-1
    Cm=np.exp((phi+k*np.pi)/T); Cp=np.exp((phi+(k+1)*np.pi)/T)
    Z[f'pivot_k_b{b}']=k; Z[f'logCplus_minus_logpmin_b{b}']=np.log(Cp)-np.log(pn1)
    Z[f'read_Cplus_lt_pmin_b{b}']=(Cp<pn1).astype(float)
    Z[f'phi_b{b}']=phi
Z['log_gap_prime_perm']=rng.permutation(Z['log_gap_prime'])
np.savez_compressed(OUT/'u_series.npz',u=u,**S)
np.savez_compressed(OUT/'rank_series.npz',**Z)
meta={'experiment':'E377','x_max':XMAX,'du':DU,'u_range':[U0,U1],'n_grid':len(u),'n_primes':int(len(primes)),
      'zeros_source':str(DATA.relative_to(HERE.parent.parent)),'n_zeros':5000,'T_max':float(zeros[-1]),
      'nyquist_T':float(math.pi/DU),'betas_off':BETAS,'n0_off':N0S,'T_off':[float(zeros[k-1]) for k in N0S],
      'truncations':KS,'shift_gamma':0.37,'seed':377,
      'control_explicit_formula_max_abs_Rarith_minus_Rspec5000':float(np.max(np.abs(S['R_arith']-S['R_spec_5000']))),
      'control_truncation_max_abs_Rspec5000_minus_Rspec2000':float(np.max(np.abs(S['R_spec_5000']-S['R_spec_2000']))),
      'off_max_abs_shift':{f'n{n0}_b{b}':float(np.max(np.abs(S[f'R_arith_OFF_n{n0}_b{b}']-S['R_arith']))) for n0 in N0S for b in BETAS},
      'reading_rate_Cplus_lt_pmin':{str(b):float(np.mean(Z[f'read_Cplus_lt_pmin_b{b}'])) for b in [0.5]+BETAS},
      'margin_rate_Delta_ge_0':float(np.mean(Z['Delta']>=0)),
      'Dhalf_sign':{'min':float(S['Dhalf_norm'].min()),'max':float(S['Dhalf_norm'].max()),'frac_neg':float(np.mean(S['Dhalf_norm']<0))},
      'D4_sign':{'min':float(S['D4_norm'].min()),'max':float(S['D4_norm'].max()),'frac_neg':float(np.mean(S['D4_norm']<0))},
      'build_seconds':time.time()-t0,
      'warnings':['Les quartets OFF sont synthétiques (contrefactuels), jamais des zéros de ζ',
                  'Les sommes spectrales sont tronquées (K zéros) ; T>π/du est replié par l échantillonnage',
                  'Une série finie n impose aucune borne asymptotique (contre-modèle 6)']}
(OUT/'metadata.json').write_text(json.dumps(meta,indent=2))
print(json.dumps({k:meta[k] for k in ['n_grid','n_primes','control_explicit_formula_max_abs_Rarith_minus_Rspec5000','control_truncation_max_abs_Rspec5000_minus_Rspec2000','off_max_abs_shift','reading_rate_Cplus_lt_pmin','margin_rate_Delta_ge_0','Dhalf_sign','D4_sign','build_seconds']},indent=1))
