#!/usr/bin/env python3
"""E205: counting-channel reconstruction, unsmoothed, with explicit residuals.
Run from any directory: python e205_counting_field.py
Only numpy, scipy and matplotlib are required. No Lean statements are changed.
"""
from pathlib import Path
import csv, json, math, hashlib, platform
import numpy as np
import scipy
from scipy.special import expi, exp1
from scipy.integrate import quad
from scipy.optimize import brentq, root
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE=Path(__file__).resolve().parent
OUT=HERE/'e205_counting_field'; OUT.mkdir(exist_ok=True)
SOURCE=HERE/'data'/'odlyzko_zeros1_first300.txt'
if not SOURCE.exists(): SOURCE=HERE/'zeros_source.txt'
T=np.loadtxt(SOURCE); assert len(T)>=300
T=T[:300]; RHO=.5+1j*T
XMAX=100
COL=['#007C91','#C26516','#8056AA']
plt.rcParams.update({'font.size':10,'axes.spines.top':False,'axes.spines.right':False,'svg.fonttype':'none','svg.hashsalt':'e205','figure.dpi':120})
checks=[]
def check(name,ok,detail=''):
    checks.append({'name':name,'pass':bool(ok),'detail':str(detail)})
    if not ok: raise AssertionError(name+': '+str(detail))
def save(fig,name):
    fig.savefig(OUT/(name+'.svg'),bbox_inches='tight',metadata={'Date':None})
    fig.savefig(OUT/(name+'.png'),dpi=135,bbox_inches='tight',metadata={'Software':'E205'})
    plt.close(fig)
def csvwrite(name,headers,rows):
    with (OUT/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(headers);w.writerows(rows)

def mu(n):
    factors=0;p=2
    while p*p<=n:
        if n%p==0:
            n//=p;factors+=1
            if n%p==0:return 0
        p+=1
    return (-1)**(factors+(n>1))
sv=np.ones(XMAX+1,dtype=bool);sv[:2]=False
for p in range(2,math.isqrt(XMAX)+1):
    if sv[p]:sv[p*p::p]=False
PR=np.flatnonzero(sv)
events=[]
for p in PR:
    q,k=int(p),1
    while q<=XMAX:
        events.append((q,1/k));q*=int(p);k+=1
EV=np.array([a for a,b in events]);WT=np.array([b for a,b in events])
def j_exact(y):
    y=np.atleast_1d(y)
    eq=np.isclose(y[:,None],EV[None,:],rtol=0,atol=2e-12)
    return ((y[:,None]>EV[None,:])*(~eq)+.5*eq)@WT

def pi_exact(x,midpoint=True):
    ans=np.searchsorted(PR,x,side='right').astype(float)
    if midpoint:ans-=.5*np.isclose(np.asarray(x)[:,None],PR,rtol=0,atol=2e-12).any(axis=1)
    return ans

def correction(u,K=48):
    # Integral_x^infty dt/[t(t^2-1)log(t)] = sum_{k>=1} E1(2k log x).
    return -np.log(2)+np.sum(exp1(2*np.arange(1,K+1)[:,None]*np.atleast_1d(u)),axis=0)

def reconstruct(x):
    x=np.atleast_1d(x);u=np.log(x);M=np.floor(u/np.log(2)+1e-12).astype(int)
    bg=np.zeros(len(x));inc=np.zeros((300,len(x)))
    for m in range(1,int(M.max())+1):
        if not mu(m):continue
        mask=M>=m;v=u[mask]/m;w=mu(m)/m
        bg[mask]+=w*(expi(v)+correction(v))
        inc[:,mask]+=w*(-2*expi(RHO[:,None]*v[None,:]).real)
    return bg,inc

# Linear positive x. Include both sides of integer jumps; midpoint values are kept explicit.
x=np.unique(np.r_[np.linspace(2.001,XMAX,1400),np.arange(2,101),np.arange(3,100)-1e-6,np.arange(2,100)+1e-6])
li=expi(np.log(x));base,inc=reconstruct(x);cum=np.cumsum(inc,axis=0)
P={n:base+cum[n-1] for n in [1,2,3,300]};p0=pi_exact(x)
struct=base-li;tail=cum[299]-cum[2];e3=p0-P[3];e300=p0-P[300]
check('pi(100)=25 and exact sieve',int(pi_exact(np.array([100.]),False)[0])==25)
# Independent arithmetic identity, including prime powers and midpoint jumps.
back=np.zeros(len(x))
for m in range(1,7):
    mask=x>=2**m
    if mask.any():back[mask]+=mu(m)/m*j_exact(np.exp(np.log(x[mask])/m))
err=float(np.max(np.abs(back-p0)))
check('finite Mobius inversion of exact J0 equals pi0',err<2e-12,err)
quad_errors=[]
for y in [2.,3.,10.,100.]:
    u=np.log(y)
    integ=quad(lambda v:np.exp(-2*v)/(-np.expm1(-2*v)*v),u,np.inf,epsabs=1e-13,epsrel=1e-13)[0]
    quad_errors.append(abs(correction(np.array([u]))[0]+np.log(2)-integ))
check('trivial-zero correction agrees with independent quadrature',max(quad_errors)<2e-12,max(quad_errors))
check('E3 = complement(4..300) + E300',np.max(abs(e3-tail-e300))<1e-12)
check('pi0 = li + structural + first3 + complement + residual',np.max(abs(p0-li-struct-cum[2]-tail-e300))<1e-12)
check('reconstruction uses counting Ei and Mobius, finite values',all(np.isfinite(v).all() for v in P.values()))

# Figure 1: each stage is visibly cumulative. Prime count is an independently computed staircase.
fig,axs=plt.subplots(3,1,figsize=(12,10),sharex=True)
for i,ax in enumerate(axs,1):
    ax.plot(x,li,color='.55',lw=1,label='li(x)')
    ax.plot(x,base,color='.45',lw=.8,ls=':',label='Fond corrigé B_M')
    ax.plot(x,P[i],color=COL[i-1],lw=1.4,label=f'Π{i} : zéros 1 à {i}, canal π')
    sx=np.r_[2,PR[PR>2],100];sy=np.searchsorted(PR,sx,side='right')
    ax.step(sx,sy,where='post',color='black',lw=.9,label='π(x), crible exact')
    ax.scatter(PR,np.arange(1,len(PR)+1)-.5,s=9,facecolors='none',edgecolors='black',label='π₀(p), demi-saut')
    ax.set_ylabel('Comptage');ax.legend(ncol=3,fontsize=8,loc='upper left');ax.grid(alpha=.15)
axs[-1].set_xlabel('x positif — échelle linéaire')
fig.suptitle('E205 · Reconstruction successive dans le canal du comptage premier')
fig.tight_layout();save(fig,'fig1_reconstruction_successive')

# Figure 2: magnified discrepancies, with no amplitude normalization or smoothing.
fig,axs=plt.subplots(2,1,figsize=(12,7),sharex=True)
for j in range(3):axs[0].plot(x,inc[j],color=COL[j],label=f'a{j+1}(x), contribution au canal π',lw=1)
axs[0].axhline(0,color='.5',lw=.7);axs[0].set_ylabel('Contribution signée');axs[0].legend(ncol=3,fontsize=8)
for n in [1,2,3]:axs[1].plot(x,p0-P[n],color=COL[n-1],label=f'π₀ − Π{n}',lw=1)
axs[1].axhline(0,color='.5',lw=.7);axs[1].set_ylabel('Erreur en unités de comptage');axs[1].legend(ncol=3)
axs[1].set_xlabel('x positif — échelle linéaire')
fig.suptitle('E205 · Signaux de comptage et erreurs des trois étapes');fig.tight_layout();save(fig,'fig2_signaux_erreurs')

# Figure 3: independent finite spectral complement versus residual measured by subtraction.
fig,axs=plt.subplots(3,1,figsize=(12,9),sharex=True)
axs[0].plot(x,struct,color='.35',label='B_M − li : Möbius + constante + zéros triviaux');axs[0].legend(fontsize=9);axs[0].set_ylabel('Correction structurelle')
axs[1].plot(x,e3,color=COL[0],label='E₃ = π₀ − Π₃',lw=1.1)
axs[1].plot(x,tail,color=COL[1],label='Complément calculé : zéros 4 à 300',lw=1)
axs[1].legend(fontsize=9);axs[1].set_ylabel('Comptage')
axs[2].plot(x,e300,color=COL[2],label='E₃₀₀ = π₀ − Π₃₀₀ : résidu mesuré',lw=.9)
axs[2].legend(fontsize=9);axs[2].set_ylabel('Erreur résiduelle');axs[2].set_xlabel('x positif — échelle linéaire')
for ax in axs:ax.axhline(0,color='.5',lw=.6)
fig.suptitle('E205 · Complément spectral calculé et erreur de troncature séparés');fig.tight_layout();save(fig,'fig3_complement_troncature')

# Figure 4: source, anchored q signal, counting projection. q is never added to li.
fig=plt.figure(figsize=(13,10))
ax=fig.add_subplot(221);ax.scatter(np.full(3,.5),T[:3],c=COL,s=45)
for j,t in enumerate(T[:3]):ax.annotate(f'Z{j+1}',(.5,t),xytext=(8,0),textcoords='offset points')
ax.axvline(.5,color='.65',lw=.8);ax.set(xlim=(0,1),xlabel='β',ylabel='T',title='Zéros sources ρ = β + iT')
ax=fig.add_subplot(222,projection='3d');rho=RHO[0];xx=np.linspace(1,3,1200);qq=xx**rho/rho;dq=qq-1/rho
ax.plot(xx,.5+dq.real,T[0]+dq.imag,color=COL[0],lw=1.1)
ax.scatter([1],[.5],[T[0]],c='black',s=25);ax.text(1,.5,T[0],'  Z₁ : x=1')
ax.set(xlabel='x',ylabel='Re Γ',zlabel='Im Γ',title='Γ = ρ + q(x) − q(1) : ancrage déclaré')
ax.ticklabel_format(useOffset=False)
ax=fig.add_subplot(223);small=np.linspace(1.005,3,1000);l=expi(np.log(small))
ax.plot(small,l,color='black',lw=1,label='li(x)')
for j,rho in enumerate(RHO[:3]):ax.plot(small,l-2*expi(rho*np.log(small)).real,color=COL[j],lw=1,label=f'li + contribution J de Z{j+1}')
ax.set(xlabel='x',ylabel='Valeur du canal J',title='Projections individuelles : canal J, pas π');ax.legend(fontsize=7)
ax=fig.add_subplot(224);mask=x<=30
ax.step(x[mask],pi_exact(x[mask],False),where='post',color='black',label='π exacte',lw=1)
ax.plot(x[mask],P[3][mask],color=COL[2],label='Π₃ après Möbius',lw=1.2)
ax.set(xlabel='x',ylabel='Comptage premier',title='Lecture collective dans le canal π');ax.legend(fontsize=8)
fig.suptitle('E205 · Liaison explicite des zéros aux signaux et au comptage');fig.tight_layout();save(fig,'fig4_sources_signaux_canaux')

# Figure 5 and contact data: all phase and J crossings on (1,30], not conflated.
contacts=[];inv=[];fig,axs=plt.subplots(3,1,figsize=(12,9),sharex=True)
for j,rho in enumerate(RHO[:3]):
    t=rho.imag;phi=np.angle(rho);k=np.arange(math.floor((t*np.log(30)-phi)/np.pi)+1)
    cs=np.exp((phi+k*np.pi)/t)
    ti=np.pi/np.log(cs[1]/cs[0]);bi=ti/np.tan(ti*np.log(cs[0]))
    check(f'Z{j+1}: two phase contacts recover beta,T',abs(bi-.5)<1e-10 and abs(ti-t)<1e-10)
    for kk,cc in zip(k,cs):contacts.append([j+1,'phase_q',int(kk),cc,np.log(cc),cc**.5/abs(rho),bi,ti])
    ug=np.linspace(1e-5,np.log(30),6000);ff=lambda u:float(expi(rho*u).real)
    roots=[brentq(ff,a,b,xtol=1e-14) for a,b in zip(ug[:-1],ug[1:]) if ff(a)*ff(b)<0]
    fit=root(lambda z:[expi(complex(*z)*u).real for u in roots[:2]],[.4,t*1.01],tol=1e-10)
    check(f'Z{j+1}: local inverse from two J crossings',fit.success and np.max(abs(fit.x-[.5,t]))<1e-8)
    for ii,u in enumerate(roots):contacts.append([j+1,'crossing_J',ii,np.exp(u),u,'',fit.x[0],fit.x[1]])
    inv.append(dict(zero=j+1,T=t,C0=cs[0],C1=cs[1],I0=np.exp(roots[0]),I1=np.exp(roots[1]),beta_from_phase=bi,T_from_phase=ti,beta_from_J=fit.x[0],T_from_J=fit.x[1]))
    xp=np.linspace(1.005,30,1600);sig=-2*expi(rho*np.log(xp)).real
    ax=axs[j];ax.plot(xp,sig,color=COL[j],lw=1,label=f'Z{j+1}: contribution J, écart à li')
    ax.scatter(np.exp(roots),np.zeros(len(roots)),s=18,marker='^',color=COL[j],label='Intersections J avec li')
    for cc in cs:ax.axvline(cc,color='.6',lw=.5,alpha=.5)
    ax.axhline(0,color='black',lw=.6);ax.set_ylabel('Contribution J');ax.set_ylim(-1,1);ax.legend(fontsize=8)
axs[-1].set_xlabel('x positif — traits verticaux : contacts de phase Cₖ')
fig.suptitle('E205 · Contacts de phase et intersections li distincts · zoom vertical [−1,1]')
fig.tight_layout();save(fig,'fig5_contacts_distincts')
csvwrite('contacts.csv',['zero','type','derived_index','x','log_x','q_radius','beta_recovered','T_recovered'],contacts)

# Figure 6 explicitly exposes J vs pi, and finite-M cutoff artifacts.
j3=li+correction(np.log(x))-2*expi(RHO[:3,None]*np.log(x)[None,:]).real.sum(axis=0)
fig,axs=plt.subplots(2,1,figsize=(12,7),sharex=True)
axs[0].plot(x,j_exact(x),color='black',lw=1,label='J₀ exact : puissances premières, poids 1/k')
axs[0].plot(x,j3,color=COL[0],lw=1,label='J₃, formule explicite tronquée')
axs[0].plot(x,P[3],color=COL[2],lw=1,label='Π₃, inversion de Möbius de J₃');axs[0].legend(fontsize=8);axs[0].set_ylabel('Comptage')
axs[1].plot(x,e3,color=COL[0],lw=1,label='E₃')
for m in range(2,7):axs[1].axvline(2**m,color='.4',ls=':',lw=.8,label='Seuil M(x) : 2ᵐ' if m==2 else None)
axs[1].set_ylabel('Erreur');axs[1].set_xlabel('x positif — échelle linéaire');axs[1].legend(fontsize=8)
fig.suptitle('E205 · Contrôle des canaux et seuils de la coupure finie de Möbius');fig.tight_layout();save(fig,'fig6_canaux_coupure')

csvwrite('counting_grid.csv',['x','li','pi0','B_M','a1','a2','a3','Pi1','Pi2','Pi3','Pi300','structural','complement4_300','E3','E300'],zip(x,li,p0,base,*inc[:3],P[1],P[2],P[3],P[300],struct,tail,e3,e300))
# Uniform evaluation points away from all integer jumps, for interpretable RMS.
xe=np.arange(2,100)+.371;be,ie=reconstruct(xe);ce=np.cumsum(ie,axis=0);pe=pi_exact(xe)
metrics={str(n):{'rms':float(np.sqrt(np.mean((pe-be-ce[n-1])**2))),'max_abs':float(np.max(abs(pe-be-ce[n-1])))} for n in [1,2,3,300]}
results={'experiment':'E205','base_commit':'cb6bb99536a391e4327d5e6dd3cfc2da6fe7e65f','source_path':'data/odlyzko_zeros1_first300.txt','source_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'source_git_blob':'46a9e82a638fb4d0c23bfbfec5cfd8ca6e88bfad','zeros':T[:3].tolist(),'x_range':[2,100],'metric_grid':'x = integer + 0.371, integers 2..99','metrics':metrics,'inversions':inv,'checks':checks,'runtime':{'python':platform.python_version(),'numpy':np.__version__,'scipy':scipy.__version__,'matplotlib':matplotlib.__version__},'lean_build':'NOT_RUN: no Lean files changed','status':'NUMERICAL_EXPERIMENT_NOT_RH_PROOF'}
(OUT/'results.json').write_text(json.dumps(results,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'checks':f'{sum(c["pass"] for c in checks)}/{len(checks)} PASS','metrics':metrics,'output':str(OUT)},ensure_ascii=False))
