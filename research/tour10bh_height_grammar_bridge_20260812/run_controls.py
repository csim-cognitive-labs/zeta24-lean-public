import math,json,time
from pathlib import Path
import numpy as np, mpmath as mp
OUT=Path('/mnt/data/height_grammar_campaign'); rng=np.random.default_rng(2026081203)
XMAX=20_000_000; KZERO=100; KFIT=20

def sieve(n):
 a=np.ones(n+1,dtype=np.bool_); a[:2]=False
 for p in range(2,int(math.isqrt(n))+1):
  if a[p]: a[p*p:n+1:p]=False
 return np.flatnonzero(a).astype(np.int64)
def normv(v):
 n=np.linalg.norm(v); return v/n if n>1e-30 else v
def coh(a,b): return float(abs(np.vdot(normv(a),normv(b))))

pr=sieve(XMAX); p=pr[pr>3]; left=p[:-1]; right=p[1:]; gaps=right-left; cls=(gaps%6).astype(np.int8); resid=gaps.astype(float)-np.log(left.astype(float)); ul=np.log(left.astype(float)); du=np.log(right/left)
mp.mp.dps=40; zeros=np.array([float(mp.im(mp.zetazero(k))) for k in range(1,KZERO+1)]); dg=np.diff(zeros)
edges=np.linspace(math.log(1e4),math.log(XMAX),4); W=[]
for i in range(3):
 idx=np.flatnonzero((ul>=edges[i])&(ul<edges[i+1]));
 if len(idx)>100000: idx=np.sort(rng.choice(idx,100000,replace=False))
 W.append(idx)

def coeffs(labels):
 out=[]
 for idx in W:
  u=ul[idx]; r=resid[idx]; lab=labels[idx]; arr=[]
  for g in zeros[:KFIT]:
   z=r*np.exp(-1j*g*u)
   arr.append(np.array([z[lab==c].sum() for c in (0,2,4)],complex))
  out.append(arr)
 return out
V=coeffs(cls)
within=[]
for w in range(3):
 cs=[coh(V[w][i],V[w][j]) for i in range(KFIT) for j in range(i+1,KFIT)]
 within.append({'window':w+1,'median':float(np.median(cs)),'p10':float(np.quantile(cs,.1))})
per=[]
for k in range(KFIT): per.append(float(np.mean([coh(V[0][k],V[1][k]),coh(V[0][k],V[2][k]),coh(V[1][k],V[2][k])])))
real_med=float(np.median(per))
null=[]
for rep in range(20):
 sh=cls.copy(); rng.shuffle(sh); X=coeffs(sh); vals=[]
 for k in range(KFIT): vals.append(float(np.mean([coh(X[0][k],X[1][k]),coh(X[0][k],X[2][k]),coh(X[1][k],X[2][k])])))
 null.append(float(np.median(vals)))
base=np.flatnonzero(ul>=math.log(1e4)); samp={}
for c in (0,2,4):
 ix=base[cls[base]==c]; samp[c]=rng.choice(ix,min(2000,len(ix)),replace=False)
def Q(vals):
 out=np.empty((len(vals),3),complex)
 for j,x in enumerate(vals):
  for ci,c in enumerate((0,2,4)): out[j,ci]=np.exp(1j*x*ul[samp[c]]).mean()
 return out
def rough(q): return float(np.sum(np.linalg.norm(np.diff(q,axis=0),axis=1)**2))
qr=Q(dg); rr=rough(qr)
perm=[]
for _ in range(1000): perm.append(rough(qr[rng.permutation(len(qr))]))
medgap=float(np.median(dg)); weak=[]
for _ in range(100):
 z=zeros.copy(); z[1:-1]+=rng.normal(0,.001*medgap,len(z)-2); z=np.sort(z); weak.append(rough(Q(np.diff(z))))
span=zeros[-1]-zeros[0]; iid=[]
for _ in range(100):
 x=rng.exponential(1,size=99); x=x/x.sum()*span; iid.append(rough(Q(x)))
qc=np.ones((1,3),complex); imp=[]
for pos in range(len(qr)+1): imp.append(rough(np.vstack([qr[:pos],qc,qr[pos:]]))-rr)
def L(x): return np.array([np.exp(1j*x*du[samp[c]]).mean() for c in (0,2,4)])
coll=np.ones(3,complex); ld=np.array([np.linalg.norm(L(x)-coll) for x in dg])
near=[]
for x in [1,0.1,0.01,0.001,0]:
 v=L(x); T=v.sum();B=2*v[0]-v[1]-v[2];O=v[1]-v[2];near.append({'dg':x,'dist':float(np.linalg.norm(v-coll)),'B':float(abs(B)),'O':float(abs(O)),'T':float(abs(T))})
def ac(beta,g):
 rho=complex(beta,g); return -1/(rho*(rho+1))
def term(beta,g,x): return ac(beta,g)*np.exp(complex(beta,g)*math.log(x))
xs=np.geomspace(1e4,XMAX,200); full=[]
for beta in [.55,.6,.75,.9]:
 vals=[]
 for x in xs:
  critical=2*term(.5,zeros[0],x); off=term(beta,zeros[0],x)+term(1-beta,zeros[0],x)
  vals.append(abs(off-critical)/max(abs(critical),1e-30))
 full.append({'beta':beta,'median_rel':float(np.median(vals)),'at_xmax':float(vals[-1]),'max':float(max(vals))})
res={
 'E2b_direct_event_fixed_direction':within,
 'E3b_direct_event_compatible':{'real_per_gamma':per,'real_median':real_med,'null_medians':null,'null_median':float(np.median(null)),'null_max':float(max(null)),'empirical_fraction_null_ge_real':float(np.mean(np.array(null)>=real_med))},
 'E4_controls_fast':{'sample_per_class':2000,'real_rough':rr,'perm_mean':float(np.mean(perm)),'perm_sd':float(np.std(perm)),'real_percentile_perm':float(np.mean(np.array(perm)<=rr)),'weak_mean':float(np.mean(weak)),'weak_sd':float(np.std(weak)),'real_z_weak':float((rr-np.mean(weak))/np.std(weak)),'iid_mean':float(np.mean(iid)),'iid_sd':float(np.std(iid)),'real_percentile_iid':float(np.mean(np.array(iid)<=rr)),'collision_impact_min':float(min(imp)),'collision_impact_median':float(np.median(imp)),'collision_impact_max':float(max(imp))},
 'E5_local_collision':{'real_min_dist':float(ld.min()),'real_median_dist':float(np.median(ld)),'near':near},
 'E5_amplitude':full
}
(OUT/'CONTROLS_FAST.json').write_text(json.dumps(res,indent=2),encoding='utf-8')
print(json.dumps({'E2b':within,'E3b_real':real_med,'E3b_nullmed':res['E3b_direct_event_compatible']['null_median'],'E3b_p':res['E3b_direct_event_compatible']['empirical_fraction_null_ge_real'],'E4':res['E4_controls_fast'],'E5local':res['E5_local_collision'],'E5amp':full},indent=2))
