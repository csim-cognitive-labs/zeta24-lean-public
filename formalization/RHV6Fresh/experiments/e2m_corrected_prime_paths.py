#!/usr/bin/env python3
"""All prime-edge paths crossed by adjacent zeta ordinates; axis overlay CONTROL ONLY."""
import numpy as np, math, csv, argparse, hashlib
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument("--zeros",required=True);ap.add_argument("--out",default="e2m_corrected_paths");a=ap.parse_args()
T=np.loadtxt(a.zeros);assert len(T)==2001052 and np.all(np.diff(T)>0)
M=math.ceil(T[-1])+100;sieve=np.ones(M+1,dtype=bool);sieve[:2]=False
for p in range(2,math.isqrt(M)+1):
 if sieve[p]:sieve[p*p::p]=False
P=np.flatnonzero(sieve);P=P[P>=5];left=P[:-1];right=P[1:]
L=np.searchsorted(right,T[:-1],side="right");R=np.searchsorted(right,T[1:],side="right");K=R-L
codes=((left%6==5).astype(np.int8)*2+(right%6==5).astype(np.int8))
prefix=np.zeros((4,len(right)+1),dtype=np.int32)
for c in range(4):prefix[c,1:]=np.cumsum(codes==c)
counts=np.column_stack([prefix[c,R]-prefix[c,L] for c in range(4)])
assert np.all(counts.sum(axis=1)==K)
assert np.all(np.abs(counts[:,1]-counts[:,2])<=1)
out=Path(a.out);out.mkdir(parents=True,exist_ok=True)
with open(out/"block_summary.csv","w",newline="") as f:
 w=csv.writer(f);w.writerow(["zero_rank_start","zero_rank_end","zero_pairs","no_prime_edge","one_prime_edge","two_plus_edges","max_edges","edges_11","edges_15","edges_51","edges_55","cross_balance"])
 for lo in range(0,len(K),100000):
  hi=min(lo+100000,len(K));cc=counts[lo:hi].sum(axis=0)
  w.writerow([lo+1,hi+1,hi-lo,int(np.sum(K[lo:hi]==0)),int(np.sum(K[lo:hi]==1)),int(np.sum(K[lo:hi]>=2)),int(K[lo:hi].max()),*map(int,cc),int(cc[1]-cc[2])])
with open(out/"nonempty_paths.csv","w",newline="") as f:
 w=csv.writer(f);w.writerow(["zero_rank_j","T_j","T_next","number_edges","first_prime_left","last_prime_right","count_11","count_15","count_51","count_55","transition_word"])
 for i in np.flatnonzero(K):
  word=" ".join(["11","15","51","55"][int(c)] for c in codes[L[i]:R[i]])
  w.writerow([i+1,T[i],T[i+1],int(K[i]),int(left[L[i]]),int(right[R[i]-1]),*map(int,counts[i]),word])
np.savez_compressed(out/"all_zero_pair_paths.npz",T=T,edge_start_index=L,edge_end_index=R,edge_counts=counts)
print("zeros",len(T),"pairs",len(K),"edges",int(K.sum()),"none",int((K==0).sum()),"one",int((K==1).sum()),"two_plus",int((K>=2).sum()))
print("counts 11,15,51,55",counts.sum(axis=0).tolist())
print("SHA256",hashlib.sha256(Path(a.zeros).read_bytes()).hexdigest())
