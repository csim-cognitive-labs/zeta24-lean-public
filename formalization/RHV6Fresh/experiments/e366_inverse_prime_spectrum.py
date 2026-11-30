#!/usr/bin/env python3
"""E366: blind finite harmonic discovery from the arithmetic normalized remainder."""
import json, math
from pathlib import Path
import numpy as np
from e364_fixed_spectral_windows import ROOT, load_windows, TS

def run():
    p,g=load_windows(); xs=p[::200]; n=int(p[-1]); lp=np.zeros(n+1,dtype=np.int64); sieve=bytearray(b'\1')*(n+1); sieve[:2]=b'\0\0'
    for q in range(2,int(n**.5)+1):
        if sieve[q]: sieve[q*q:n+1:q]=b'\0'*(((n-q*q)//q)+1)
    for q in range(2,n+1):
        if sieve[q]:
            m=q
            while m<=n: lp[m]=q; m*=q
    psi=np.cumsum(np.log(np.maximum(lp,1.0))); u=np.log(xs); y=(psi[xs]-xs)/np.sqrt(xs)
    # Discovery grid is independent of certified heights.  It is a coarse spectral
    # diagnostic, not a Prony certificate; omitted components and staircase sampling remain.
    grid=np.linspace(8,125,2341); scores=[]
    for t in grid:
        A=np.column_stack((np.cos(t*u),np.sin(t*u)))
        scores.append(float(np.linalg.norm(A.T@y)))
    idx=np.argsort(scores)[-12:][::-1]; estimates=grid[idx]
    nearest=[float(TS[np.argmin(abs(TS-t))]) for t in estimates]
    out={'experiment':'E366','sampling':'every 200th prime, arithmetic psi including all prime powers','method':'blind single-frequency cosine/sine projection over a grid; no supplied T values','estimated_frequencies':estimates.tolist(),'nearest_reference_heights':nearest,'score_top':np.asarray(scores)[idx].tolist(),'identifiability':'frequency peaks are aliased/biased by finite range, staircase sampling and omitted infinite complement; beta is not identifiable from ON-normalized data alone','status':'numerical discovery diagnostic, not a zero reconstruction theorem'}
    (ROOT/'e366_results.json').write_text(json.dumps(out,indent=2)+'\n'); return out
if __name__=='__main__': print(json.dumps({'estimated':len(run()['estimated_frequencies'])}))
