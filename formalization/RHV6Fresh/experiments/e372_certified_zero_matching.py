#!/usr/bin/env python3
"""E372: one-to-one nearest matching with explicit non-match status."""
import json
import numpy as np
from e364_fixed_spectral_windows import ROOT, TS

def match(estimated, refs, tol):
    pairs=[]; used=set()
    for i,t in sorted(enumerate(estimated), key=lambda q: min(abs(q[1]-r) for r in refs)):
        choices=sorted((abs(t-r),k,r) for k,r in enumerate(refs) if k not in used)
        if choices and choices[0][0] <= tol: used.add(choices[0][1]); pairs.append((i,choices[0][1],choices[0][2],choices[0][0]))
    return pairs
def run():
    src=json.loads((ROOT/'e371_results.json').read_text()); out={'experiment':'E372','reference_status':'published control heights; beta=1/2 is reference only','results':{}}
    for ns,r in src['results'].items():
        est=r['frequencies']; tol=max(2*r['grid_resolution'], 2*np.pi/r['log_span'])
        pairs=match(est,TS[:int(ns)],tol); by_i={i:(k,t,d) for i,k,t,d in pairs}; rows=[]
        for i,t in enumerate(est):
            if i in by_i:
                k,ref,d=by_i[i]; rows.append({'T_estimated':t,'T_reference':ref,'delta_T':d,'beta_estimated':None,'beta_tolerance':None,'compatible_ON':'unresolved','status':'numerically matched reference'})
            else: rows.append({'T_estimated':t,'T_reference':None,'delta_T':None,'beta_estimated':None,'beta_tolerance':None,'compatible_ON':'unresolved','status':'unmatched; not a new zero'})
        out['results'][ns]={'frequency_tolerance_used':tol,'rows':rows,'matching_rule':'one-to-one greedy nearest match; unmatched estimates retained'}
    out['classification_rule']='No OFF label is assigned. A beta estimate is ON-compatible only when a justified interval contains 0.5; this experiment has no rigorous beta interval.'
    (ROOT/'e372_results.json').write_text(json.dumps(out,indent=2)+'\n'); return out
if __name__=='__main__': run(); print('E372 written')
