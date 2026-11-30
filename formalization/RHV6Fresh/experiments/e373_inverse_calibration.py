#!/usr/bin/env python3
"""E373: synthetic ON calibration and method-error measurement."""
import json, numpy as np
from e364_fixed_spectral_windows import ROOT, TS, q_signal
from e371_distinct_frequency_recovery import recover
def run():
    rng=np.random.default_rng(371); u=np.linspace(np.log(2e3),np.log(1e9),700); out={'experiment':'E373','controls':[]}
    for n in (12,24,36):
        y=np.array([q_signal(z,TS[:n]) for z in u]); res=recover(u,y,n)
        err=np.abs(np.array(res['frequencies'])-TS[:n]); out['controls'].append({'N':n,'max_frequency_error':float(err.max()),'median_frequency_error':float(np.median(err)),'residual_rms':res['residual_rms'],'beta_status':'not identifiable from ON-normalized signal'})
    out['noise_control']='No dispersion is promoted to a rigorous bound; numerical calibration only.'
    (ROOT/'e373_results.json').write_text(json.dumps(out,indent=2)+'\n'); return out
if __name__=='__main__': run(); print('E373 written')
