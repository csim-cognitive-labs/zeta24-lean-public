#!/usr/bin/env python3
"""Compact reproducibility plot for E371--E375; no inferential overlay."""
import json
from pathlib import Path
import numpy as np
import matplotlib.pyplot as plt
ROOT=Path(__file__).resolve().parent
def run():
    e371=json.loads((ROOT/'e371_results.json').read_text()); e375=json.loads((ROOT/'e375_results.json').read_text())
    fig,ax=plt.subplots(1,2,figsize=(12,4.5))
    ref=np.asarray(e371['reference_heights'])
    for n,color in zip((12,24,36),('C0','C1','C2')):
        est=np.asarray(e371['results'][str(n)]['frequencies'])
        ax[0].plot(est,np.full(len(est),n),'.',color=color,label=f'estimation N={n}')
    ax[0].plot(ref,np.full(len(ref),0),'k|',label='références, contrôle')
    ax[0].set(xlabel='hauteur T',ylabel='N de la série',title='E371–E372 : fréquences et références')
    ax[0].legend(fontsize=8)
    b=[r['beta_scenario'] for r in e375['rows']]; d=[r['rms_difference'] for r in e375['rows']]
    ax[1].plot(b,d,'o-'); ax[1].set(xlabel='scénario beta synthétique',ylabel='écart RMS ON/OFF',title='E375 : quartet synthétique')
    fig.tight_layout(); fig.savefig(ROOT/'e371_e376_reconstruction_audit.png',dpi=160); plt.close(fig)
if __name__=='__main__': run(); print('plot written')
