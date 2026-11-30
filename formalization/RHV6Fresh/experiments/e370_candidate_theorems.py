#!/usr/bin/env python3
"""E370: classify candidate identities versus the missing arithmetic theorem."""
import json
from e364_fixed_spectral_windows import ROOT

def run():
    out={'experiment':'E370','candidates':[
      {'name':'fixed finite renormalized signal','status':'identity','content':'fixed frequencies and coefficients define one function of u; window changes only evaluation interval'},
      {'name':'contact inversion','status':'identity under authentic consecutive-contact hypotheses','content':'direct control recovers T and beta; no prime-only contact construction'},
      {'name':'spectral window telescoping','status':'identity','content':'difference across adjacent windows telescopes by subtraction; not compensation'},
      {'name':'arithmetic independent constraint','status':'open','content':'no new uniform bound on the collective remainder was obtained'},
      {'name':'RH closure','status':'not proved','content':'finite fixed-zero experiments cannot replace the omitted infinite spectral complement'}]}
    (ROOT/'e370_results.json').write_text(json.dumps(out,indent=2)+'\n'); return out
if __name__=='__main__': print(json.dumps({'candidates':len(run()['candidates'])}))
