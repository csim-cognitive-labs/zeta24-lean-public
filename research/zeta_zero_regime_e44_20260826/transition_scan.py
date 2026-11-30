import json, mpmath as mp
mp.mp.dps = 60

def xi(s):
    return mp.mpf('0.5')*s*(s-1)*mp.pi**(-s/2)*mp.gamma(s/2)*mp.zeta(s)

def u(beta,gamma):
    return mp.atan2(gamma,beta)/mp.pi

trivial=[]
for n in range(1,16):
    trivial.append({'n':n,'beta':-2*n,'gamma':0,'xi':mp.nstr(xi(1+2*n),25)})

nontrivial=[]
for n in range(1,16):
    z=mp.zetazero(n); g=mp.im(z); b=mp.mpf('0.5')
    nontrivial.append({'n':n,'beta':0.5,'gamma':mp.nstr(g,30),'u':mp.nstr(u(b,g),25),'abs_zeta':mp.nstr(abs(mp.zeta(b+1j*g)),10),'abs_xi':mp.nstr(abs(xi(b+1j*g)),10)})

out={'trivial':trivial,'nontrivial':nontrivial,'first_nontrivial':nontrivial[0]}
open('TRANSITION_SCAN_REPLAY.json','w').write(json.dumps(out,indent=2))
print(json.dumps(out['first_nontrivial'],indent=2))
