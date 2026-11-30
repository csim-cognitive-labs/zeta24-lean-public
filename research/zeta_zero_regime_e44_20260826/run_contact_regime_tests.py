import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 80
OUT = Path(__file__).with_name('CONTACT_REGIME_REPLAY.json')


def B(m,L,q):
    if q == 0:
        return mp.mpf(m)/mp.log(L)
    return m*mp.pi*q/mp.tan(mp.pi*q*mp.log(L))


def Gamma(m,q):
    return m*mp.pi*q


def Dext(m,L,q):
    if q == 0:
        return mp.pi*mp.log(L)-2*m*mp.pi
    return mp.tan(mp.pi*q*mp.log(L))/q-2*m*mp.pi


def contacts(beta,gamma,m=1,k=0):
    phi=mp.atan2(gamma,beta)
    return (mp.e**(m*(phi+k*mp.pi)/gamma),
            mp.e**(m*(phi+(k+1)*mp.pi)/gamma))

rows=[]
for n in range(1,9):
    L=mp.e**(-mp.mpf(1)/(2*n))
    rows.append({'index':n,'family':'trivial','L':mp.nstr(L,40),'R':'Infinity','q':'0',
                 'beta':mp.nstr(B(1,L,0),30),'gamma':'0','Dext':mp.nstr(Dext(1,L,0),30),
                 'abs_zeta':mp.nstr(abs(mp.zeta(B(1,L,0))),20)})

g=mp.im(mp.zetazero(1)); q=g/mp.pi
for beta in [mp.mpf('.4'),mp.mpf('.5'),mp.mpf('.6')]:
    L,R=contacts(beta,g)
    rows.append({'index':9,'family':'first_interior_control','beta':mp.nstr(beta,4),
                 'gamma':mp.nstr(g,40),'q':mp.nstr(q,40),'L':mp.nstr(L,40),'R':mp.nstr(R,40),
                 'beta_recovered':mp.nstr(B(1,L,q),30),'Dext':mp.nstr(Dext(1,L,q),30),
                 'abs_zeta':mp.nstr(abs(mp.zeta(B(1,L,q)+1j*Gamma(1,q))),20)})

out={'formula':{'B':'m*pi*q/tan(pi*q*log L), q>0; m/log L at q=0',
                'Gamma':'m*pi*q','Zext':'zeta(B+i*Gamma)','Dext':'m*pi*(1/B-2)'},
     'rows':rows}
OUT.write_text(json.dumps(out,indent=2))
print(json.dumps(rows[-3:],indent=2))
