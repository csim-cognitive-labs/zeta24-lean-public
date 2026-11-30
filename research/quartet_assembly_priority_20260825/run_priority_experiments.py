from __future__ import annotations

import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 80
ROOT = Path(__file__).resolve().parent
OUT = ROOT / "RESULTS.json"

GAMMAS = [mp.mpf(x) for x in [
"14.13472514173469379045725198356247027078","21.02203963877155499262847959389690277733","25.01085758014568876321379099256282181866","30.42487612585951321031189753058409132018","32.93506158773918969066236896407490348881","37.58617815882567125721776348070533282141","40.91871901214749518739812691463325439573","43.32707328091499951949612216540680578265","48.00515088116715972794247274942751604169","49.77383247767230218191678467856372405772","52.97032147771446064414729660888099006383","56.44624769706339480436775947670612755278","59.3470440026023530796536486749922190311","60.83177852460980984425990182452400380291","65.11254404808160666087505425318370502935"]]
B6,B5,B4 = mp.mpf('.6'),mp.mpf('.5'),mp.mpf('.4')


def sieve(n):
    a=[True]*(n+1); a[0]=a[1]=False
    for p in range(2,int(n**.5)+1):
        if a[p]:
            for q in range(p*p,n+1,p): a[q]=False
    return [i for i,v in enumerate(a) if v]

PRIMES=sieve(100000)
CANONICAL=PRIMES[:16]


def step(beta,gamma,p,q):
    rho=mp.mpc(beta,gamma)
    return (mp.power(p,rho)-mp.power(q,rho))/(rho*(rho+1))


def quartet(beta1,beta2,gamma,p,q):
    return step(beta1,gamma,p,q)+step(beta2,gamma,p,q)+step(beta1,-gamma,p,q)+step(beta2,-gamma,p,q)


def off_minus_on(gamma,p,q):
    # OFF: two simple members at each signed height. ON: one critical support of multiplicity two
    # at each signed height, represented as two identical beta=.5 terms.
    return mp.re(quartet(B6,B4,gamma,p,q)-quartet(B5,B5,gamma,p,q))


def phi(beta,gamma): return mp.atan2(gamma,beta)

def contacts(beta,gamma,m,k):
    ph=phi(beta,gamma)
    return mp.exp(m*(ph+k*mp.pi)/gamma),mp.exp(m*(ph+(k+1)*mp.pi)/gamma)

def branch(gamma,m,p): return int(mp.floor((gamma*mp.log(p)/m-phi(B5,gamma))/mp.pi))


def prime_powers(limit):
    out=[]
    for q in PRIMES:
        x,a=q,1
        while x<=limit:
            out.append((x,q,a)); x*=q; a+=1
    return sorted(out)

POWERS=prime_powers(100000)

def arith(beta,gamma,m,p):
    k=branch(gamma,m,p); l,r=contacts(beta,gamma,m,k)
    ps=tuple(q for q in PRIMES if l<q<=r)
    pp=tuple(t for t in POWERS if l<t[0]<=r)
    return l,r,len(ps),mp.fsum(mp.log(q) for _,q,_ in pp)


def main():
    max_conj=max_full_im=mp.mpf('0')
    edge_rows=[]
    for n,g in enumerate(GAMMAS,1):
        p,q=CANONICAL[n-1],CANONICAL[n]
        u6,u4=step(B6,g,p,q),step(B4,g,p,q)
        l6,l4=step(B6,-g,p,q),step(B4,-g,p,q)
        max_conj=max(max_conj,abs(l6-mp.conj(u6)),abs(l4-mp.conj(u4)))
        max_full_im=max(max_full_im,abs(mp.im(u6+u4+l6+l4)))
        off=mp.re(quartet(B6,B4,g,p,q)); on=mp.re(quartet(B5,B5,g,p,q))
        edge_rows.append({'n':n,'p':p,'q':q,'off':mp.nstr(off,20),'on':mp.nstr(on,20),'difference':mp.nstr(off-on,20)})

    returns=[]
    for i in range(2,20):
        a,b,c=PRIMES[i:i+3]
        if a%6==c%6: returns.append((i+1,a,b,c))
    block_abs=[]; max_tel=mp.mpf('0')
    for _,a,b,c in returns:
        for g in GAMMAS:
            s=off_minus_on(g,a,b)+off_minus_on(g,b,c); bnd=off_minus_on(g,a,c)
            block_abs.append(abs(s)); max_tel=max(max_tel,abs(s-bnd))

    midpoint=[]; nzpi=[]; nzpsi=[]; per_row=[]
    for n,(g,p) in enumerate(zip(GAMMAS,CANONICAL[:15]),1):
        rp=[]; rs=[]
        for m in range(1,36):
            l6,r6,pi6,psi6=arith(B6,g,m,p); l5,r5,pi5,psi5=arith(B5,g,m,p); l4,r4,pi4,psi4=arith(B4,g,m,p)
            d=mp.log(l6)+mp.log(l4)-2*mp.log(l5); dr=mp.log(r6)+mp.log(r4)-2*mp.log(r5)
            assert abs(d-dr)<mp.mpf('1e-60'); midpoint.append(d)
            cpi=pi6+pi4-2*pi5; cpsi=psi6+psi4-2*psi5
            if cpi!=0: nzpi.append((n,m,cpi)); rp.append(m)
            if abs(cpsi)>mp.mpf('1e-50'): nzpsi.append((n,m,mp.nstr(cpsi,20))); rs.append(m)
        per_row.append({'n':n,'first_delta_pi_stage':rp[0] if rp else None,'first_delta_psi_stage':rs[0] if rs else None})

    diffs=[mp.mpf(r['difference']) for r in edge_rows]
    result={
      'X17_internal_conjugation':{'tested_edges':15,'max_member_conjugation_error':mp.nstr(max_conj,12),'max_full_quartet_imaginary_residual':mp.nstr(max_full_im,12)},
      'X18_full_quartet_vs_on':{'tested_edges':15,'nonzero_differences':sum(abs(x)>mp.mpf('1e-50') for x in diffs),'min_abs_difference':mp.nstr(min(abs(x) for x in diffs),18),'max_abs_difference':mp.nstr(max(abs(x) for x in diffs),18),'rows':edge_rows},
      'X19_return_pivot':{'return_blocks':[list(x) for x in returns],'cases':len(block_abs),'zero_block_differences':sum(x<mp.mpf('1e-50') for x in block_abs),'min_abs_block_difference':mp.nstr(min(block_abs),18),'max_telescoping_error':mp.nstr(max_tel,12),'existing_lean_theorem':'row_telescoping'},
      'X20_midpoint_and_symmetric_arithmetic':{'cells_tested':len(midpoint),'strict_positive_log_midpoint_defect_cells':sum(x>0 for x in midpoint),'min_log_midpoint_defect':mp.nstr(min(midpoint),18),'max_log_midpoint_defect':mp.nstr(max(midpoint),18),'symmetric_delta_pi_nonzero_cells':len(nzpi),'symmetric_delta_psi_nonzero_cells':len(nzpsi),'rows_with_some_delta_pi':len({n for n,_,_ in nzpi}),'rows_with_some_delta_psi':len({n for n,_,_ in nzpsi}),'per_row':per_row},
      'status':{'quartet_internal_reality':'CONFIRMED_NUMERICALLY','full_quartet_off_equals_on_after_member_sum':'REFUTED_ON_15_CANONICAL_EDGES','simple_grammar_return_closes_defect':'REFUTED_BY_TELESCOPING_AND_REPLAY','arithmetic_pair_cancellation_identity':'REFUTED_ON_TESTED_STAGES','rh_proved':False}
    }
    OUT.write_text(json.dumps(result,indent=2),encoding='utf-8')
    print(json.dumps(result['status'],indent=2))

if __name__=='__main__': main()
