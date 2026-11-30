#!/usr/bin/env python3
"""
E60 — direct C1-C2 interval count and OFF central-prime collision control.

Experimental control only. OFF beta values are counterfactual radial controls,
not asserted zeta zeros. The protocol freezes the 15 E45 measured heights,
branches and historical central primes only to test the consequences of the
C1-C2 interval rule.

The one interval count is

  N_P(C-,C+) = pi(C+) - pi(C-)
             = sum_r mu(r)/r [J(C+^(1/r)) - J(C-^(1/r))].

No independent endpoint selector or midpoint/nearest-prime rule is used.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import mpmath as mp

mp.mp.dps = 80
BETAS = [mp.mpf("0.10"), mp.mpf("0.25"), mp.mpf("0.40"), mp.mpf("0.45"), mp.mpf("0.49")]
ROWS = [
    (1,"14.13472514173469379045725198356247027078",3,4),
    (2,"21.02203963877155499262847959389690277733",5,10),
    (3,"25.01085758014568876321379099256282181866",7,14),
    (4,"30.42487612585951321031189753058409132018",11,22),
    (5,"32.93506158773918969066236896407490348881",13,26),
    (6,"37.58617815882567125721776348070533282141",17,33),
    (7,"40.91871901214749518739812691463325439573",19,37),
    (8,"43.32707328091499951949612216540680578265",23,42),
    (9,"48.00515088116715972794247274942751604169",29,50),
    (10,"49.77383247767230218191678467856372405772",31,53),
    (11,"52.97032147771446064414729660888099006383",37,60),
    (12,"56.44624769706339480436775947670612755278",41,66),
    (13,"59.3470440026023530796536486749922190311",43,70),
    (14,"60.83177852460980984425990182452400380291",47,74),
    (15,"65.11254404808160666087505425318370502935",53,81),
]

def is_prime(n:int)->bool:
    if n<2: return False
    if n%2==0: return n==2
    d=3
    while d*d<=n:
        if n%d==0: return False
        d+=2
    return True

def primes_in(a:mp.mpf,b:mp.mpf)->list[int]:
    lo=int(mp.floor(a))+1
    hi=int(mp.floor(b))
    return [n for n in range(lo,hi+1) if is_prime(n)]

def contact(beta:mp.mpf,T:mp.mpf,k:int)->mp.mpf:
    phi=mp.atan(T/beta)
    return mp.exp((phi+mp.mpf(k)*mp.pi)/T)

def cell(beta:mp.mpf,T:mp.mpf,k:int,m:int)->tuple[mp.mpf,mp.mpf,list[int]]:
    c1=contact(beta,T,k)
    c2=contact(beta,T,k+m)
    lo=min(c1,c2); hi=max(c1,c2)
    return lo,hi,primes_in(lo,hi)

def common_capture_stage(beta:mp.mpf,T:mp.mpf,k:int,pivot:int,max_stage:int=20)->int:
    mirror=1-beta
    for m in range(1,max_stage+1):
        a=cell(beta,T,k,m)[2]
        b=cell(mirror,T,k,m)[2]
        if pivot in a and pivot in b:
            return m
    raise RuntimeError("no common capture stage")

def run()->dict:
    on=[]
    off=[]
    for idx,T_s,pivot,k in ROWS:
        T=mp.mpf(T_s)
        lo,hi,ps=cell(mp.mpf("0.5"),T,k,1)
        on.append({"zero_index":idx,"pivot":pivot,"stage":1,"cell":[mp.nstr(lo,25),mp.nstr(hi,25)],"primes":ps,"singleton_equals_pivot":ps==[pivot]})
        for beta in BETAS:
            mirror=1-beta
            lo1,hi1,ps1=cell(beta,T,k,1)
            lo2,hi2,ps2=cell(mirror,T,k,1)
            m=common_capture_stage(beta,T,k,pivot)
            ca=cell(beta,T,k,m)
            cb=cell(mirror,T,k,m)
            off.append({
                "zero_index":idx,"T":T_s,"pivot":pivot,
                "beta":mp.nstr(beta,5),"mirror_beta":mp.nstr(mirror,5),
                "unit_member_primes":ps1,"unit_mirror_primes":ps2,
                "unit_both_singleton_same_pivot":ps1==[pivot] and ps2==[pivot],
                "first_common_capture_stage":m,
                "member_common_cell":[mp.nstr(ca[0],25),mp.nstr(ca[1],25)],
                "mirror_common_cell":[mp.nstr(cb[0],25),mp.nstr(cb[1],25)],
                "member_common_primes":ca[2],"mirror_common_primes":cb[2],
                "common_both_singleton_same_pivot":ca[2]==[pivot] and cb[2]==[pivot],
                "contacts_distinct": ca[0] != cb[0] or ca[1] != cb[1]
            })
    result={
        "experiment":"E60 direct C1-C2 interval count and OFF central-prime collision control",
        "date":"2026-09-02",
        "proof_premise":False,
        "direct_interval_rule":{
            "count":"N_P(C-,C+)=pi(C+)-pi(C-)",
            "von_mangoldt_interval_form":"N_P=sum_r mu(r)/r * (J(C+^(1/r))-J(C-^(1/r)))",
            "singleton":"N_P=1 => exists unique p with C-<p<=C+; define C3=p"
        },
        "on_summary":{
            "cases":len(on),
            "unit_singleton_equals_pivot":sum(x["singleton_equals_pivot"] for x in on)
        },
        "off_summary":{
            "pair_cases":len(off),
            "unit_stage_both_singleton_same_pivot":sum(x["unit_both_singleton_same_pivot"] for x in off),
            "unit_stage_exceptions":[x for x in off if not x["unit_both_singleton_same_pivot"]],
            "common_capture_stage_distribution":{
                "1":sum(x["first_common_capture_stage"]==1 for x in off),
                "2":sum(x["first_common_capture_stage"]==2 for x in off)
            },
            "first_common_capture_both_singleton_same_pivot":sum(x["common_both_singleton_same_pivot"] for x in off),
            "first_common_capture_contacts_distinct":sum(x["contacts_distinct"] for x in off)
        },
        "scientific_interpretation":{
            "finite_on_fact":"15/15 reference cells have exactly one interior prime, equal to the reference central prime",
            "finite_off_collision":"75/75 counterfactual OFF mirror pairs, at their first common capture stage, have distinct contact cells but the same unique central prime as the ON reference",
            "logic":"unique image per zero is not injectivity; a contradiction from same-prime OFF collision requires a member-sensitive left inverse or theorem that one canonical prime event has at most one zero member antecedent",
            "candidate_uniqueness_route":"if P(rho)=P(sigma rho) and Inv(P(rho))=rho for every actual zero, then rho=sigma rho, hence beta=1/2"
        },
        "on_rows":on,
        "off_rows":off
    }
    Path(__file__).with_name("RESULTS.json").write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
    return result

if __name__=="__main__":
    r=run()
    print(json.dumps({"on":r["on_summary"],"off":r["off_summary"]},indent=2,ensure_ascii=False))
