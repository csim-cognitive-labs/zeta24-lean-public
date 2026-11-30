# E070 — C+ prime-event readout — results

Date: 2026-09-15

This is experimental control, not a proof premise.

## 1. Exact internal Tower identity

For the 15 historical rows, the numerical check of

`log(C+) - log(C-) = pi/T`

has maximum floating error `5.69e-16`.

Conclusion: `pi/T` is retained as the exact internal logarithmic width between consecutive Tower incidences. It is not identified with a prime gap.

## 2. ON calibration: the event containing C+

For beta = 1/2 and the historical branches

`k = [4,10,14,22,26,33,37,42,50,53,60,66,70,74,81]`,

the left prime of the unique prime gap containing `C+` is exactly

`[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]`.

These are consecutive primes. Therefore the 15/15 historical ON rows satisfy the event readout

`p_r < C+ < p_(r+1)`

with `p_r` equal to the historical pointed prime.

Representative full table:

| i | k | pointed p | C+ | next prime | event match |
|---:|---:|---:|---:|---:|:---:|
|1|4|3|3.386956682246|5|yes|
|2|10|5|5.570367919385|7|yes|
|3|14|7|7.001627926974|11|yes|
|4|22|11|11.313628568043|13|yes|
|5|26|13|13.772789780756|17|yes|
|6|33|17|17.872880198571|19|yes|
|7|37|19|19.213121613095|23|yes|
|8|42|23|23.426433450072|29|yes|
|9|50|29|29.081100356062|31|yes|
|10|53|31|31.177417414409|37|yes|
|11|60|37|38.370820037842|41|yes|
|12|66|41|42.804675692522|43|yes|
|13|70|43|44.025942761549|47|yes|
|14|74|47|49.352196508088|53|yes|
|15|81|53|53.538235430116|59|yes|

## 3. E069 stability neighborhood

Re-running the E069 beta grid in `[0.4,0.6]` gives:

`CPLUS_EVENT_RETAINED = 163 / 163`.

So every tested perturbation keeps `C+` in the same prime event as its historical pointed prime.

## 4. Wider synthetic OFF control

For beta values `0.10, 0.25, 0.40, 0.45, 0.49` and their mirrors `1-beta`, keeping the historical branch k frozen:

`CPLUS_EVENT_RETAINED_BROAD_OFF = 148 / 150`.

The only two initial-stage changes are both at the third historical height:

- beta = 0.90, k=14: `C+ = 6.997155802942`, so its event left prime is 5 rather than 7;
- beta = 0.75, k=14: `C+ = 6.998832034749`, so its event left prime is 5 rather than 7.

Therefore fixed height plus fixed historical k does **not** imply universal invariance of the C+ prime event. The near-critical stability is real and very strong in the tested region, but it is not a universal theorem.

This is consistent with E48: OFF member/mirror contact states may share the same canonical axis locally, while their fixed non-unit multiplicative displacement eventually exposes different prime content at a later stage. E48 observed this in all 75 tested cases, with first divergence stages from 14 to 163.

## 5. Prime-event gaps are variable

For the 15 ON events, the arithmetic prime gaps are

`[2,2,4,2,4,2,4,6,2,6,4,2,4,6,6]`.

They are not the Tower quantity `pi/T`.

Correct interpretation:

- `pi/T` = fixed logarithmic step inside one Tower at fixed height;
- `p_(r+1)-p_r` = variable arithmetic width of a prime event;
- one Tower step may stay inside a prime event, cross one event boundary, or cross several prime boundaries depending on location and scale.

## 6. Correct replacement of the rejected bilateral singleton law

The universally rejected law

`p_(r-1) < C- < p_r < C+ < p_(r+1)`

should not be required.

The robust local readout is instead the event containing `C+`:

`RightEvent(C+) = unique consecutive-prime gap (p_r,p_(r+1)) containing C+`.

This definition does not care how many primes lie between C- and C+.

The scientific bridge still to formalize is then not a singleton cell theorem, but the member-sensitive identification between this `C+` event readout and the canonical M9 event/occurrence for the same genuine member, with provenance preserved.

## 7. No claim beyond the data

The 15-zero calibration and the controlled OFF tests support the corrected event orientation. They do not by themselves prove the universal `C+ -> M9 occurrence` weld for all genuine zeros. That universal bridge must be derived formally from the zero-source/M9 and contact-event structures, not inserted as a premise.
