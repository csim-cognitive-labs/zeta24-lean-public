# E47 — zéro-height passage ↔ contact-read canonical prime edge

## Question

For the first 15 genuine nontrivial zeros already used by E45, compare each adjacent zero-height passage with the canonical prime edge read by the tangent-contact tower of the left zero.

## Result

There are 14 adjacent zero passages. In all 14 cases:

```text
contact_first_prime_gap(Z_i)
= pivot(Z_{i+1}) - pivot(Z_i).
```

The pivot sequence is:

```text
3,5,7,11,13,17,19,23,29,31,37,41,43,47,53
```

and the 14 contact-read prime gaps are therefore:

```text
2,2,4,2,4,2,4,6,2,6,4,2,4,6.
```

The corresponding real zero-height gaps are:

```text
6.8873144970368612022
3.9888179413741337706
5.4140185457138244471
2.5101854618796764804
4.6511165710864815666
3.3325408533218239302
2.4083542687675043321
4.6780776002521602084
1.768681596505142454
3.1964890000421584622
3.4759262193489341602
2.9007963055389582753
1.4847345220074567646
4.2807655234717968166
```

Hence raw numerical equality `deltaGamma = primeGap` is false in all 14 cases, but adjacency alignment through the contact/pivot readout is 14/14.

## Formal consequence

This experiment supports the narrow missing theorem shape:

```text
actual consecutive zero passage
  -> contact/tower localization of its left endpoint
  -> canonical pivot edge
  -> zerosPrimeGap at that SAME edge
  = gnat at that SAME edge       (von Mangoldt lock)
```

It does NOT justify replacing the actual zero-height gap by `zerosPrimeGap`: the latter is defined from the complete zero-channel reconstructed prime positions. Therefore the terminal proof must either:

1. prove an exact law from the actual zero passage/contact data to the certified prime edge strong enough to make the OFF zero-height collision impossible; or
2. prove that the OFF same-height mirror pair must select the same contact/pivot event, where the existing tangent beta uniqueness immediately forces beta=1/2.

No abstract new grammar object is required before attempting those direct arithmetic/contact compositions.
