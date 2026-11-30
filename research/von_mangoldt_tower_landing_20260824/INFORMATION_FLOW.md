# Information-flow ledger

`INFORMATION_FLOW.csv` is the machine-readable G18/G19 ledger. Its decisive loss points are:

1. `trueZeroReturnTransport_eq` cancels `reflectedRowCoeff rho`. The resulting `towerCharacter` retains the complex value, hence `d` and `gamma`, but no longer carries a field that distinguishes a true zero from an arbitrary complex point.
2. The local full atom keeps `(branch,p,m,d,gamma)` exactly before aggregation. Its identity is algebraic and therefore also zerohood-free unless the true-zero source is retained in parallel.
3. The first branch aggregation is proven noninjective: changing `d` to `-d` swaps the two inputs and leaves the sum fixed. Member identity and signed `d` are lost there.
4. The canonical global prime continuation restores true-zero provenance only through its pole at the exact evaluation point. Its local order/residue/regular part are finite extractions, but they do not invert the sums over primes and prime powers.
5. `PrimeHeightCrossFiber` in the strip is a raw totalized `tsum`, not a proved sectorwise analytic continuation. The separate `tau15/tau51` continuations depend on a free `Corr` for which no canonical inhabitant is proved.
6. In `zeta-23-lean`, `gammaOf rho` and the finite evaluation vector retain radial information before pair assembly. The pair block then sums conjugate members into `2xx^T-2yy^T`; later rank/trace/Frobenius/index compression has no proved inverse to the ordered pair.

The CSV classifications concern exact information flow, not a proof premise. Numerical collision absence is never promoted to injectivity.
