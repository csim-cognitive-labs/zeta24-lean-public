# Lean design choice

The first independent Lean kernel will avoid matrices. It will represent a two-branch transformed transport by its two positive radial entries. This keeps the terminal algebra transparent:

- direct entry = `R ^ (-d)`;
- reflected entry = `R ^ d`;
- return product = 1;
- grammatical reversal swaps the entries;
- naturality/commutation means the swapped transport equals itself;
- equality of entries plus `R>1` forces `d=0`.

A matrix realization can be added after this scalar pair compiles; it is not needed to certify the logical core.
