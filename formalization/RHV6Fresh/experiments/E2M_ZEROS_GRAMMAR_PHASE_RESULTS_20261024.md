# E2M — Two million zeta ordinates against prime grammar and phase (2026-10-24)

## Source / integrity
User-supplied plain-text file `zero`, 35 MB, exactly **2,001,052** strictly increasing real ordinates, no duplicate or nonfinite ordinate observed. SHA-256 `2ef7b752c2f17405222e670a61098250c8e4e09047f823f41e2b41a7b378e7c6`. First 14.134725142, rank 1,000,000: 600269.677012445, rank 2,000,000: 1131944.471824862, last 1132490.658714411. These are heights of known on-line zeros; they do NOT certify no off-line zeros. File contents verified locally; the 35 MB source is **not committed** because the available GitHub contents write API is not a suitable bulk-file transport. Preserve the original locally; obtain identical bytes by provenance/checksum before running the published script. Do not claim full dataset is hosted on main.

## Experiment and actual execution
Local script was executed against all 2,001,052 heights; its reproducible counterpart `e_2million_zeros_grammar_phase.py` is committed on main. Tested 32 log-prime frequencies, 32 log(p+1) controls, and 64 selected log-consecutive-prime-ratio frequencies. Spectral statistic A_N(f)=N^{-1}Σ_j exp(i T_j f). Four windows: all, first 100k, ranks 950001–1050000, last 100k. Computed additional spacing statistics over 100k consecutive gaps in five height regions. The output CSV files were produced locally and are not yet published to main.

## Main findings (full 2M set)
Median |A_N(log p)| for the 32 sampled primes = **0.0468352227138**.
Median |A_N(log(p+1))| for the 32 sampled neighbors = **0.00000395123437**.
Examples:
| n | Re A_N(log n) | |A_N(log n)| |
|---|---:|---:|
| 5 | -0.0648309210 | 0.0648309210 |
| 7 | -0.0662476440 | 0.0662476440 |
| 11 | -0.0651213785 | 0.0651213785 |
| 13 | -0.0640761699 | 0.0640761699 |
| 8=2^3 | -0.022073 | 0.022073 |
| 32=2^5 | -0.011036 | 0.011036 |

Crucial: 8 and 32 are prime powers, **not negative controls**. Prime and prime-power Fourier peaks are compatible with the classical Landau explicit formula and von Mangoldt weighting. Their existence is NOT a novel ON-regime stability theorem, and the prime-vs-neighbor sample is not matched for frequency, multiplicity or smooth-window effects. Re-run with a smoothed height window, genuine non-prime-power controls, and the expected von Mangoldt normalization.

## Spacing evolution (observed)
| zero ranks | mean height gap | normalized gap std |
|---|---:|---:|
| 1–100001 | 0.749077951 | 0.429248 |
| 450001–550001 | 0.579926237 | 0.407208 |
| 950001–1050001 | 0.547941022 | 0.408254 |
| 1450001–1550001 | 0.530775217 | 0.408778 |
| 1900001–2000001 | 0.520207532 | 0.409360 |

The raw spacing contracts as height increases; normalized variation is roughly stable after the earliest region. This is descriptive; not an RH argument.

## Grammar cross-check
Separate sample: 5000 consecutive prime gaps, from p=5 to 48647. Counts 994,1490,1490,1026 and sums 11046,14522,11800,11274 for 1→1,1→5,5→1,5→5. Crossing difference 2722; with equal crossing counts at N=5000, modulo-6-adjusted cell residual -43. At N=4539, crossing counts 1350 vs 1351; therefore **do not apply** the equal-count shortcut there. Phase increment Δθ_n(T)=T log(q/p) is exact and positive, with telescoping total T log(p_N/5). The signed-cross increment ratio at N=5000 is 0.086138333816; independent of T by linearity. No identification of zero index with prime-gap index is justified.

## Causal conclusions and unresolved tests
1. The two-million-zero dataset gives a much stronger empirical measurement of the known arithmetic spectral resonance at log-primes and log-prime-powers.
2. The modulo-6 four-transition grammar is a partition of the prime channel. It cannot be credited with the generic Landau peaks without an additional **transition-specific signed identity** surviving subtraction of the unpartitioned von Mangoldt baseline.
3. New falsifiable test: define transition-weighted Fourier coefficients at log p, subtract the expected contributions from class frequency and prime-power terms, and compare with state-permuted / gap-permuted controls preserving grammar constraints. Establish whether a residual remains beyond the classical formula.
4. Do not infer ON conservation or OFF exclusion from 2M zeros known to be ON. OFF simulations must preserve mirror pairs and the exact zeroTerm/counting channel; use them only as falsification controls, never as a proof.
5. Distinguish zero count (2,001,052) from prime-gap sample size (5,000); enlarge prime sample separately, and test multiple prime ranges and zero-height windows. Without this, increasing zeros alone cannot establish a universal grammar property.
6. To bridge to RH, require an independent arithmetic bound on the **common channel**, signed mass+moment, or exact remainder energy, with quantifiers and a genuine improvement over existing estimates. A Fourier peak is not that bound.

## Requested follow-up
Fable must audit all prior theorem contracts and deliver a Sonnet plan *after* rerunning the full-data experiment, including exact power-of-prime control, independent gap samples, transition-specific Fourier decomposition, and finite-vs-infinite distinction. Do not start Sonnet without review.
