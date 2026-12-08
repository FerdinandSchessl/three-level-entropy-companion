# Energy and entropy determine strictly decreasing rational populations on three equally spaced levels

This companion verifies the finite steps of the proof with Python and checks selected mathematical statements in Lean. On levels 0, 1 and 2, two positive, strictly decreasing rational probability vectors with the same mean energy and Shannon entropy coincide, for every common denominator. The paper derives an exhaustive case split and supplies the reduction from the population model to each certificate.

## Exact calculations

From this directory, use Python 3.12 with its standard library. Each command prints JSON followed by its own `PASS` line and raises an error if its certificate fails.

```sh
python3 verify.py primes
python3 verify.py rank
python3 verify.py forest
```

- **P, primes.** Tests the possible exponents in the height inequalities, the signed prime-square identity and all 61 odd primes up to 297. No prime in this range satisfies the base-two Wieferich congruence. The prime 1093 is a positive control for the modular test. The command also checks the examples in the introduction, a negative entropy control and the fixed-energy example in the finite-precision remark (Section 6).
- **R, rank.** Computes the extremal determinant over all 32³ triples of binary rows. The descent of the height bound ends at 864. Two independent enumerations with exact product tests cover 5,724,473,040 ordered sextuples. The modular filter leaves six candidates. Their signed 2-adic imbalances are −1066, −3266, 3366, 5956, −508 and 24, in increasing order of the first count. An additional valuation-score filter leaves 49,420 ties, each rejected by integer powers.
- **F, forest.** Enumerates the 63 group profiles under the strict bound A < 2¹⁴⁹. From every labelled pair and profile it computes the allowable lower coordinate on an adjacent axis. All three pairs of sets of integer parts have empty intersection. The two single-group comparisons give 4 versus 8, and 6 versus 24. Directions in the JSON are source axis to target axis. The Python calculation uses the entire signed exponent range from −148 to 148.

## Formal verification

Use Python 3.12, Git and Elan with its `lake` launcher. The root toolchain file selects Lean 4.29.0-rc1. The Lake manifest pins all nine dependency revisions, including Mathlib at `7f14c9709869e0314c06df65e99d65da6e38ca69`. Prepare the dependencies, then run the checks from this directory:

```sh
lake env true
lake exe cache get --skip-proofwidgets
lake env python3 -IB lean/replay.py
```

A fresh installation obtains the toolchain, dependency sources and compiled Mathlib cache in the first two steps or when the toolchain is first selected. With these dependencies installed, the final command builds the 46 bundled local modules with warnings treated as errors and replays their common import in the official Lean checker with `--fresh`. It uses a fresh temporary build directory. The explicit statement checks, numerical lists and subject of each module are described in the [module index](lean/README.md).

## Proof register

The numbered statements are in the accompanying paper. P, R, F and L refer to the three Python commands above and the last Lean command. Conditional Lean lemmas begin from the premises indicated. All reductions from arbitrary populations outside the stated formal scope are in the mathematical text.

| Assertion | Text argument and executable evidence |
|---|---|
| Main theorem | Final case split in Section 5 with P, R and F. |
| Examples and primitive representation | Exact count products (P). Rational normalization, orientation and the entropy identity in Section 2. L includes `Vierklassen.Populationen.eindeutiger_primitiver_rohsatz` and `gleichentropie_liefert_rohprodukt` in the same namespace. |
| Ranks zero and one | Nonzero column and rational root theorem. L includes `ThermalRankOne.impossible_small_edge` from the generator equation. |
| Rank three and its box | Determinant bound, height descent and complete finite decision (R). L includes `ThermalRankThree.raw_height` from explicit primitive and cofactor data. |
| Minor bounds and tangent | Complementary minors and Hadamard. L includes `ThermalKernelMinors.gcd_bound_for_signed_raw` and `ThermalKernelMinors.bounded_tangent`. |
| Possible graphs | Unique orientation, tangent and incident-edge arguments in Section 3. L includes `ThermalTriangle.no_triangle` from the ordered secant hypotheses. |
| Forest and universal height | Prime projections, path ratios and diagonal dominance in Section 3. P checks the integer cutoffs. L includes `ThermalRouting.forest_height_from_routes` and `ThermalHeight.bound` under their stated hypotheses. |
| Step primes | Free axis and lifting. L includes `SchrittNetz.schrittzeile_null_ohne_rang` for the loop-free implication. |
| Odd prime on all three axes | Congruences from the weighted rows at p and p², followed by P. L includes `Sechs.Dreieck.gegenpotenz`, `Sechs.Dreieck.gegenanker_modquadrat` and `UniversalLists.prime_square_test`. |
| Odd prime on two axes and the power gap | Group profile and divisibility. L includes `Sechsklassen.FuenfLuecke.zweitrefferprofil` and `Sechsklassen.FuenfLuecke.keine_zwei_kanten`. |
| Repeated edge and one loop | Class structure and prime support, followed by a dyadic contradiction. L includes `Sechs.Schleife.zwei_potenzen` for the specified ratios. |
| Final profile comparison | Section 5 derives the transfer and filtering rules. F scans the full exponent range. L checks the six lists and singleton comparisons by integer arithmetic at the same height via `UniversalLists.certificate`. |
| Six distinct classes | The local minor bound and primitive divisibility imply A < 2⁴². P checks the numerical cutoff. L includes `SechsNetz.lokale_hoehe` and `SechsNetz.populationen_ohne_sechs`. |
| Finite precision | Strict concavity, an exact pair at fixed energy (P), and a one-sided inequality for the entropy deficit. |

## Resource measurements

Times are wall-clock seconds and memory is peak resident set size in KiB from one Linux x86-64 run. The test began in an empty project using local mirrors of the pinned repositories and cached library objects. A network installation has different setup costs. The formal replay includes its build and uses precompiled library dependencies.

| Command | Seconds | Peak KiB |
|---|---:|---:|
| P | 0.04 | 15,104 |
| R | 7.03 | 15,872 |
| F | 0.07 | 15,104 |
| Lake dependency resolution | 16.44 | 814,848 |
| Mathlib cache setup | 16.90 | 903,004 |
| L | 663.24 | 6,025,340 |
