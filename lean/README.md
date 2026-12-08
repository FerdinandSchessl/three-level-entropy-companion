# Formal statements

`CompanionProofs.lean` imports the formal results used or compared in the paper. The replay command in the [companion README](../README.md) compiles the local source files, then checks the aggregate and its transitive dependencies in a fresh Lean kernel. The local files have German and English theorem names. The following table identifies their mathematical content.

| Modules | Mathematical content |
|---|---|
| `SternRoh`, `RohEntropie`, `AffineNormierung`, `RationalePopulationen` | Raw counts, Shannon entropy, the equal-energy affine line, and its unique primitive representation up to interchange. |
| `SternEbene`, `PfadKlassen`, `ZwoelfKlassen`, `ZweiFormen` | The joint valuation kernel, proportional endpoint forms, class patterns and independence. |
| `KernelMinors`, `Height`, `PrimeParts`, `Routing` | Complementary minors and divisibility. The forest height estimate assumes the specified tree routes and local bounds. The final exponential comparison gives the cutoff 148. |
| `RankOne`, `RankThree`, `Triangle` | The rank-one rational-root obstruction, the rank-three raw cofactor bound of 864, and the triangle secant obstruction. The exhaustion of the rank-three integer box is a separate finite calculation. |
| `FuenfAnker`, `Zentralteiler`, `SternTeiler`, `SternHoehe`, `Zentrenhoehe`, `GemeinsamePrimstelle` | Valuation identities, common divisors and bounds for endpoint coordinates. |
| `ZPrimprofil`, `ZPrimstuetze`, `SechsTraeger` | The prime support of endpoint ratios and its restrictions when the six endpoint forms are pairwise nonproportional. |
| `SchrittteilerX`, `Schrittteiler`, `SchrittWurzeln`, `SchrittNetz` | Primes dividing the common step, extraction of rational powers, and the vanishing valuation row under the indicated class hypotheses. |
| `WieferichDreieck`, `DreifachAnker`, `SechsUnterHoehe` | The rational power at the opposite endpoints, the prime-square congruence, and its height-dependent obstruction. |
| `SechsMinoren`, `GitterTeiler`, `SechsGitter`, `SchrittHoehe`, `SechsEnde` | The complementary-minor bound for six classes and the six-class exclusion starting with rational populations. |
| `KlassischeBasis`, `Mindesthoehe`, `MindesthoeheSechs` | A lower height obstruction and its six-class specialization. |
| `FuenfLuecke`, `FuenfKanten`, `SchleifeDyadisch` | The two-hit prime profile, the two-edge power gap under its algebraic hypotheses, and the dyadic loop obstruction. |
| `ListenWald`, `UniversalLists` | Exact integer-part sets for the forest comparison. The first module includes the 52-profile table for the smaller bound. The second checks all 63 profiles at the bound used in the paper, the three empty intersections, both singleton comparisons and the 61 odd primes up to 297. |
| `AuditSpec`, `CompanionProofs` | Expanded statement checks, a distinct equal-energy population pair as a model check, and the common import root. |

The full passage from physical populations to the finite group-profile computation is proved in the paper. The formal table theorem concerns the explicit enumeration at its stated bound.
