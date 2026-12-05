# Verifying the results

All statements use the complete, single-interval, $T=2$ impedance record defined in Section 2. Exchanging the two resistive branches counts as the same realization. Use the hypotheses of the indicated result when applying a declaration.

| Paper | What the kernel checks | Lean sources and declarations |
| --- | --- | --- |
| Section 2, Lemma 1 | Necessary and sufficient coefficient test for a resistive cubic with prescribed real roots | [CPEDoubleCancellationImpedance](ChemProofs/CPEDoubleCancellationImpedance.lean), `PhysicalPoleTest`, `physical_pole_test_iff` |
| Section 3, Result 1(a) | Recovery from a reduced monic degree-nine representation of $F=N/Q$, with nonzero branch weights and a pure CPE, plus equality of the full records. Section 2 transfers the degree hypothesis from $H$ to $F$. | [CPECoprimeCubics](ChemProofs/CPECoprimeCubics.lean), `match_of_common_factor`; [CPECoprimeIdentification](ChemProofs/CPECoprimeIdentification.lean), `identifiable_of_observed_degree`, `identifiable` |
| Section 3, Lemma 2 | Reciprocal-root curve, its partial fractions and the secant obstruction used in Sections 3 and 5 | [CPEDoubleCancellationCurve](ChemProofs/CPEDoubleCancellationCurve.lean), `point_of_poles`, `Point.value`, `chord`, `second_gt_eighteen`; [CPESharpCancellationCount](ChemProofs/CPESharpCancellationCount.lean), `excludes_crossed_with_common_pair`, `excludes_crossed_factors` |
| Section 3, Result 1(b) | Reduction to the resistive quintic, record equivalence and uniqueness at a repeated negative root | [CPEOcticReduction](ChemProofs/CPEOcticReduction.lean), `octic_to_quintic`; [CPEOcticCriterion](ChemProofs/CPEOcticCriterion.lean), `ambiguity_iff`; [CPEOcticCount](ChemProofs/CPEOcticCount.lean), `repeated_unique` |
| Result 1(b), Table 1 and Figure 2 | The surviving pairing, compatible weight ratios and equality of the complete records | [CPEOcticOnlyPair](ChemProofs/CPEOcticOnlyPair.lean), `only_pair`, `exponent_order`, `weight_ray_iff`, `full_exchange_iff`; [CPEOcticDegree](ChemProofs/CPEOcticDegree.lean), `ambiguity_of_degree_eight` |
| Section 4, Result 2(a), and Lemma A.1 | The one-variable test for supplied exponents, recovery of conductances and existence of a completed positive circuit | [CPEOwnExponents](ChemProofs/CPEOwnExponents.lean), `eliminant_iff`, `candidate_unique`, `pass_unique`, `conductances_unique`, `from_record`, `to_record`; [CPEOwnRealization](ChemProofs/CPEOwnRealization.lean), `realize_conductances`; [CPEOwnEliminantBounds](ChemProofs/CPEOwnEliminantBounds.lean), `eliminant_degree` |
| Section 4, Result 2(b), and Lemma B.1 | Global physical arcs, admissible higher-pole exponents, endpoint degeneracies and both analytic projections with their directions | [CPEOcticDistribution](ChemProofs/CPEOcticDistribution.lean), `certifiedEnclosure`, `physical_distribution`, `branch_directions`; [CPEOcticPhysicalArc](ChemProofs/CPEOcticPhysicalArc.lean), `own_arcs`, `alpha_range`, `unique_components`, `exponents_increase`, `graph_analytic`, `observed_exponents_analytic`, `inverseX_apply`, `inverse_projection_analytic` |
| Figure 3, Table 2 and Appendix B | Half-order section, endpoint isolations and a separate closed-band proof for $0.49\le c\le0.51$ | [CPEOcticDistribution](ChemProofs/CPEOcticDistribution.lean), `half_order_unique`; [CPEOcticSectionChecks](ChemProofs/CPEOcticSectionChecks.lean), `half_section`, `left_section`; [CPEOwnEndpointBounds](ChemProofs/CPEOwnEndpointBounds.lean), `isolated_cubic`, `isolated_right_pair`; [CPEOwnRightBoundary](ChemProofs/CPEOwnRightBoundary.lean), `right_degeneracy`; [CPEOcticNarrowFamily](ChemProofs/CPEOcticNarrowFamily.lean), `narrow_family`, `narrow_analytic_branch` |
| Section 5, recovery at nonreal and exclusive poles | Recovery of each branch carrying a nonreal quadratic and matching at two exclusive poles | [CPEGlobalComplex](ChemProofs/CPEGlobalComplex.lean), `nonreal_match_of_distinct_denominators`; [CPEGlobalEndpoints](ChemProofs/CPEGlobalEndpoints.lean), `exclusive_first` |
| Lemma C.1, used in Result 1(b) | Second divided-difference estimates and exclusion of the reversed ordering | [CPEDoubleCancellationCurve](ChemProofs/CPEDoubleCancellationCurve.lean), `second_gt_eighteen`, `second_gt_value`; [CPEOcticOnlyPair](ChemProofs/CPEOcticOnlyPair.lean), `no_other_layout` |
| Lemma C.2, used in Result 3 | At most two branch exponents for a fixed positive and a fixed negative real root | [CPEPairMultiplicity](ChemProofs/CPEPairMultiplicity.lean), `pair_at_most_two` |
| Result 3 and Figure 5 | Any three same-record realizations contain two with the same baseline and branch multiset. Any two have the same baseline and pure branch. A constructed pair attains the bound with positive-pole sharing | [CPEGlobalCount](ChemProofs/CPEGlobalCount.lean), `at_most_two_distinct_denominators`, `baseline_and_pure_unique_distinct_denominators`; [CPESharedPositiveSharp](ChemProofs/CPESharedPositiveSharp.lean), `two_attained_shared_positive` |
| Section 6, single cancellation | Exact cancellation, observable separation and unique recovery in the example, exclusion of two cancelling assignments, and an example of a second, shared-pair realization | [HeterogeneousCPE](ChemProofs/HeterogeneousCPE.lean), `branch_factorizations`, `cancellation_identity`; [CPERecovery](ChemProofs/CPERecovery.lean), `observed_identifiable`; [CPEDoubleCancellationImpedance](ChemProofs/CPEDoubleCancellationImpedance.lean), `physical_pole_test_iff`, `no_same_impedance_of_two_cancellations`; [CPESharpCancellationCount](ChemProofs/CPESharpCancellationCount.lean), `at_most_two_pole_assignments`; [CPECancellationAmbiguity](ChemProofs/CPECancellationAmbiguity.lean), `two_branch_exchange`, `ambiguity_on_cancellation_locus` |

## Scope of the formal proofs

The Lean kernel checks the algebraic classification, the physical-domain certificates, the unique conductance pair, the two analytic exponent graphs, and the sharp record-wise bound under the assumptions of the cited declarations. For Result 1(a), every branch has $D_i(0)=-w(a_i)\ne0$. Thus $Q(0)\ne0$ for the reduced $F=N/Q$, and $dQ+z^2N$ is coprime to $Q$. This observation transfers the measured degree of $H=d+z^2F$ to the precise input of `identifiable_of_observed_degree`.

For Result 2(b), `observed_exponents_analytic` proves analyticity of both lower-pole exponents in the parameter $c$. The certified nonzero derivative of $X$ gives an analytic inverse on its physical image. At every $c$ in the open interval, `inverse_projection_analytic` establishes analyticity of that inverse and of $y\circ X^{-1}$ at $X(c)$. The endpoint and range statements specify the open image $(x_R,c_L)$. In Section 6 the explicit separation windows are hypotheses of `observed_identifiable`. The polynomial factors and the exact example check supply those windows. Within a fixed cancelling allocation, `exclusive_first` gives equality of the incident branches from their two exclusive poles. The opposite cancelling allocations are ruled out by `no_same_impedance_of_two_cancellations`. For a proposed shared pair, the elementary step in the text matches its linear numerator at the two distinct positive poles.

The manuscript supplies the state-update interpretation, the common-order expansion, and the conversions $R=b/h$ and $Q=\Delta^a/b$ at fixed $\Delta>0$. The elementary split $u/D+(B-u)/D=B/D$, the doubled-weight illustration, and the continuous-frequency mixture comparison are explained in the text. These steps and the decimal values in the figures do not have separate Lean declarations. The independent Python interval calculations, rounded table entries and plotted floating-point samples have separate roles. The samples illustrate results established over the physical domain by the formal certificates.

The denominator question in Section 4 asks whether compatible positive weights exist. Applying the result to an already specified circuit requires checking its weight ratio against the ray in Section 3. The last paragraph of Section 5 exhibits the continuum obtained by splitting a fixed weight between two identical resistive denominators.

## Build the Lean project

```sh
lake exe cache get
lake build
```

The [entry point](ChemProofs.lean) imports the results above and their analytic dependencies. To compile an individual target, use, for example, `lake build ChemProofs.CPEOcticDistribution` or `lake build ChemProofs.CPESharedPositiveSharp`. The [verification workflow](.github/workflows/verify.yml) builds the standalone project with the pinned versions.

The `#print axioms` commands in the project entry point and at the end of selected proof modules intentionally record dependencies in the build log. For the main results the reported foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. The proof sources use kernel-checked certificates and contain no `sorry`, `admit`, custom axioms or `native_decide`.

## Independently reproduce the enclosures

From the root, run `python3 tools/certify_arcs.py` with Python 3. The program encloses reals between multiples of $10^{-23}$ using directed integer rounding and integer square roots. It starts with the outer rectangle derived in Appendix B and checks the physical exclusions, strip boundaries, transversality, monotonicity, endpoint isolators, half-order bounds and closed narrow band.

| Calculation | Outer cover | Strip cover | Lower / upper strip edges |
| --- | ---: | ---: | ---: |
| Independent Python verification | 33,321 leaves | 76,306 leaves | 256 / 256 intervals |
| Certificate consumed by Lean | 2,288 leaves | 128 leaves | 26 / 23 intervals |

The independent narrow-band check uses 1,250 subintervals. The formal narrow-band proof uses 625. To regenerate the discrete input for the Lean global covers, run `python3 tools/make_cpe_octic_cover.py` and compare `CPEOcticCoverData.lean`, the `CPEOcticCoverPart*.lean` files and `CPEOcticGlobalChecks.lean` with the checked-in versions. The generator proposes the subdivisions. Lean checks their mathematical meaning.
