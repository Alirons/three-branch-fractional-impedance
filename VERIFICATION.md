# Verifying the results

All statements use the complete, single-interval, $T=2$ impedance record defined in Section 2. Exchanging the two resistive branches counts as the same realization. Use the hypotheses of the indicated result when applying a declaration.

| Paper | What the kernel checks | Lean sources and declarations |
| --- | --- | --- |
| Section 2, Lemma 1 | Necessary and sufficient coefficient test for a resistive cubic with prescribed real roots | [CPEDoubleCancellationImpedance](ChemProofs/CPEDoubleCancellationImpedance.lean), `PhysicalPoleTest`, `physical_pole_test_iff` |
| Section 3, Result 1(a) | Component recovery from the complete impedance when its reduced denominator has degree nine | [CPECoprimeCubics](ChemProofs/CPECoprimeCubics.lean), `match_of_common_factor`; [CPECoprimeIdentification](ChemProofs/CPECoprimeIdentification.lean), `identifiable_of_observed_degree`, `identifiable` |
| Section 3, Result 1(b) | Reduction to the resistive quintic, record equivalence and uniqueness at a repeated negative root | [CPEOcticReduction](ChemProofs/CPEOcticReduction.lean), `octic_to_quintic`; [CPEOcticCriterion](ChemProofs/CPEOcticCriterion.lean), `ambiguity_iff`; [CPEOcticCount](ChemProofs/CPEOcticCount.lean), `repeated_unique` |
| Result 1(b), Table 1 and Figure 2 | The surviving pairing, compatible weight ratios and equality of the complete records | [CPEOcticOnlyPair](ChemProofs/CPEOcticOnlyPair.lean), `only_pair`, `exponent_order`, `weight_ray_iff`, `full_exchange_iff`; [CPEOcticDegree](ChemProofs/CPEOcticDegree.lean), `ambiguity_of_degree_eight` |
| Section 4, Result 2(a), and Lemma A.1 | The one-variable test for supplied exponents, recovery of conductances and existence of a completed positive circuit | [CPEOwnExponents](ChemProofs/CPEOwnExponents.lean), `eliminant_iff`, `candidate_unique`, `pass_unique`, `conductances_unique`, `from_record`, `to_record`; [CPEOwnRealization](ChemProofs/CPEOwnRealization.lean), `realize_conductances`; [CPEOwnEliminantBounds](ChemProofs/CPEOwnEliminantBounds.lean), `eliminant_degree` |
| Section 4, Result 2(b), and Lemma B.1 | Global physical arcs, admissible higher-pole exponents, endpoint degeneracies and directions of the two projections | [CPEOcticDistribution](ChemProofs/CPEOcticDistribution.lean), `certifiedEnclosure`, `physical_distribution`, `branch_directions`; [CPEOcticPhysicalArc](ChemProofs/CPEOcticPhysicalArc.lean), `own_arcs`, `alpha_range`, `unique_components` |
| Figure 3B, Table 2 and Appendix B | Half-order section, endpoint isolations and a separate closed-band proof for $0.49\le c\le0.51$ | [CPEOcticDistribution](ChemProofs/CPEOcticDistribution.lean), `half_order_unique`; [CPEOcticSectionChecks](ChemProofs/CPEOcticSectionChecks.lean); [CPEOwnEndpointBounds](ChemProofs/CPEOwnEndpointBounds.lean); [CPEOcticNarrowFamily](ChemProofs/CPEOcticNarrowFamily.lean), `narrow_family`, `narrow_analytic_branch` |
| Section 5, recovery at nonreal and exclusive poles | Recovery of each branch carrying a nonreal quadratic and matching at two exclusive poles | [CPEGlobalComplex](ChemProofs/CPEGlobalComplex.lean), `nonreal_match_of_distinct_denominators`; [CPEGlobalEndpoints](ChemProofs/CPEGlobalEndpoints.lean), `exclusive_first` |
| Lemma C.1, used in Result 1(b) | Second divided-difference estimates and exclusion of the reversed ordering | [CPEDoubleCancellationCurve](ChemProofs/CPEDoubleCancellationCurve.lean), `second_gt_eighteen`, `second_gt_value`; [CPEOcticOnlyPair](ChemProofs/CPEOcticOnlyPair.lean), `no_other_layout` |
| Lemma C.2, used in Result 3 | At most two branch exponents for a fixed positive and a fixed negative real root | [CPEPairMultiplicity](ChemProofs/CPEPairMultiplicity.lean), `pair_at_most_two` |
| Result 3 and Figure 5 | The upper bound with pairwise different denominators and attainment with actual positive-pole sharing | [CPEGlobalCount](ChemProofs/CPEGlobalCount.lean), `at_most_two_distinct_denominators`; [CPESharedPositiveSharp](ChemProofs/CPESharedPositiveSharp.lean), `two_attained_shared_positive` |

The denominator question in Section 4 asks whether compatible positive weights exist. Applying the result to an already specified circuit requires checking its weight ratio against the ray in Section 3. The last paragraph of Section 5 exhibits the continuum obtained by splitting a fixed weight between two identical resistive denominators.

## Build the Lean project

```sh
lake exe cache get
lake build
```

The [entry point](ChemProofs.lean) imports the results above and their analytic dependencies. To compile an individual target, use, for example, `lake build ChemProofs.CPEOcticDistribution` or `lake build ChemProofs.CPESharedPositiveSharp`. The [verification workflow](.github/workflows/verify.yml) builds the standalone project with the pinned versions.

## Independently reproduce the enclosures

From the root, run `python3 tools/certify_arcs.py` with Python 3. The program encloses reals between multiples of $10^{-23}$ using directed integer rounding and integer square roots. It starts with the outer rectangle derived in Appendix B and checks the physical exclusions, strip boundaries, transversality, monotonicity, endpoint isolators, half-order bounds and closed narrow band.

| Calculation | Outer cover | Strip cover | Lower / upper strip edges |
| --- | ---: | ---: | ---: |
| Independent Python verification | 33,321 leaves | 76,306 leaves | 256 / 256 intervals |
| Certificate consumed by Lean | 2,288 leaves | 128 leaves | 26 / 23 intervals |

The independent narrow-band check uses 1,250 subintervals. The formal narrow-band proof uses 625. To regenerate the discrete input for the Lean global covers, run `python3 tools/make_cpe_octic_cover.py` and compare `CPEOcticCoverData.lean`, the `CPEOcticCoverPart*.lean` files and `CPEOcticGlobalChecks.lean` with the checked-in versions. The generator proposes the subdivisions. Lean checks their mathematical meaning.
