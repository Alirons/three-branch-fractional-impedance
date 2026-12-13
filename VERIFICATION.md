# Verifying the single-interval results

The [ChemRxiv v1 release](https://github.com/Alirons/three-branch-fractional-impedance/releases/tag/v1.0-chemrxiv) preserves the original proofs and manuscript. This branch extends the formalization. The PDF, title, figures and manuscript source still correspond to v1.

## What enters the proof

A `Model.Step` fixes one known $\Delta>0$. A `Model.Network` contains a positive baseline, two resistive branches $(R,Q,a)$ and one pure CPE $(Q,a)$. All resistances and coefficients are positive and each exponent lies in $(0,1)$. `Network.Equivalent` compares the actual components up to exchange of the two resistive branches. Its definition contains no transfer-function equality.

The zero-state response is defined recursively for the GL update at $T=2$. Time runs over integer indices and the input vanishes before zero. For the unit impulse $\delta$, write $y$ for the output. `FitsTrace k N Q y` tests monicity, degree $k$, coprimality and $Q(S)y=N(S)\delta$ for the forward shift $S$. Here $Q$ denotes a polynomial, distinct from the CPE coefficient. No branch, pole assignment or transfer formula enters this predicate.

The shift proof establishes equivalence between equality for every causal input, equality of the full impulse responses and equality of the rational impedances. The unique reduced monic pair exists even when a pole cancels. This argument needs no stability or convergence assumption. A finite set of noisy samples is outside the observation model.

## Physical statements to check first

Most physical statements belong to `ChemProofs.CPERecovery.Model.Network`. Source links also identify statements in other namespaces. The [entry point](ChemProofs.lean) lists the fully qualified declarations used for dependency checks.

| Part of the paper | Lean statements | Meaning |
| --- | --- | --- |
| Section 2, parameters | [CPEComponents](ChemProofs/CPEComponents.lean) · `CPE.recover_Q`, `Leg.recover_R`, `Network.realize`, `Network.equivalent_iff` | Recover $Q=\Delta^a/b$ and $R=b/h$, construct positive components from normalized branches and account for both labellings. |
| Section 2, state update | [CPESignal](ChemProofs/CPESignal.lean) · `Signal.update`, `branch_law`, `faithful`, `cancel_den` | Derive each cubic shift equation from the voltage register. Recover polynomial coefficients by applying the operator to the impulse. |
| Complete observation | [CPETraceRecovery](ChemProofs/CPETraceRecovery.lean) · `terminal`, `impulse_iff`, `all_inputs_iff`, `trace_iff`. [CPECanonical](ChemProofs/CPECanonical.lean) · `canonical`, `unique_pair`, `record_equivalence` | Relate the observable sequence identity to $H$, prove existence and uniqueness of its reduced pair and characterize equality for all inputs. |
| Section 2, common exponent | [CPECommonJet](ChemProofs/CPECommonJet.lean) · `record_jet`, `ratio`, `recover_order`. [CPECommonWeights](ChemProofs/CPECommonWeights.lean) · `identifiable`, `uniform_identifiable` | For $T=n+2$ and a finite list with positive total weight, recover the common order and total weight at each nonnegative shift. The final specialization uses the three physical branches. |
| Result 1(a) | [CPEMeasured](ChemProofs/CPEMeasured.lean) · `transfer`, `strip`, `restore`, `degree_nine`. [CPETraceRecovery](ChemProofs/CPETraceRecovery.lean) · `recover_nine` | The reduced denominator is identical for $H=d+z^2F$ and $F$. A degree-nine record determines every physical component up to exchange. |
| Result 1(b) | [CPEMeasuredPoles](ChemProofs/CPEMeasuredPoles.lean) · `cover_three`, `sort`, `exchange_iff`. [CPERepeatedPole](ChemProofs/CPERepeatedPole.lean) · `repeated_unique`. [CPEEndToEnd](ChemProofs/CPEEndToEnd.lean) · `octic_iff`, `exhaustive_three` | Three distinct positive roots of the measured $Q$ force three branch poles. A negative common zero of $Q$ and $Q'$ forces uniqueness. Otherwise any second fit must satisfy the exchange and weight tests in one of the two orientations. |
| Result 2(a) | [CPEPhysicalArcs](ChemProofs/CPEPhysicalArcs.lean) · `Admits`, `admits_iff`, `fixed_exponents`, `unique_shifts` | The exponent and conductance tests are equivalent to existence of two inequivalent physical fits for each fixed positive baseline and interval. |
| Result 2(b), Figure 3A | [CPEPairedArc](ChemProofs/CPEPairedArc.lean) · `Paired`, `paired_iff`, `paired_arc` | The two high-pole exponents of one ambiguous record lie on the certified decreasing analytic arc. Every point yields such a record. |
| Result 2(b), Figure 3B | [CPEPhysicalArcs](ChemProofs/CPEPhysicalArcs.lean) · `physical_arcs`, `half_order_attained`. [CPEPhysicalExamples](ChemProofs/CPEPhysicalExamples.lean) · `octic_attained` | The two increasing projections describe the two exponents within a circuit. Each admissible $\alpha$ has exactly one triple $(\beta,h_1,h_2)$, with all three boundary values excluded. |
| Result 3 | [CPEMeasured](ChemProofs/CPEMeasured.lean) · `pure_unique`. [CPETraceRecovery](ChemProofs/CPETraceRecovery.lean) · `count_traces`. [CPEEndToEnd](ChemProofs/CPEEndToEnd.lean) · `exhaustive`. [CPEPhysicalExamples](ChemProofs/CPEPhysicalExamples.lean) · `trace_sharp`, `continuum` | At any degree, pairwise distinct cubics give at most two realizations. The bound is attained with positive-pole sharing. Allowing identical resistive cubics gives a family indexed injectively up to equivalence by an open interval. |
| Section 6, fixed poles | [CPEWeightChange](ChemProofs/CPEWeightChange.lean) · `table_pair`, `wrong_ratio_unique`, `doubled`. [CPEEndToEnd](ChemProofs/CPEEndToEnd.lean) · `same_poles_different_counts` | Doubling the higher-pole weight at fixed normalized denominators preserves exactly the same monic reduced octic. The count falls from two to one. |
| Section 6, exact example | [CPESeven](ChemProofs/CPESeven.lean) · `Seven.residues`, `Seven.reduced`, `Seven.simple`, `seven_unique` | The residues in $F$ at $-1/3$ are $-108$ and $108$. Exact Bézout identities certify the reduced degree-seven pair and coprimality of $Q$ and $Q'$. All competing positive networks are covered. |
| Section 6, general cancellation | [CPEHiddenRoot](ChemProofs/CPEHiddenRoot.lean) · `forced_shared`, `shared_exists`. [CPECancellationRecovery](ChemProofs/CPECancellationRecovery.lean) · `match_positive`, `cancellation_iff` | With three distinct positive poles, two factored cubics, $0<m<t<n$ and the residue balance at $-t$, an inequivalent fit exists exactly when both proposed cubics pass Lemma 1. No preassigned poles of a competitor are required. |
| Section 6, continuous comparison | [CPELogSpectrum](ChemProofs/CPELogSpectrum.lean) · `independent`. [CPEContinuous](ChemProofs/CPEContinuous.lean) · `spectrum_iff`, `identify`. [CPELogistic](ChemProofs/CPELogistic.lean) · `key_iff`, `logistic_comparison` | Equality of the full principal-power spectra at $i\omega$ for all $\omega>0$ identifies the baseline, the pure CPE and total resistance at each distinct key $(a,\log(RQ))$. Distinct keys give recovery up to permutation. The normalized survival and density formulas are also checked. |

## Supporting algebra, analysis and interval certificates

| Paper | What the kernel checks | Lean sources and declarations |
| --- | --- | --- |
| Section 2, Lemma 1 | Necessary and sufficient coefficient test for a resistive cubic with prescribed real roots | [CPEDoubleCancellationImpedance](ChemProofs/CPEDoubleCancellationImpedance.lean), `PhysicalPoleTest`, `physical_pole_test_iff` |
| Section 3, Result 1(a) | Recovery from a reduced monic degree-nine representation of $F=N/Q$, with nonzero branch weights and a pure CPE, plus equality of the full records. The physical wrapper transfers the degree hypothesis from $H$ to $F$ using `strip`. | [CPECoprimeCubics](ChemProofs/CPECoprimeCubics.lean), `match_of_common_factor`; [CPECoprimeIdentification](ChemProofs/CPECoprimeIdentification.lean), `identifiable_of_observed_degree`, `identifiable` |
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

## Scope and proof dependencies

The arc statements quantify over real parameters. `Admits` allows compatible weights to be chosen. Testing a circuit whose component values are already fixed also requires the weight ray in `exchange_iff`. The sharp two-realization bound assumes pairwise distinct denominators within every candidate. In the three-positive-pole case this condition follows from the observed roots.

The proof of the continuous comparison uses a separate argument for this model. In log coordinates, clearing the finite product of denominators gives an entire identity. A term with maximal exponent among terms with unequal weights has a pole where the other factors are regular. Evaluating the identity there forces its weight difference to vanish. The remaining entire background determines the pure CPE and the series resistance. No theorem about statistical mixtures enters as an axiom. The cited papers and their wider statistical models are outside this formalization.

Exact algebra and interval certificates establish the mathematical statements. The plotting code, decimal rounding, bibliography, interpretation of physical mechanisms and empirical validation are outside the Lean proof. The independent numerical checks below reproduce and cross-check the calculations.

## Build the Lean project

```sh
lake exe cache get
lake build
lake env lean ChemProofs.lean > .lake/build/axioms.log
python3 tools/audit_axioms.py .lake/build/axioms.log
```

The [entry point](ChemProofs.lean) imports the results above and their analytic dependencies. To compile an individual target, use, for example, `lake build ChemProofs.CPEOcticDistribution` or `lake build ChemProofs.CPESharedPositiveSharp`. The [verification workflow](.github/workflows/verify.yml) builds the standalone project with the pinned versions.

The [dependency audit](tools/audit_axioms.py) checks that every project module is reachable from the entry point and that each module-level `#print axioms` is covered there. It validates the source links in this guide, reads the kernel reports for the selected declarations and fails on a missing report or any dependency outside `propext`, `Classical.choice` and `Quot.sound`. `lake build` type-checks the entire project. One paper result can use many audited declarations.

## Independently reproduce the enclosures

From the root, run `python3 tools/certify_arcs.py` with Python 3. The program encloses reals between multiples of $10^{-23}$ using directed integer rounding and integer square roots. It starts with the outer rectangle derived in Appendix B and checks the physical exclusions, strip boundaries, transversality, monotonicity, endpoint isolators, half-order bounds and closed narrow band.

| Calculation | Outer cover | Strip cover | Lower / upper strip edges |
| --- | ---: | ---: | ---: |
| Independent Python verification | 33,321 leaves | 76,306 leaves | 256 / 256 intervals |
| Certificate consumed by Lean | 2,288 leaves | 128 leaves | 26 / 23 intervals |

The independent narrow-band check uses 1,250 subintervals. The formal narrow-band proof uses 625. To regenerate the discrete input for the Lean global covers, run `python3 tools/make_cpe_octic_cover.py` and compare `CPEOcticCoverData.lean`, the `CPEOcticCoverPart*.lean` files and `CPEOcticGlobalChecks.lean` with the checked-in versions. The generator proposes the subdivisions. Lean checks their mathematical meaning.
