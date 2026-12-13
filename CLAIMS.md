# Mathematical claims and their Lean proofs

This review refers to the [revised manuscript](manuscript/manuscript.tex) pinned in [the verification guide](VERIFICATION.md#manuscript-claim-index). Each row identifies one assertion or a closely related calculation, under the hypotheses of the linked passage. The number before the dot is the first source line of that passage. Open a proof link to inspect the statement and the local intermediate equalities in its proof. Repeated claims in the abstract and conclusions point back to the same results.

The physical equivalence relation permits swapping the two resistive branches. Distinct branch denominators are required for the global bound. Distinct positive poles are required for the degree-eight allocation theorem. The general common-order comparison uses memory index T = n + 2. The continuous-frequency argument concerns the entire ideal spectrum. The discrete input-output law is expressed by polynomial actions on zero-state traces.

The review concerns the authors’ own mathematical assertions. Model definitions set the hypotheses. Attributions to other authors, physical interpretation, code execution, CSV provenance and the rendering of plots are outside the mathematical scope. Bounds on numbers printed in the paper and mathematical statements in the captions are included. Proofs of rounded values use exact witnesses.

The [audit](tools/audit_claims.py) requires the reviewed proof names at each passage, including every supporting link in a multi-part argument. The review digest protects against an unnoticed edit to this list. The Lean kernel checks the proofs. Interpretation of the prose and the choice of corresponding statements require mathematical review.

## Abstract and introduction

| Passage | Assertion under review | Lean evidence |
|---|---|---|
| [35.1](manuscript/manuscript.tex#L35) | Full record at degree nine determines the physical realization modulo exchange | [`recover_nine`](ChemProofs/CPETraceRecovery.lean#L113) |
| [35.2](manuscript/manuscript.tex#L35) | Degree eight with three distinct positive poles permits exactly one type of ambiguity | [`octic_iff`](ChemProofs/CPEEndToEnd.lean#L65) |
| [35.3](manuscript/manuscript.tex#L35) | Both projected sets are open analytic arcs | [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105), [`observed_exponents_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L88), [`inverse_projection_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L117) |
| [35.4](manuscript/manuscript.tex#L35) | At fixed higher exponent there is at most one triple of remaining exponent and conductances | [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105) |
| [35.5](manuscript/manuscript.tex#L35) | Prescribed weights must and can have the allocation ratio | [`prescribed_I`](ChemProofs/CPEExchangeDetails.lean#L76), [`prescribed_II`](ChemProofs/CPEExchangeDetails.lean#L96), [`prescribed_circuit_iff`](ChemProofs/CPEPrescribedCircuit.lean#L61) |
| [35.6](manuscript/manuscript.tex#L35) | The global maximum for distinct denominators is two | [`global_optimum`](ChemProofs/CPEGlobalOptimum.lean#L21) |
| [35.7](manuscript/manuscript.tex#L35) | A shared positive pole attains the maximum | [`figure5`](ChemProofs/CPEFigureFive.lean#L59) |
| [41.1](manuscript/manuscript.tex#L41) | One input-output law can have inequivalent physical fits | [`all_inputs_iff`](ChemProofs/CPETraceRecovery.lean#L66), [`common_witness`](ChemProofs/CPECalibratedExamples.lean#L38) |
| [41.2](manuscript/manuscript.tex#L41) | A branch pole can disappear from the reduced response | [`seven_unique`](ChemProofs/CPESeven.lean#L87), [`cancelled_factors`](ChemProofs/CPEPolynomialDetails.lean#L73) |
| [49.1](manuscript/manuscript.tex#L49) | The complete trace fixes a unique reduced rational record | [`trace_iff`](ChemProofs/CPETraceRecovery.lean#L76), [`canonical`](ChemProofs/CPECanonical.lean#L28) |
| [49.2](manuscript/manuscript.tex#L49) | The product denominator and degree-eight record can differ | [`products`](ChemProofs/CPEExchangeDetails.lean#L68), [`table_trace`](ChemProofs/CPEFigureFour.lean#L56) |
| [51.1](manuscript/manuscript.tex#L51) | The ambiguity survives relabeling and includes shared poles | [`octic_attained`](ChemProofs/CPEPhysicalExamples.lean#L16), [`trace_sharp`](ChemProofs/CPEPhysicalExamples.lean#L23) |
| [53.1](manuscript/manuscript.tex#L53) | Degree nine is unique | [`degree_nine`](ChemProofs/CPEMeasured.lean#L96) |
| [53.2](manuscript/manuscript.tex#L53) | The degree-eight alternative has a fixed root exchange | [`octic_iff`](ChemProofs/CPEEndToEnd.lean#L65) |
| [53.3](manuscript/manuscript.tex#L53) | The single-circuit test determines conductances and the necessary weight ratio | [`fixed_exponents`](ChemProofs/CPEPhysicalArcs.lean#L90), [`prescribed_circuit_iff`](ChemProofs/CPEPrescribedCircuit.lean#L61) |
| [53.4](manuscript/manuscript.tex#L53) | Two open arcs exhaust the exponent pairs | [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105), [`observed_exponents_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L88), [`inverse_projection_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L117) |
| [53.5](manuscript/manuscript.tex#L53) | Two is a sharp bound also allowing coincident poles | [`global_optimum`](ChemProofs/CPEGlobalOptimum.lean#L21) |

## 2. Discrete model and branch admissibility

| Passage | Assertion under review | Lean evidence |
|---|---|---|
| [55.1](manuscript/manuscript.tex#L55) | Physical parameters realize the specified branch topology | [`realize`](ChemProofs/CPEComponents.lean#L141) |
| [55.2](manuscript/manuscript.tex#L55) | Equivalence exchanges precisely the two resistive triples | [`equivalent_iff`](ChemProofs/CPEComponents.lean#L138), [`parts_iff`](ChemProofs/CPEComponents.lean#L106) |
| [59.1](manuscript/manuscript.tex#L59) | Zero initial register and causal output | [`voltage_init`](ChemProofs/CPESignal.lean#L30), [`output_causal`](ChemProofs/CPETraceRecovery.lean#L18) |
| [59.2](manuscript/manuscript.tex#L59) | The shifted update has the stated three lags and input term | [`update`](ChemProofs/CPESignal.lean#L33), [`cubic`](ChemProofs/CPESignal.lean#L76) |
| [59.3](manuscript/manuscript.tex#L59) | The terminal voltage adds the direct term and three branch voltages | [`terminal`](ChemProofs/CPETraceRecovery.lean#L25) |
| [67.1](manuscript/manuscript.tex#L67) | The cleared shift law gives the branch rational transfer | [`branch_law`](ChemProofs/CPESignal.lean#L85) |
| [67.2](manuscript/manuscript.tex#L67) | The impulse detects polynomial equality and the causal equation admits cancellation | [`faithful`](ChemProofs/CPESignal.lean#L104), [`cancel_den`](ChemProofs/CPESignal.lean#L132) |
| [67.3](manuscript/manuscript.tex#L67) | The measured transfer is the baseline plus the three fractions | [`Network.transfer`](ChemProofs/CPEMeasured.lean#L47) |
| [67.4](manuscript/manuscript.tex#L67) | Equality of records is detected by the impulse | [`impulse_iff`](ChemProofs/CPETraceRecovery.lean#L57) |
| [77.1](manuscript/manuscript.tex#L77) | Equality of rational impedances, equality of outputs for all causal inputs and equality of complete impulse responses are equivalent | [`record_equivalence`](ChemProofs/CPECanonical.lean#L43), [`all_inputs_iff`](ChemProofs/CPETraceRecovery.lean#L66), [`impulse_iff`](ChemProofs/CPETraceRecovery.lean#L57) |
| [77.2](manuscript/manuscript.tex#L77) | The inverse formulas recover the CPE coefficient and resistance | [`recover_Q`](ChemProofs/CPEComponents.lean#L49), [`recover_R`](ChemProofs/CPEComponents.lean#L54) |
| [77.3](manuscript/manuscript.tex#L77) | The component recovery is injective on either branch type | [`leg_injective`](ChemProofs/CPEComponents.lean#L67), [`pure_injective`](ChemProofs/CPEComponents.lean#L64) |
| [77.4](manuscript/manuscript.tex#L77) | The impulse response determines a unique reduced fraction with monic denominator | [`canonical`](ChemProofs/CPECanonical.lean#L28) |
| [79.1](manuscript/manuscript.tex#L79) | The baseline is the value at zero and the limit at infinity | [`at_zero`](ChemProofs/CPENyquistLaw.lean#L103), [`infinity`](ChemProofs/CPENyquistLaw.lean#L107) |
| [79.2](manuscript/manuscript.tex#L79) | The product denominator is nonzero at zero | [`bottom_zero`](ChemProofs/CPEMeasured.lean#L30) |
| [79.3](manuscript/manuscript.tex#L79) | Removing and restoring the baseline and squared shift preserves the reduced denominator | [`strip`](ChemProofs/CPEMeasured.lean#L56), [`restore`](ChemProofs/CPEMeasured.lean#L78) |
| [79.4](manuscript/manuscript.tex#L79) | The positive-axis quotient increases strictly | [`increasing_quotient`](ChemProofs/CPEBranchLaws.lean#L17) |
| [79.5](manuscript/manuscript.tex#L79) | There is exactly one positive root and it is simple | [`positive_simple`](ChemProofs/CPEBranchLaws.lean#L37) |
| [79.6](manuscript/manuscript.tex#L79) | The pure discriminant is positive and excludes negative zeros | [`pure_discriminant`](ChemProofs/CPEBranchLaws.lean#L54), [`pure_negative`](ChemProofs/CPECancellationAmbiguity.lean#L73) |
| [79.7](manuscript/manuscript.tex#L79) | The other two pure roots are distinct nonreal conjugates | [`pure_pair`](ChemProofs/CPEComplexRecovery.lean#L52) |
| [81.1](manuscript/manuscript.tex#L81) | The lag recurrence gives positive coefficients | [`lag_pos`](ChemProofs/CommonOrderCPE.lean#L28) |
| [81.2](manuscript/manuscript.tex#L81) | The recurrence gives the cleared branch equation for arbitrary T at least two | [`base_action`](ChemProofs/CPEFiniteMemory.lean#L17), [`memory_equation`](ChemProofs/CPEFiniteMemory.lean#L32) |
| [81.3](manuscript/manuscript.tex#L81) | The transformed branches sum to the stated transfer function | [`summed_record`](ChemProofs/CPEFiniteMemory.lean#L56) |
| [81.4](manuscript/manuscript.tex#L81) | The recursive polynomial equals the displayed finite sum for all memory indices | [`base_sum`](ChemProofs/CPEPolynomialDetails.lean#L17) |
| [81.5](manuscript/manuscript.tex#L81) | The branch constant coefficient is nonzero | [`branch_zero`](ChemProofs/CommonOrderCPE.lean#L58) |
| [81.6](manuscript/manuscript.tex#L81) | The physical three-branch common-order model specializes the general record at index two | [`uniform_record`](ChemProofs/CPECommonWeights.lean#L103) |
| [86.1](manuscript/manuscript.tex#L86) | The constant and linear coefficients are the final two negative lags | [`base_zero`](ChemProofs/CommonOrderCPE.lean#L45), [`base_slope`](ChemProofs/CommonOrderCPE.lean#L48), [`delay_zero`](ChemProofs/CommonOrderCPE.lean#L52), [`delay_slope`](ChemProofs/CommonOrderCPE.lean#L53) |
| [86.2](manuscript/manuscript.tex#L86) | The first two nonconstant terms of the full impedance have the stated coefficients | [`record_jet`](ChemProofs/CPECommonJet.lean#L64) |
| [86.3](manuscript/manuscript.tex#L86) | Their negative ratio recovers the order via the lag recurrence | [`ratio`](ChemProofs/CPECommonJet.lean#L82), [`CommonOrderCPE.recover_order`](ChemProofs/CPECommonJet.lean#L100) |
| [91.1](manuscript/manuscript.tex#L91) | The normalized variable turns each branch into a simple fraction | [`common_variable`](ChemProofs/CPEPolynomialDetails.lean#L32) |
| [91.2](manuscript/manuscript.tex#L91) | The aggregate weight at each shift is determined by the record | [`evaluate_weight`](ChemProofs/CPECommonWeights.lean#L48), [`CommonOrderCPE.identifiable`](ChemProofs/CPECommonWeights.lean#L77), [`uniform_identifiable`](ChemProofs/CPECommonWeights.lean#L109) |
| [91.3](manuscript/manuscript.tex#L91) | Unequal orders cannot share that normalized variable even after adding constants | [`no_common_variable`](ChemProofs/CPERecordFactors.lean#L20) |
| [93.1](manuscript/manuscript.tex#L93) | The coefficient tests are necessary and sufficient for a resistive branch | [`physical_pole_test_iff`](ChemProofs/CPEDoubleCancellationImpedance.lean#L39) |
| [93.2](manuscript/manuscript.tex#L93) | At arbitrary positive weight the exponent and shift are fixed, including repeated roots | [`cubic_leg_iff`](ChemProofs/CPEBranchLaws.lean#L85) |
| [101.1](manuscript/manuscript.tex#L101) | The product expands to the three stated coefficients | [`read_factors`](ChemProofs/CPEBranchLaws.lean#L69), [`polynomial_form`](ChemProofs/CPEPoleGeometry.lean#L42) |
| [101.2](manuscript/manuscript.tex#L101) | The exponent follows from the last two coefficients | [`Branch.recover_order`](ChemProofs/CPEBranchLaws.lean#L64) |

## 3. Recovery and negative-root exchange

| Passage | Assertion under review | Lean evidence |
|---|---|---|
| [109.1](manuscript/manuscript.tex#L109) | Every degree-nine physical record has exactly one class | [`degree_nine`](ChemProofs/CPEMeasured.lean#L96), [`recover_nine`](ChemProofs/CPETraceRecovery.lean#L113) |
| [117.1](manuscript/manuscript.tex#L117) | The baseline and squared shift can be removed | [`strip`](ChemProofs/CPEMeasured.lean#L56), [`infinity`](ChemProofs/CPENyquistLaw.lean#L107) |
| [117.2](manuscript/manuscript.tex#L117) | Coprime cubics give a reduced fraction | [`reduced_of_coprime`](ChemProofs/CPECoprimeIdentification.lean#L35) |
| [117.3](manuscript/manuscript.tex#L117) | The reduced denominator divides every common denominator | [`reduced_divides_common`](ChemProofs/CPERecordFactors.lean#L48) |
| [117.4](manuscript/manuscript.tex#L117) | Shared factors yield a common denominator of smaller degree | [`smaller_common`](ChemProofs/CPERecordFactors.lean#L66) |
| [117.5](manuscript/manuscript.tex#L117) | All degree-nine fits have the same product and numerator | [`identifiable_of_observed_degree`](ChemProofs/CPECoprimeIdentification.lean#L131), [`unique_pair`](ChemProofs/CPECanonical.lean#L14) |
| [120.1](manuscript/manuscript.tex#L120) | A common factor of degree at least two fixes the weighted branch by divisibility | [`match_of_common_factor`](ChemProofs/CPECoprimeCubics.lean#L29) |
| [120.2](manuscript/manuscript.tex#L120) | Monicity separates weights from denominator equality | [`eq_of_weighted_denominator`](ChemProofs/CPERecovery.lean#L181) |
| [126.1](manuscript/manuscript.tex#L126) | The pure cubic contains an irreducible real quadratic | [`pure_quadratic_factor`](ChemProofs/CPEPureIdentification.lean#L138) |
| [126.2](manuscript/manuscript.tex#L126) | The remaining split has a common factor of degree at least two, with multiplicities | [`cubic_overlap`](ChemProofs/CPECoprimeCubics.lean#L67) |
| [126.3](manuscript/manuscript.tex#L126) | Matching and subtraction identify all branches | [`CoprimeCubics.identifiable`](ChemProofs/CPECoprimeIdentification.lean#L97) |
| [126.4](manuscript/manuscript.tex#L126) | The coefficients recover order and shift | [`Branch.recover_order`](ChemProofs/CPEBranchLaws.lean#L64) |
| [129.1](manuscript/manuscript.tex#L129) | The reciprocal roots give a point in the specified interval on the rational curve | [`point_of_poles`](ChemProofs/CPEDoubleCancellationCurve.lean#L22), [`quotient_formula`](ChemProofs/CPEReciprocalCalculus.lean#L28) |
| [129.2](manuscript/manuscript.tex#L129) | The curve is strictly convex | [`strict_convexity`](ChemProofs/CPEReciprocalCalculus.lean#L70) |
| [129.3](manuscript/manuscript.tex#L129) | The three crossed cubics cannot all occur | [`excludes_crossed_with_common_pair`](ChemProofs/CPESharpCancellationCount.lean#L140) |
| [138.1](manuscript/manuscript.tex#L138) | The reciprocal coordinates equal the coefficient ratios | [`coordinate_of_compatible`](ChemProofs/CPESharpCancellationCount.lean#L52), [`reciprocal_pole_equation`](ChemProofs/CPESharpCancellationCount.lean#L84) |
| [138.2](manuscript/manuscript.tex#L138) | The partial fractions yield the printed derivatives and positive curvature | [`derivative_curve`](ChemProofs/CPEReciprocalCalculus.lean#L45), [`curvature`](ChemProofs/CPEReciprocalCalculus.lean#L52) |
| [144.1](manuscript/manuscript.tex#L144) | Moving one negative pole gives the positive secant | [`moving_negative`](ChemProofs/CPESecantIdentities.lean#L16) |
| [144.2](manuscript/manuscript.tex#L144) | Moving the positive pole gives the negative secant | [`moving_positive`](ChemProofs/CPESecantIdentities.lean#L30) |
| [144.3](manuscript/manuscript.tex#L144) | Strict convexity orders those adjacent secants oppositely | [`adjacent_secants`](ChemProofs/CPEReciprocalCalculus.lean#L96) |
| [151.1](manuscript/manuscript.tex#L151) | There are at most two classes of fits | [`exhaustive_three`](ChemProofs/CPEEndToEnd.lean#L54) |
| [151.2](manuscript/manuscript.tex#L151) | A repeated negative pole forces uniqueness | [`Network.repeated_unique`](ChemProofs/CPERepeatedPole.lean#L77) |
| [151.3](manuscript/manuscript.tex#L151) | The exchange is necessary and sufficient and has a positive example | [`octic_iff`](ChemProofs/CPEEndToEnd.lean#L65), [`octic_attained`](ChemProofs/CPEPhysicalExamples.lean#L16), [`prescribed_circuit_iff`](ChemProofs/CPEPrescribedCircuit.lean#L61) |
| [156.1](manuscript/manuscript.tex#L156) | The observed monic octic is a least common denominator | [`octic_least_common`](ChemProofs/CPERecordFactors.lean#L86) |
| [156.2](manuscript/manuscript.tex#L156) | The lost factor is shared by the resistive cubics, which split over the reals | [`octic_to_quintic`](ChemProofs/CPEOcticReduction.lean#L136) |
| [156.3](manuscript/manuscript.tex#L156) | Exactly one monic irreducible quadratic remains and the other six factors are real | [`unique_quadratic`](ChemProofs/CPERecordFactors.lean#L99), [`octic_to_quintic`](ChemProofs/CPEOcticReduction.lean#L136) |
| [156.4](manuscript/manuscript.tex#L156) | Both nonreal roots satisfy the regularized evaluation formula | [`pure_pair`](ChemProofs/CPEComplexRecovery.lean#L52), [`octic_either_zero`](ChemProofs/CPEQuantifiedPoles.lean#L56) |
| [156.5](manuscript/manuscript.tex#L156) | The value fixes weight and pole and identifies the pure branch | [`one_incident`](ChemProofs/CPEComplexRecovery.lean#L33), [`nonreal_match_of_distinct_denominators`](ChemProofs/CPEGlobalComplex.lean#L175) |
| [160.1](manuscript/manuscript.tex#L160) | Subtraction leaves five denominator factors | [`quintic_degree`](ChemProofs/CPEOcticReduction.lean#L44) |
| [160.2](manuscript/manuscript.tex#L160) | The numerator has degree two and leading coefficient equal to the weight sum | [`numerator_degree`](ChemProofs/CPEAuxiliaryClaims.lean#L20) |
| [160.3](manuscript/manuscript.tex#L160) | Evaluation at the two positive poles recovers both weights | [`eval_quadratic`](ChemProofs/CPEOcticReduction.lean#L46), [`observable_weights`](ChemProofs/CPEOcticCount.lean#L12) |
| [160.4](manuscript/manuscript.tex#L160) | Two values and the leading coefficient suffice for interpolation | [`leading_and_values`](ChemProofs/CPEExchangeDetails.lean#L18) |
| [160.5](manuscript/manuscript.tex#L160) | Each proposed cubic must pass the branch tests | [`cubic_leg_iff`](ChemProofs/CPEBranchLaws.lean#L85) |
| [170.1](manuscript/manuscript.tex#L170) | The two possible assignments are exactly the four triples in Table 1 | [`only_pair`](ChemProofs/CPEOcticOnlyPair.lean#L115), [`exchange_iff`](ChemProofs/CPEMeasuredPoles.lean#L96), [`octic_iff`](ChemProofs/CPEEndToEnd.lean#L65) |
| [176.1](manuscript/manuscript.tex#L176) | The shared root changes from the first to the second allocation | [`products`](ChemProofs/CPEExchangeDetails.lean#L68), [`only_pair`](ChemProofs/CPEOcticOnlyPair.lean#L115) |
| [176.2](manuscript/manuscript.tex#L176) | The resistive responses agree at the prescribed weights | [`full_exchange_iff`](ChemProofs/CPEOcticOnlyPair.lean#L167) |
| [176.3](manuscript/manuscript.tex#L176) | All five poles survive and are simple | [`signs`](ChemProofs/CPEExchangeDetails.lean#L32), [`generated_simple`](ChemProofs/CPERepeatedPole.lean#L69) |
| [181.1](manuscript/manuscript.tex#L181) | Each recovered weight decreases in its omitted magnitude | [`omitted_monotone`](ChemProofs/CPEExchangeDetails.lean#L25) |
| [181.2](manuscript/manuscript.tex#L181) | The fixed weight sum orders the two omissions oppositely | [`opposite_omissions`](ChemProofs/CPEAllocationSteps.lean#L20) |
| [181.3](manuscript/manuscript.tex#L181) | Equal omissions contradict coprimality of the reduced quintic numerator and denominator | [`octic_to_quintic`](ChemProofs/CPEOcticReduction.lean#L136), [`Layout.distinct_extras`](ChemProofs/CPEOcticReduction.lean#L49) |
| [181.4](manuscript/manuscript.tex#L181) | Three reverse-ordered omissions use the middle slot twice in one solution, so at most two fit | [`middle_omission`](ChemProofs/CPEAllocationSteps.lean#L39), [`Octic.at_most_two`](ChemProofs/CPEOcticCount.lean#L54), [`possible_pairs`](ChemProofs/CPEOcticCount.lean#L125) |
| [184.1](manuscript/manuscript.tex#L184) | A direct swap is impossible | [`excludes_crossed_factors`](ChemProofs/CPESharpCancellationCount.lean#L163) |
| [184.2](manuscript/manuscript.tex#L184) | A repeated magnitude therefore implies uniqueness | [`Octic.repeated_unique`](ChemProofs/CPEOcticCount.lean#L72), [`Network.repeated_unique`](ChemProofs/CPERepeatedPole.lean#L77) |
| [184.3](manuscript/manuscript.tex#L184) | In the surviving case the two omission sets overlap at their smallest magnitude | [`only_pair`](ChemProofs/CPEOcticOnlyPair.lean#L115) |
| [186.1](manuscript/manuscript.tex#L186) | The reversed order implies the incompatible reciprocal-root bound | [`reversed_bound`](ChemProofs/CPESecantIdentities.lean#L76) |
| [186.2](manuscript/manuscript.tex#L186) | The middle equality and the two strict upper comparisons are incompatible with the lower bound | [`reversed_comparison`](ChemProofs/CPEAllocationSteps.lean#L45), [`no_other_layout`](ChemProofs/CPEOcticOnlyPair.lean#L66) |
| [192.1](manuscript/manuscript.tex#L192) | Each denominator product has the stated redundant factor | [`products`](ChemProofs/CPEExchangeDetails.lean#L68) |
| [192.2](manuscript/manuscript.tex#L192) | Clearing the common denominator yields the two displayed numerators | [`eval_quadratic`](ChemProofs/CPEOcticReduction.lean#L46), [`full_exchange_iff`](ChemProofs/CPEOcticOnlyPair.lean#L167) |
| [199.1](manuscript/manuscript.tex#L199) | Agreement reduces to two evaluations and the weight sum | [`leading_and_values`](ChemProofs/CPEExchangeDetails.lean#L18), [`observable_weights`](ChemProofs/CPEOcticCount.lean#L12) |
| [199.2](manuscript/manuscript.tex#L199) | The full set of positive weights is the stated ray | [`weight_ray_iff`](ChemProofs/CPEOcticOnlyPair.lean#L132), [`full_exchange_iff`](ChemProofs/CPEOcticOnlyPair.lean#L167) |
| [199.3](manuscript/manuscript.tex#L199) | Given the original circuit, the required ratio characterizes ambiguity | [`prescribed_circuit_iff`](ChemProofs/CPEPrescribedCircuit.lean#L61) |
| [199.4](manuscript/manuscript.tex#L199) | Every entry on the specified positive weight ray is strictly positive | [`positive_ray_entries`](ChemProofs/CPEAllocationSteps.lean#L51) |
| [206.1](manuscript/manuscript.tex#L206) | The common numerator has the five strict signs | [`signs`](ChemProofs/CPEExchangeDetails.lean#L32) |
| [206.2](manuscript/manuscript.tex#L206) | The two denominator products differ as stated | [`products`](ChemProofs/CPEExchangeDetails.lean#L68) |
| [206.3](manuscript/manuscript.tex#L206) | The half-order conductance lies within the printed bounds | [`enclose`](ChemProofs/CPEHalfPrecision.lean#L91), [`half_order_unique`](ChemProofs/CPEOcticDistribution.lean#L45) |
| [206.4](manuscript/manuscript.tex#L206) | The pure coefficients and both evaluations at one half have the asserted values and signs | [`separation`](ChemProofs/CPECalibratedExamples.lean#L14) |
| [214.1](manuscript/manuscript.tex#L214) | The three positive poles straddle one half as stated | [`separation`](ChemProofs/CPECalibratedExamples.lean#L14) |
| [214.2](manuscript/manuscript.tex#L214) | The completion gives two inequivalent physical fits of degree eight | [`table_trace`](ChemProofs/CPEFigureFour.lean#L56), [`octic_attained`](ChemProofs/CPEPhysicalExamples.lean#L16) |

## 4. Conductances and exponent arcs

| Passage | Assertion under review | Lean evidence |
|---|---|---|
| [217.1](manuscript/manuscript.tex#L217) | The higher and lower labels can be assigned by sorting | [`sort`](ChemProofs/CPEMeasuredPoles.lean#L78) |
| [217.2](manuscript/manuscript.tex#L217) | Admissibility is equivalent to realizability with some positive weights | [`necessary`](ChemProofs/CPEPhysicalArcs.lean#L34), [`sufficient`](ChemProofs/CPEPhysicalArcs.lean#L47) |
| [222.1](manuscript/manuscript.tex#L222) | The radical formulas supply the positive and extra roots with the prescribed product and difference | [`Own.roots`](ChemProofs/CPEOwnExponents.lean#L26), [`Own.coefficients`](ChemProofs/CPEOwnExponents.lean#L39) |
| [222.2](manuscript/manuscript.tex#L222) | The reconstructed shift agrees with the branch shift | [`recovers_shift`](ChemProofs/CPEOwnExponents.lean#L61) |
| [230.1](manuscript/manuscript.tex#L230) | The two strict order cases correspond to exactly the proposed denominator tests | [`denominators_iff`](ChemProofs/CPEOcticRealization.lean#L120) |
| [230.2](manuscript/manuscript.tex#L230) | Physical records yield the test and passing data realize the record | [`from_record`](ChemProofs/CPEOwnExponents.lean#L354), [`to_record`](ChemProofs/CPEOwnExponents.lean#L391) |
| [238.1](manuscript/manuscript.tex#L238) | Existence is equivalent to a passing shared magnitude | [`admits_iff`](ChemProofs/CPEPhysicalArcs.lean#L86), [`fixed_exponents`](ChemProofs/CPEPhysicalArcs.lean#L90) |
| [238.2](manuscript/manuscript.tex#L238) | The shared magnitude is unique | [`pass_unique`](ChemProofs/CPEOwnExponents.lean#L266) |
| [238.3](manuscript/manuscript.tex#L238) | The ordered conductance pair is unique | [`unique_shifts`](ChemProofs/CPEPhysicalArcs.lean#L99) |
| [243.1](manuscript/manuscript.tex#L243) | The constant, linear and quadratic coefficients impose the displayed identities | [`Own.coefficients`](ChemProofs/CPEOwnExponents.lean#L39), [`read_factors`](ChemProofs/CPEBranchLaws.lean#L69) |
| [243.2](manuscript/manuscript.tex#L243) | The identities determine the radical roots and the shift | [`Own.recover`](ChemProofs/CPEOwnExponents.lean#L48), [`recovers_shift`](ChemProofs/CPEOwnExponents.lean#L61) |
| [252.1](manuscript/manuscript.tex#L252) | The abscissa increases with exponent. The four abscissae and the two secant slopes have their stated strict order | [`coordinate_of_compatible`](ChemProofs/CPESharpCancellationCount.lean#L52), [`coordinate_increases`](ChemProofs/CPEAllocationSteps.lean#L63), [`moving_negative`](ChemProofs/CPESecantIdentities.lean#L16), [`allocation_secants`](ChemProofs/CPEAllocationSteps.lean#L72) |
| [252.2](manuscript/manuscript.tex#L252) | The four exponents have the strict order V, U, A, B | [`exponent_order`](ChemProofs/CPEOcticOnlyPair.lean#L90) |
| [252.3](manuscript/manuscript.tex#L252) | Equality of the two circuit exponents is excluded | [`diagonal`](ChemProofs/CPEOwnExponents.lean#L87) |
| [256.1](manuscript/manuscript.tex#L256) | There is at most one filtered competing exponent | [`candidate_unique`](ChemProofs/CPEOwnExponents.lean#L233) |
| [256.2](manuscript/manuscript.tex#L256) | That exponent fixes the common magnitude and both shifts | [`Own.coordinates`](ChemProofs/CPEOwnExponents.lean#L95), [`conductances_unique`](ChemProofs/CPEOwnExponents.lean#L279) |
| [258.1](manuscript/manuscript.tex#L258) | The two weight entries admit a positive scale exactly at the stated ratio | [`ratio_iff`](ChemProofs/CPEExchangeDetails.lean#L50), [`prescribed_I`](ChemProofs/CPEExchangeDetails.lean#L76), [`prescribed_II`](ChemProofs/CPEExchangeDetails.lean#L96) |
| [258.2](manuscript/manuscript.tex#L258) | The ratio test applies directly to a given physical circuit | [`prescribed_circuit_iff`](ChemProofs/CPEPrescribedCircuit.lean#L61) |
| [258.3](manuscript/manuscript.tex#L258) | The pure denominator at the lower pole tends to its positive cubic term | [`small_pure_order`](ChemProofs/CPEBranchLaws.lean#L102) |
| [258.4](manuscript/manuscript.tex#L258) | A pure pole below both resistive poles can be chosen | [`pure_below`](ChemProofs/CPEOwnRealization.lean#L12) |
| [258.5](manuscript/manuscript.tex#L258) | Every passing candidate yields two positive realizations of a degree-eight record | [`realize_conductances`](ChemProofs/CPEOwnRealization.lean#L35), [`sufficient`](ChemProofs/CPEPhysicalArcs.lean#L47) |
| [261.1](manuscript/manuscript.tex#L261) | The higher exponents across realizations form one decreasing analytic arc | [`paired_arc`](ChemProofs/CPEPairedArc.lean#L112) |
| [261.2](manuscript/manuscript.tex#L261) | Within a circuit the two increasing analytic arcs have disjoint open projections | [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105), [`exponents_increase`](ChemProofs/CPEOcticPhysicalArc.lean#L270), [`physical_slopes`](ChemProofs/CPEArcSlopes.lean#L73), [`observed_exponents_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L88), [`inverse_projection_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L117) |
| [261.3](manuscript/manuscript.tex#L261) | The triple exists uniquely on the union and nowhere else | [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105) |
| [266.1](manuscript/manuscript.tex#L266) | The fourth branch condition reduces to the displayed residual | [`Pencil.forward`](ChemProofs/CPEOcticParameters.lean#L119), [`equations`](ChemProofs/CPEOcticStable.lean#L60) |
| [266.2](manuscript/manuscript.tex#L266) | The residual and feasibility conditions recover the full denominator allocation | [`residual_iff_denominators`](ChemProofs/CPEOcticRealization.lean#L175) |
| [271.1](manuscript/manuscript.tex#L271) | All physical zeros are on the stated graph | [`physical_distribution`](ChemProofs/CPEOcticDistribution.lean#L19) |
| [271.2](manuscript/manuscript.tex#L271) | The graph and both lower exponents have the stated derivative signs | [`graph_signs`](ChemProofs/CPEArcSlopes.lean#L27) |
| [271.3](manuscript/manuscript.tex#L271) | The two projections have the stated domains and assigned shared roots | [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105), [`Own.coordinates`](ChemProofs/CPEOwnExponents.lean#L95), [`from_record`](ChemProofs/CPEOwnExponents.lean#L354) |
| [278.1](manuscript/manuscript.tex#L278) | The first projected derivative is positive | [`arc_slopes`](ChemProofs/CPEArcSlopes.lean#L59) |
| [278.2](manuscript/manuscript.tex#L278) | The second is the positive quotient of two negative derivatives | [`arc_slopes`](ChemProofs/CPEArcSlopes.lean#L59), [`physical_slopes`](ChemProofs/CPEArcSlopes.lean#L73) |
| [284.1](manuscript/manuscript.tex#L284) | The reconstructed exponents are analytic on the physical interval | [`observed_exponents_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L88) |
| [284.2](manuscript/manuscript.tex#L284) | The inverse is well defined on the second projection and gives an analytic graph | [`inverseX_apply`](ChemProofs/CPEOcticPhysicalArc.lean#L107), [`inverse_projection_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L117) |
| [284.3](manuscript/manuscript.tex#L284) | The denominators and radicands in the reconstruction are positive throughout the closed strip | [`strip_inputs`](ChemProofs/CPEAllocationSteps.lean#L114), [`equations`](ChemProofs/CPEOcticStable.lean#L60), [`strip_formulas`](ChemProofs/CPEStripIdentities.lean#L19) |
| [286.1](manuscript/manuscript.tex#L286) | On the left the two higher exponents agree and the two smaller negative magnitudes coincide | [`endpoints`](ChemProofs/CPEOcticPhysicalArc.lean#L155), [`left_section`](ChemProofs/CPEOcticSectionChecks.lean#L12) |
| [286.2](manuscript/manuscript.tex#L286) | The two left limiting points are distinct with the stated bounds on their ordinates | [`arc_limits`](ChemProofs/CPEArcLimits.lean#L64), [`left_section`](ChemProofs/CPEOcticSectionChecks.lean#L12) |
| [286.3](manuscript/manuscript.tex#L286) | On the right the two degeneracies and exponent identities hold simultaneously | [`right_degeneracy`](ChemProofs/CPEOwnRightBoundary.lean#L40) |
| [286.4](manuscript/manuscript.tex#L286) | The two right limiting points have their coordinates interchanged | [`arc_limits`](ChemProofs/CPEArcLimits.lean#L64) |
| [286.5](manuscript/manuscript.tex#L286) | The three threshold enclosures are strict | [`endpoints`](ChemProofs/CPEOcticPhysicalArc.lean#L155), [`isolated_cubic`](ChemProofs/CPEOwnEndpointBounds.lean#L29), [`isolated_right_pair`](ChemProofs/CPEOwnEndpointBounds.lean#L106) |
| [291.1](manuscript/manuscript.tex#L291) | The boundary and all exterior exponents are excluded | [`physical_iff`](ChemProofs/CPEOcticPhysicalArc.lean#L182), [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105) |
| [291.2](manuscript/manuscript.tex#L291) | Each interior exponent fixes the lower exponent and ordered pair | [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105), [`unique_shifts`](ChemProofs/CPEPhysicalArcs.lean#L99) |
| [294.1](manuscript/manuscript.tex#L294) | Panel A and panel B use the two specified projections and omit the endpoints | [`paired_arc`](ChemProofs/CPEPairedArc.lean#L112), [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105), [`arc_limits`](ChemProofs/CPEArcLimits.lean#L64) |
| [294.2](manuscript/manuscript.tex#L294) | The marked half-order coordinates agree with the table | [`table`](ChemProofs/CPETableRounding.lean#L78) |
| [296.1](manuscript/manuscript.tex#L296) | The lower exponent and both shifts satisfy the stated enclosures at the unique half-order section | [`half_order_unique`](ChemProofs/CPEOcticDistribution.lean#L45), [`half_order_attained`](ChemProofs/CPEPhysicalArcs.lean#L118) |
| [296.2](manuscript/manuscript.tex#L296) | The shared magnitude and the rounded coordinates for the two circuits are certified | [`enclose`](ChemProofs/CPEHalfPrecision.lean#L91), [`table`](ChemProofs/CPETableRounding.lean#L78) |
| [296.3](manuscript/manuscript.tex#L296) | At every angular frequency the unrounded impedances agree | [`all_frequencies`](ChemProofs/CPEFigureFour.lean#L14) |
| [298.1](manuscript/manuscript.tex#L298) | Table 2 uses physical components at unit sampling step and the common pure element | [`components`](ChemProofs/CPETableRounding.lean#L106), [`table_trace`](ChemProofs/CPEFigureFour.lean#L56) |
| [298.2](manuscript/manuscript.tex#L298) | The four rows and all five rounded columns per row follow from one exact witness | [`table`](ChemProofs/CPETableRounding.lean#L78), [`common_witness`](ChemProofs/CPECalibratedExamples.lean#L38) |
| [306.1](manuscript/manuscript.tex#L306) | The DC denominator is positive for every admissible branch | [`dc`](ChemProofs/CPENyquistLaw.lean#L41) |
| [306.2](manuscript/manuscript.tex#L306) | The one-step delay contributes minus one at the half-turn | [`one_step_delay`](ChemProofs/CPEAuxiliaryClaims.lean#L73), [`points`](ChemProofs/CPENyquistLaw.lean#L22) |
| [306.3](manuscript/manuscript.tex#L306) | All three denominators of each circuit are negative there | [`negative_at_pi`](ChemProofs/CPEAuxiliaryClaims.lean#L81) |
| [306.4](manuscript/manuscript.tex#L306) | Both terminal endpoint values have the printed rounding and the value at minus one is below baseline | [`figure4`](ChemProofs/CPEFigureFour.lean#L30) |
| [306.5](manuscript/manuscript.tex#L306) | The infinite-modulus limit equals the baseline | [`infinity`](ChemProofs/CPENyquistLaw.lean#L107) |
| [306.6](manuscript/manuscript.tex#L306) | The complex response and higher-pole change at the quarter-turn have the printed rounding | [`points`](ChemProofs/CPENyquistLaw.lean#L22), [`at_i`](ChemProofs/CPENyquistLaw.lean#L98), [`figure4`](ChemProofs/CPEFigureFour.lean#L30) |
| [306.7](manuscript/manuscript.tex#L306) | The lower-pole change is exactly opposite | [`all_frequencies`](ChemProofs/CPEFigureFour.lean#L14) |
| [308.1](manuscript/manuscript.tex#L308) | The response is regular on the full unit circle | [`circle`](ChemProofs/CPENyquistLaw.lean#L25), [`Nyquist.regular`](ChemProofs/CPENyquistLaw.lean#L68), [`all_frequencies`](ChemProofs/CPEFigureFour.lean#L14) |
| [308.2](manuscript/manuscript.tex#L308) | The two exact traces coincide and the two branch changes sum to zero | [`all_frequencies`](ChemProofs/CPEFigureFour.lean#L14), [`figure4`](ChemProofs/CPEFigureFour.lean#L30) |

## 5. Global bound and attainment

| Passage | Assertion under review | Lean evidence |
|---|---|---|
| [314.1](manuscript/manuscript.tex#L314) | Any three realizations with distinct denominators within each circuit include two equivalent ones, without a degree restriction | [`count_traces`](ChemProofs/CPETraceRecovery.lean#L117), [`global_optimum`](ChemProofs/CPEGlobalOptimum.lean#L21) |
| [314.2](manuscript/manuscript.tex#L314) | The baseline and pure element are fixed | [`pure_unique`](ChemProofs/CPEMeasured.lean#L112) |
| [314.3](manuscript/manuscript.tex#L314) | The upper bound is attained with a coincident positive pole | [`trace_sharp`](ChemProofs/CPEPhysicalExamples.lean#L23), [`attained_shared`](ChemProofs/CPEMeasured.lean#L129) |
| [321.1](manuscript/manuscript.tex#L321) | The quadratic cofactor has the stated coefficients and both are positive | [`factor_poly`](ChemProofs/CPEPureIdentification.lean#L55), [`Row.coefficients`](ChemProofs/CPEGlobalComplex.lean#L17), [`key_pos`](ChemProofs/CPEGlobalComplex.lean#L24) |
| [321.2](manuscript/manuscript.tex#L321) | The terminal residue is the printed sum over incident branches | [`PoleLimits.positive_residue`](ChemProofs/CPEPoleLimits.lean#L62) |
| [321.3](manuscript/manuscript.tex#L321) | The positive pole remains simple and visible under sharing | [`positive_pole_sum`](ChemProofs/CPESharedPositive.lean#L60), [`PoleLimits.positive_residue`](ChemProofs/CPEPoleLimits.lean#L62) |
| [329.1](manuscript/manuscript.tex#L329) | The incident exponent satisfies the cubic with the printed sign at one and positive leading coefficient | [`incidence_cubic`](ChemProofs/CPEComplexRecovery.lean#L13) |
| [329.2](manuscript/manuscript.tex#L329) | The polynomial has at most two distinct interval roots before feasibility tests | [`incidence_root_bound`](ChemProofs/CPEQuantifiedPoles.lean#L17) |
| [329.3](manuscript/manuscript.tex#L329) | Each compatible exponent fixes its positive root and at most two such roots arise | [`incidence_cubic`](ChemProofs/CPEComplexRecovery.lean#L13), [`at_most_two_roots`](ChemProofs/CPEGlobalComplex.lean#L36) |
| [329.4](manuscript/manuscript.tex#L329) | A fixed pole and quadratic fix the cubic, the exponent and the shift | [`shape_of_root_and_key`](ChemProofs/CPEExactInequalities.lean#L20), [`Branch.recover_order`](ChemProofs/CPEBranchLaws.lean#L64) |
| [329.5](manuscript/manuscript.tex#L329) | Distinct incident exponents for the same quadratic have distinct positive poles | [`distinct_exponents_distinct_poles`](ChemProofs/CPEExactInequalities.lean#L32) |
| [332.1](manuscript/manuscript.tex#L332) | Vanishing at the upper zero is exactly incidence with the quadratic | [`complex_key`](ChemProofs/CPEPureIdentification.lean#L62) |
| [332.2](manuscript/manuscript.tex#L332) | The regularized response has the stated value and strictly negative imaginary part | [`nonreal_residue`](ChemProofs/CPEPoleLimits.lean#L122) |
| [337.1](manuscript/manuscript.tex#L337) | The two complex directions have nonreal ratio | [`nonreal_ratio`](ChemProofs/CPEComplexRecovery.lean#L44) |
| [337.2](manuscript/manuscript.tex#L337) | The common record fixes incident weights including absence and the corresponding branches | [`nonreal_residue`](ChemProofs/CPEPoleLimits.lean#L122), [`nonreal_match_of_distinct_denominators`](ChemProofs/CPEGlobalComplex.lean#L175) |
| [337.3](manuscript/manuscript.tex#L337) | The pure branch is identified even with a shared pole | [`baseline_and_pure_unique_distinct_denominators`](ChemProofs/CPEGlobalCount.lean#L208) |
| [337.4](manuscript/manuscript.tex#L337) | Once a resistive term is fixed the remaining term is determined | [`other_eq`](ChemProofs/CPEGlobalRecord.lean#L64) |
| [339.1](manuscript/manuscript.tex#L339) | The remaining positive support is invariant under subtraction of the common pure term | [`pair_positive_cover`](ChemProofs/CPESharedPositive.lean#L68) |
| [339.2](manuscript/manuscript.tex#L339) | Competing resistive pairs have the same ordered pole positions, including the case of a shared pole | [`weak_pair_alignment`](ChemProofs/CPEPoleComparisons.lean#L16), [`ordered_alignment`](ChemProofs/CPEGlobalCount.lean#L225) |
| [341.1](manuscript/manuscript.tex#L341) | The largest pole order at either extremum has contributions of consistent sign | [`extremal_term`](ChemProofs/CPEAuxiliaryClaims.lean#L123) |
| [341.2](manuscript/manuscript.tex#L341) | Every competing realization carries the extrema | [`cover_extreme`](ChemProofs/CPEGlobalEndpoints.lean#L153) |
| [341.3](manuscript/manuscript.tex#L341) | Exclusive matching poles force divisibility by both squared linear factors | [`exclusive_divisibility`](ChemProofs/CPEPolynomialDetails.lean#L52) |
| [341.4](manuscript/manuscript.tex#L341) | The degree bound and monicity identify the weighted first branch | [`exclusive_equal`](ChemProofs/CPEGlobalRecord.lean#L81), [`eq_of_weighted_denominator`](ChemProofs/CPERecovery.lean#L181) |
| [341.5](manuscript/manuscript.tex#L341) | Subtraction identifies the other branch | [`exclusive_first`](ChemProofs/CPEGlobalEndpoints.lean#L68) |
| [348.1](manuscript/manuscript.tex#L348) | The incidence pigeonhole argument forces both endpoint pairs in a putative triple | [`Global.real_pairs_repeat`](ChemProofs/CPEGlobalRealCount.lean#L22) |
| [348.2](manuscript/manuscript.tex#L348) | A second companion at the lower pole is excluded by the secant obstruction | [`excludes_crossed_with_common_pair`](ChemProofs/CPESharpCancellationCount.lean#L140) |
| [348.3](manuscript/manuscript.tex#L348) | The equal-extrema case and unequal-extrema case both force repetition | [`Global.real_pairs_repeat`](ChemProofs/CPEGlobalRealCount.lean#L22), [`at_most_two_distinct_denominators`](ChemProofs/CPEGlobalCount.lean#L237) |
| [350.1](manuscript/manuscript.tex#L350) | Removing the common positive factor gives the stated two quadratic fractions | [`g_eq`](ChemProofs/CPESharedLimits.lean#L18) |
| [350.2](manuscript/manuscript.tex#L350) | The coefficient at infinity equals the total weight | [`at_infinity`](ChemProofs/CPESharedLimits.lean#L25), [`complex_infinity`](ChemProofs/CPESharedComplexLimits.lean#L22) |
| [350.3](manuscript/manuscript.tex#L350) | At the nearest pole a double occurrence contributes one per unit weight | [`unit_limit`](ChemProofs/CPESharedLimits.lean#L74), [`complex_unit`](ChemProofs/CPESharedComplexLimits.lean#L78) |
| [350.4](manuscript/manuscript.tex#L350) | At simple order the unit coefficient is the reciprocal gap and nonincident terms contribute zero | [`unit_limit`](ChemProofs/CPESharedLimits.lean#L74), [`complex_unit`](ChemProofs/CPESharedComplexLimits.lean#L78), [`mark_nonneg`](ChemProofs/CPESharedPoleMoment.lean#L86) |
| [350.5](manuscript/manuscript.tex#L350) | The selected coefficient is positive and agrees across realizations | [`nearest`](ChemProofs/CPESharedLimits.lean#L94), [`moment_eq`](ChemProofs/CPESharedPoleMoment.lean#L106), [`complex_nearest`](ChemProofs/CPESharedComplexLimits.lean#L97) |
| [356.1](manuscript/manuscript.tex#L356) | At most two denominators can carry the fixed pair | [`fixed_denominators`](ChemProofs/CPESecantIdentities.lean#L95) |
| [356.2](manuscript/manuscript.tex#L356) | Selection and the positive versus zero companion cases force repetition | [`select_positive`](ChemProofs/CPESharedRealCount.lean#L215), [`SharedPole.real_pairs_repeat`](ChemProofs/CPESharedRealCount.lean#L156) |
| [356.3](manuscript/manuscript.tex#L356) | The distinct-denominator bound follows also for coincident resistive poles | [`at_most_two_distinct_denominators`](ChemProofs/CPEGlobalCount.lean#L237) |
| [356.4](manuscript/manuscript.tex#L356) | With a zero companion, the selected weight is R divided by u and R is strictly below B times u. With a second contribution at least u, R is at least B times u | [`selected_bounds`](ChemProofs/CPESharedRealCount.lean#L58) |
| [356.5](manuscript/manuscript.tex#L356) | Fixing two distinct monic denominators fixes both weights in order | [`fixed_pair_weights`](ChemProofs/CPESharedRealCount.lean#L223) |
| [358.1](manuscript/manuscript.tex#L358) | The values at zero and one have opposite signs and the simple positive pole is strictly between them | [`dc`](ChemProofs/CPENyquistLaw.lean#L41), [`positive_simple`](ChemProofs/CPEBranchLaws.lean#L37) |
| [358.2](manuscript/manuscript.tex#L358) | At the specified positive pole the pure-branch cubic is continuous in its exponent, with the stated opposite endpoint values, and vanishes for an interior exponent | [`pure_endpoint_values`](ChemProofs/CPEAllocationSteps.lean#L130), [`pure_at_pole`](ChemProofs/CPESharedPositiveSharp.lean#L15) |
| [358.3](manuscript/manuscript.tex#L358) | The original pure pole, the new exponent and the shared pole have the stated rounding | [`figure5`](ChemProofs/CPEFigureFive.lean#L59) |
| [358.4](manuscript/manuscript.tex#L358) | The same two resistive pairs survive the common replacement | [`common_witness`](ChemProofs/CPECalibratedExamples.lean#L38) |
| [358.5](manuscript/manuscript.tex#L358) | The five real poles and the conjugate pair are distinct, simple and visible | [`SharedSeven.reduced`](ChemProofs/CPESharedSeven.lean#L46), [`SharedSeven.split`](ChemProofs/CPESharedSeven.lean#L101), [`SharedSeven.distinct`](ChemProofs/CPESharedSeven.lean#L115) |
| [358.6](manuscript/manuscript.tex#L358) | The new degree-seven record attains the bound | [`figure5`](ChemProofs/CPEFigureFive.lean#L59) |
| [362.1](manuscript/manuscript.tex#L362) | Allowing equal resistive denominators leaves a continuum of inequivalent positive splits | [`continuum`](ChemProofs/CPEPhysicalExamples.lean#L32) |
| [364.1](manuscript/manuscript.tex#L364) | The original point is the common degree-eight witness | [`common_witness`](ChemProofs/CPECalibratedExamples.lean#L38) |
| [364.2](manuscript/manuscript.tex#L364) | The replacement has the shorter printed rounding and unit weight | [`caption_rounding`](ChemProofs/CPESharedComplexLimits.lean#L111), [`figure5`](ChemProofs/CPEFigureFive.lean#L59) |
| [364.3](manuscript/manuscript.tex#L364) | The two new responses agree at reduced degree seven | [`SharedSeven.shared_trace`](ChemProofs/CPESharedSeven.lean#L135) |

## 6. Examples, cancellation and continuous spectra

| Passage | Assertion under review | Lean evidence |
|---|---|---|
| [370.1](manuscript/manuscript.tex#L370) | At fixed components the weight ratio completes the test | [`prescribed_I`](ChemProofs/CPEExchangeDetails.lean#L76), [`prescribed_circuit_iff`](ChemProofs/CPEPrescribedCircuit.lean#L61) |
| [370.2](manuscript/manuscript.tex#L370) | Doubling the higher weight preserves the reduced denominator with multiplicities | [`doubled`](ChemProofs/CPEWeightChange.lean#L154) |
| [370.3](manuscript/manuscript.tex#L370) | The failed ratio implies uniqueness | [`wrong_ratio_unique`](ChemProofs/CPEWeightChange.lean#L129) |
| [370.4](manuscript/manuscript.tex#L370) | The one-fit and two-fit records can thus have identical pole data | [`same_poles_different_counts`](ChemProofs/CPEEndToEnd.lean#L89), [`common_witness`](ChemProofs/CPECalibratedExamples.lean#L38) |
| [374.1](manuscript/manuscript.tex#L374) | The common factor, the remaining quadratics and the two opposite residues have the stated values | [`cancelled_factors`](ChemProofs/CPEPolynomialDetails.lean#L73), [`Seven.residues`](ChemProofs/CPESeven.lean#L31) |
| [374.2](manuscript/manuscript.tex#L374) | The reduced record has degree seven and all remaining roots are distinct and visible | [`Seven.reduction`](ChemProofs/CPESeven.lean#L36), [`Seven.simple`](ChemProofs/CPESeven.lean#L63) |
| [374.3](manuscript/manuscript.tex#L374) | The three stated pole enclosures hold | [`labels`](ChemProofs/CPESevenBounds.lean#L35) |
| [374.4](manuscript/manuscript.tex#L374) | The strict V bounds and negative putative exponent exclude the alternative | [`rejection`](ChemProofs/CPESevenBounds.lean#L14) |
| [374.5](manuscript/manuscript.tex#L374) | The full physical record is unique | [`seven_unique`](ChemProofs/CPESeven.lean#L87) |
| [376.1](manuscript/manuscript.tex#L376) | The observed cancellation hypotheses recover the simple hidden layout for either choice of incident branch | [`cancellation_from_record`](ChemProofs/CPEObservedCancellation.lean#L50), [`cancellation_either`](ChemProofs/CPEFiniteMemory.lean#L80) |
| [376.2](manuscript/manuscript.tex#L376) | Two cancelling circuits with the same allocation agree by exclusive matching and subtraction. Opposite cancelling allocations cannot give the same response | [`exclusive_equal`](ChemProofs/CPEGlobalRecord.lean#L81), [`other_eq`](ChemProofs/CPEGlobalRecord.lean#L64), [`no_same_impedance_of_two_cancellations`](ChemProofs/CPEDoubleCancellationImpedance.lean#L101) |
| [376.3](manuscript/manuscript.tex#L376) | After pole alignment a distinct competitor must use both visible negatives in both cubics. It exists exactly under both cubic tests | [`match_positive`](ChemProofs/CPECancellationRecovery.lean#L16), [`forced_shared`](ChemProofs/CPEHiddenRoot.lean#L125), [`cancellation_iff`](ChemProofs/CPECancellationRecovery.lean#L72) |
| [376.4](manuscript/manuscript.tex#L376) | Each positive-pole residue fixes the corresponding weight. Matching both residues identifies the remaining linear numerator and gives the same full response | [`residue_weight`](ChemProofs/CPEPoleComparisons.lean#L40), [`cancellation_interpolation`](ChemProofs/CPEPoleComparisons.lean#L58), [`shared_exists`](ChemProofs/CPEHiddenRoot.lean#L167) |
| [376.5](manuscript/manuscript.tex#L376) | Both assignments occur for one positive record with three visible positive poles and exhaust its fits | [`ambiguity_on_cancellation_locus`](ChemProofs/CPECancellationAmbiguity.lean#L161), [`three_of_labels`](ChemProofs/CPEPhysicalCancellation.lean#L18), [`cancellation_witness`](ChemProofs/CPEPhysicalCancellation.lean#L40) |
| [376.6](manuscript/manuscript.tex#L376) | The bound of two for distinct denominators holds at every reduced degree | [`count_traces`](ChemProofs/CPETraceRecovery.lean#L117), [`global_optimum`](ChemProofs/CPEGlobalOptimum.lean#L21) |
| [378.1](manuscript/manuscript.tex#L378) | Principal-power equality extends to the positive axis | [`extend_axis`](ChemProofs/CPEFrequencyLimits.lean#L33) |
| [378.2](manuscript/manuscript.tex#L378) | The high-frequency limit fixes the baseline | [`high`](ChemProofs/CPEFrequencyLimits.lean#L80), [`recover_limits`](ChemProofs/CPEFrequencyLimits.lean#L120) |
| [378.3](manuscript/manuscript.tex#L378) | The low-frequency leading term identifies the pure element and the remaining sum approaches total resistance | [`low`](ChemProofs/CPEFrequencyLimits.lean#L99), [`leading`](ChemProofs/CPEFrequencyLimits.lean#L108), [`recover_limits`](ChemProofs/CPEFrequencyLimits.lean#L120) |
| [378.4](manuscript/manuscript.tex#L378) | The characteristic time and normalized real-axis formulas hold | [`resistance_tau`](ChemProofs/CPEFrequencyLimits.lean#L68), [`normalized_axis`](ChemProofs/CPEFrequencyLimits.lean#L75) |
| [379.1](manuscript/manuscript.tex#L379) | The log transformation and resistance proportions give the printed survival mixture | [`t_eq`](ChemProofs/CPELogistic.lean#L21), [`normalized_eq`](ChemProofs/CPELogistic.lean#L48) |
| [379.2](manuscript/manuscript.tex#L379) | The negative derivative gives the printed logistic density mixture | [`survival_deriv`](ChemProofs/CPELogistic.lean#L58), [`logistic_comparison`](ChemProofs/CPELogistic.lean#L69) |
| [385.1](manuscript/manuscript.tex#L385) | Logistic locations and scales correspond to the physical keys | [`key_iff`](ChemProofs/CPELogistic.lean#L27) |
| [385.2](manuscript/manuscript.tex#L385) | The Lean proof identifies the total weight at each distinct location and scale directly from the density mixture | [`density_identifies`](ChemProofs/CPEDensity.lean#L90) |
| [385.3](manuscript/manuscript.tex#L385) | Scaling by total resistance recovers each isolated resistance or the combined resistance at a shared key | [`density_weight`](ChemProofs/CPEDensity.lean#L98), [`Spectrum.identify`](ChemProofs/CPEContinuous.lean#L129) |
| [385.4](manuscript/manuscript.tex#L385) | The continuous spectra agree exactly under the stated identification, adding weights at coincident keys | [`spectrum_iff`](ChemProofs/CPEContinuous.lean#L90), [`coincident_iff`](ChemProofs/CPEDensity.lean#L107) |
| [387.1](manuscript/manuscript.tex#L387) | The comparison requires equality of the full continuous spectra | [`spectrum_iff`](ChemProofs/CPEContinuous.lean#L90) |
| [387.2](manuscript/manuscript.tex#L387) | For both discrete projected arcs compatible weights give exactly equal response | [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105), [`prescribed_I`](ChemProofs/CPEExchangeDetails.lean#L76), [`prescribed_II`](ChemProofs/CPEExchangeDetails.lean#L96) |

## 7. Conclusions

| Passage | Assertion under review | Lean evidence |
|---|---|---|
| [389.1](manuscript/manuscript.tex#L389) | The degree-nine conclusion is unique up to exchange | [`recover_nine`](ChemProofs/CPETraceRecovery.lean#L113) |
| [389.2](manuscript/manuscript.tex#L389) | Only the specified allocation can give ambiguity in the stated octic class | [`octic_iff`](ChemProofs/CPEEndToEnd.lean#L65) |
| [389.3](manuscript/manuscript.tex#L389) | The two projected arcs yield at most one triple per higher exponent | [`physical_arcs`](ChemProofs/CPEPhysicalArcs.lean#L105), [`observed_exponents_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L88), [`inverse_projection_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L117) |
| [389.4](manuscript/manuscript.tex#L389) | Prescribed components also require the stated ratio | [`prescribed_I`](ChemProofs/CPEExchangeDetails.lean#L76), [`prescribed_II`](ChemProofs/CPEExchangeDetails.lean#L96), [`prescribed_circuit_iff`](ChemProofs/CPEPrescribedCircuit.lean#L61) |
| [389.5](manuscript/manuscript.tex#L389) | The bound across degrees is sharp | [`global_optimum`](ChemProofs/CPEGlobalOptimum.lean#L21) |
| [389.6](manuscript/manuscript.tex#L389) | Coincident denominators allow continuous weight splitting | [`continuum`](ChemProofs/CPEPhysicalExamples.lean#L32) |

## Appendix A. Fixed-exponent eliminant

| Passage | Assertion under review | Lean evidence |
|---|---|---|
| [405.1](manuscript/manuscript.tex#L405) | Sorting the two original exponents and following the retained roots yields the smaller replacement magnitude | [`Own.coordinates`](ChemProofs/CPEOwnExponents.lean#L95), [`candidate_of_factors`](ChemProofs/CPEOwnExponents.lean#L224), [`from_record`](ChemProofs/CPEOwnExponents.lean#L354) |
| [415.1](manuscript/manuscript.tex#L415) | The eliminant has degree eight | [`eliminant_degree`](ChemProofs/CPEOwnEliminantBounds.lean#L26) |
| [415.2](manuscript/manuscript.tex#L415) | The coefficient equation is equivalent to vanishing under the stated positive-root tests | [`eliminant_iff`](ChemProofs/CPEOwnExponents.lean#L195) |
| [415.3](manuscript/manuscript.tex#L415) | A physical root passes the short-root filter | [`short_estimates`](ChemProofs/CPEAuxiliaryClaims.lean#L39), [`candidate_of_factors`](ChemProofs/CPEOwnExponents.lean#L224) |
| [415.4](manuscript/manuscript.tex#L415) | At most one root passes all filters and it fixes the shared magnitude | [`candidate_unique`](ChemProofs/CPEOwnExponents.lean#L233), [`unique_candidate`](ChemProofs/CPEOcticDecision.lean#L52) |
| [426.1](manuscript/manuscript.tex#L426) | Coefficient comparison gives both product and difference identities for the shared pair | [`Own.coordinates`](ChemProofs/CPEOwnExponents.lean#L95) |
| [432.1](manuscript/manuscript.tex#L432) | The competing exponent is larger and the two magnitudes equal S and Z | [`Own.coordinates`](ChemProofs/CPEOwnExponents.lean#L95) |
| [432.2](manuscript/manuscript.tex#L432) | The other positive pole is the constant coefficient divided by the two magnitudes | [`short_estimates`](ChemProofs/CPEAuxiliaryClaims.lean#L39) |
| [432.3](manuscript/manuscript.tex#L432) | The other branch supplies the coefficient level equation | [`candidate_of_factors`](ChemProofs/CPEOwnExponents.lean#L224) |
| [432.4](manuscript/manuscript.tex#L432) | The physical filters make J positive | [`positive_J`](ChemProofs/CPEAuxiliaryClaims.lean#L60) |
| [432.5](manuscript/manuscript.tex#L432) | Clearing the factors gives the displayed polynomial | [`eliminant_iff`](ChemProofs/CPEOwnExponents.lean#L195) |
| [432.6](manuscript/manuscript.tex#L432) | The highest-degree term has the specified nonzero coefficient | [`eliminant_degree`](ChemProofs/CPEOwnEliminantBounds.lean#L26) |
| [432.7](manuscript/manuscript.tex#L432) | The coefficient bounds imply the strict chain ending in the short-root cutoff | [`short_estimates`](ChemProofs/CPEAuxiliaryClaims.lean#L39) |
| [438.1](manuscript/manuscript.tex#L438) | The derivative formula for S is positive throughout the stated domain | [`deriv_S`](ChemProofs/CPEEliminantCalculus.lean#L23) |
| [438.2](manuscript/manuscript.tex#L438) | The function S increases between candidates | [`s_increases`](ChemProofs/CPEOwnExponents.lean#L131) |
| [443.1](manuscript/manuscript.tex#L443) | The second derivative of Z is negative and its endpoint exceeds two thirds | [`curvature_Z`](ChemProofs/CPEEliminantCalculus.lean#L50) |
| [443.2](manuscript/manuscript.tex#L443) | The successive secant comparison gives a positive slope between candidates | [`Z_secants`](ChemProofs/CPEAppendixCalculus.lean#L13) |
| [443.3](manuscript/manuscript.tex#L443) | The two increasing coordinates force a strictly decreasing coefficient level | [`candidate_unique`](ChemProofs/CPEOwnExponents.lean#L233) |
| [446.1](manuscript/manuscript.tex#L446) | The exact-real isolation specification enumerates the roots and filters the candidates | [`Isolation.correct`](ChemProofs/CPERootIsolation.lean#L128), [`Isolation.isolate`](ChemProofs/CPERootIsolation.lean#L161), [`isolated_candidate`](ChemProofs/CPEOcticDecision.lean#L60) |
| [446.2](manuscript/manuscript.tex#L446) | Algebraic input pairs yield algebraic candidates, coordinates and shifts | [`algebraic_candidate`](ChemProofs/CPEAlgebraicInputs.lean#L32), [`algebraic_parameters`](ChemProofs/CPEAlgebraicInputs.lean#L76) |
| [446.3](manuscript/manuscript.tex#L446) | The branch tests decide physical feasibility | [`physical_decision`](ChemProofs/CPEOcticDecision.lean#L92) |
| [446.4](manuscript/manuscript.tex#L446) | Each prescribed allocation must also pass its weight test | [`prescribed_I`](ChemProofs/CPEExchangeDetails.lean#L76), [`prescribed_II`](ChemProofs/CPEExchangeDetails.lean#L96), [`prescribed_circuit_iff`](ChemProofs/CPEPrescribedCircuit.lean#L61) |

## Appendix B. Continuation and enclosures

| Passage | Assertion under review | Lean evidence |
|---|---|---|
| [448.1](manuscript/manuscript.tex#L448) | The shared product and difference have the divided-difference formulas | [`equations`](ChemProofs/CPEOcticStable.lean#L60), [`divided_difference`](ChemProofs/CPEOcticStable.lean#L275) |
| [448.2](manuscript/manuscript.tex#L448) | The physical reconstruction agrees with the regular formulas for all four roots | [`strip_formulas`](ChemProofs/CPEStripIdentities.lean#L19), [`pencil_matches`](ChemProofs/CPEOcticStable.lean#L287) |
| [459.1](manuscript/manuscript.tex#L459) | Eliminating the positive pole gives the exponent polynomial | [`eliminate_pole`](ChemProofs/CPEAppendixCalculus.lean#L36) |
| [459.2](manuscript/manuscript.tex#L459) | Division by the known root gives the specified quadratic | [`divide_order`](ChemProofs/CPEAppendixCalculus.lean#L43) |
| [465.1](manuscript/manuscript.tex#L465) | The signs at one imply two quadratic roots straddling one | [`divide_order`](ChemProofs/CPEAppendixCalculus.lean#L43) |
| [465.2](manuscript/manuscript.tex#L465) | The smaller root supplies the other physical exponent | [`strip_formulas`](ChemProofs/CPEStripIdentities.lean#L19), [`Pencil.inverse`](ChemProofs/CPEOcticParameters.lean#L63) |
| [465.3](manuscript/manuscript.tex#L465) | The reconstruction extends across the diagonal in regular coordinates | [`strip_formulas`](ChemProofs/CPEStripIdentities.lean#L19) |
| [465.4](manuscript/manuscript.tex#L465) | Coefficient comparisons and the feasibility conditions work in both directions | [`Pencil.forward`](ChemProofs/CPEOcticParameters.lean#L119), [`Pencil.inverse`](ChemProofs/CPEOcticParameters.lean#L63), [`residual_iff_denominators`](ChemProofs/CPEOcticRealization.lean#L175) |
| [472.1](manuscript/manuscript.tex#L472) | The stated strip has a unique zero in every vertical section | [`strip_coordinates`](ChemProofs/CPEStripIdentities.lean#L56), [`strip_zero`](ChemProofs/CPEStripIdentities.lean#L64), [`unique_root`](ChemProofs/CPEImplicitCurve.lean#L25) |
| [472.2](manuscript/manuscript.tex#L472) | Its physical subgraph is exactly the claimed open interval | [`physical_distribution`](ChemProofs/CPEOcticDistribution.lean#L19) |
| [472.3](manuscript/manuscript.tex#L472) | The graph is analytic in the interior and the three derivatives have the asserted signs | [`graph_analytic`](ChemProofs/CPEOcticPhysicalArc.lean#L80), [`graph_signs`](ChemProofs/CPEArcSlopes.lean#L27) |
| [476.1](manuscript/manuscript.tex#L476) | The exponent polynomial has the given derivative and is descending at its larger physical root | [`order_derivative`](ChemProofs/CPEAppendixCalculus.lean#L73), [`descending_order`](ChemProofs/CPEAppendixCalculus.lean#L82) |
| [476.2](manuscript/manuscript.tex#L476) | The analytic exclusions supply the exponent, J and pole bounds | [`physical_box`](ChemProofs/CPEOcticPhysicalBox.lean#L135) |
| [476.3](manuscript/manuscript.tex#L476) | The two lower cubics give the displayed reciprocal identity and strict gap bound | [`lower_reciprocal_identity`](ChemProofs/CPEExactInequalities.lean#L66), [`physical_box`](ChemProofs/CPEOcticPhysicalBox.lean#L135) |
| [476.4](manuscript/manuscript.tex#L476) | The discriminant exceeds one quarter | [`physical_discriminant`](ChemProofs/CPEOwnEliminantBounds.lean#L37) |
| [476.5](manuscript/manuscript.tex#L476) | The resulting region is inside the checked cover | [`physical_inside_cover`](ChemProofs/CPEOcticCoverAssembly.lean#L26) |
| [476.6](manuscript/manuscript.tex#L476) | The product divided by the sum is strictly below the middle magnitude, itself below one half at every physical zero | [`product_over_sum`](ChemProofs/CPEExactInequalities.lean#L41), [`physical_ratio`](ChemProofs/CPEExactInequalities.lean#L61) |
| [476.7](manuscript/manuscript.tex#L476) | Under the short middle magnitude bound, the derivative of G is positive throughout the closed lower range up to one sixth | [`order_positive_on_lower_interval`](ChemProofs/CPEExactInequalities.lean#L47) |
| [479.1](manuscript/manuscript.tex#L479) | The rational square-root enclosure contains the exact radical | [`contains_root`](ChemProofs/CPEIntervalArithmetic.lean#L141) |
| [479.2](manuscript/manuscript.tex#L479) | The exterior, continuation and two edge covers have the four reported leaf counts | [`cover_sizes`](ChemProofs/CPECoverSizes.lean#L34) |
| [479.3](manuscript/manuscript.tex#L479) | The exterior cover confines all physical zeros to the strip | [`exterior_cover`](ChemProofs/CPEOcticGlobalChecks.lean#L18), [`physical_in_strip`](ChemProofs/CPEOcticCoverAssembly.lean#L32) |
| [479.4](manuscript/manuscript.tex#L479) | The edge bounds give the opposite signs | [`lower_cover`](ChemProofs/CPEOcticGlobalChecks.lean#L356), [`upper_cover`](ChemProofs/CPEOcticGlobalChecks.lean#L363), [`strip_zero`](ChemProofs/CPEStripIdentities.lean#L64) |
| [479.5](manuscript/manuscript.tex#L479) | The partial derivative with respect to the second coordinate is positive throughout | [`continuation_cover`](ChemProofs/CPEOcticGlobalChecks.lean#L291), [`strip_vertical`](ChemProofs/CPEStripIdentities.lean#L86) |
| [484.1](manuscript/manuscript.tex#L484) | The implicit local graphs agree and give analytic continuation | [`analytic_extension`](ChemProofs/CPEImplicitCurve.lean#L53) |
| [484.2](manuscript/manuscript.tex#L484) | The total derivative of a reconstructed quantity has the displayed determinant quotient | [`observable_slope`](ChemProofs/CPEImplicitCurve.lean#L104), [`section_quotient`](ChemProofs/CPEStripIdentities.lean#L99) |
| [484.3](manuscript/manuscript.tex#L484) | The first three derivative signs hold along the graph | [`graph_signs`](ChemProofs/CPEArcSlopes.lean#L27) |
| [484.4](manuscript/manuscript.tex#L484) | The derivatives of both ordered gaps are strictly negative in the interior and the gaps decrease on the closed strip | [`graph_signs`](ChemProofs/CPEArcSlopes.lean#L27), [`branch_directions`](ChemProofs/CPEOcticDistribution.lean#L31) |
| [491.1](manuscript/manuscript.tex#L491) | The diagonal section locates the left endpoint | [`left_section`](ChemProofs/CPEOcticSectionChecks.lean#L12) |
| [491.2](manuscript/manuscript.tex#L491) | The cubic isolates the right projected exponent | [`isolated_cubic`](ChemProofs/CPEOwnEndpointBounds.lean#L29) |
| [491.3](manuscript/manuscript.tex#L491) | The derivative equation determines the companion endpoint | [`isolated_right_pair`](ChemProofs/CPEOwnEndpointBounds.lean#L106), [`right_slope`](ChemProofs/CPEArcLimits.lean#L34) |
| [491.4](manuscript/manuscript.tex#L491) | The two gaps vanish there and the two lower exponents equal the stated endpoint values | [`right_degeneracy`](ChemProofs/CPEOwnRightBoundary.lean#L40) |
| [491.5](manuscript/manuscript.tex#L491) | The divided difference orders the two smaller magnitudes | [`divided_difference`](ChemProofs/CPEOcticStable.lean#L275) |
| [491.6](manuscript/manuscript.tex#L491) | The physical tests hold exactly between the endpoints | [`physical_iff`](ChemProofs/CPEOcticPhysicalArc.lean#L182) |
| [491.7](manuscript/manuscript.tex#L491) | On the full strip graph the diagonal test holds exactly to the right of the left endpoint and each gap is positive exactly to the left of the right endpoint | [`endpoint_sign_tests`](ChemProofs/CPEOcticPhysicalArc.lean#L292) |
| [494.1](manuscript/manuscript.tex#L494) | The independent narrow proof covers 625 cells | [`all_narrow_cells`](ChemProofs/CPEOcticNarrowCertificate.lean#L28) |
| [494.2](manuscript/manuscript.tex#L494) | The predictor and uniform error bound hold throughout the closed band | [`predictor_formula`](ChemProofs/CPEOcticNarrow.lean#L18), [`narrow_family`](ChemProofs/CPEOcticNarrowFamily.lean#L14) |
| [494.3](manuscript/manuscript.tex#L494) | The derivative exceeds thirteen fifths and every recovered point is feasible | [`narrow_family`](ChemProofs/CPEOcticNarrowFamily.lean#L14), [`narrow_analytic_branch`](ChemProofs/CPEOcticNarrowFamily.lean#L20) |
| [494.4](manuscript/manuscript.tex#L494) | The exact root used for the table is isolated and algebraic over the rationals | [`locate`](ChemProofs/CPEHalfPrecision.lean#L42), [`half_root_algebraic`](ChemProofs/CPEHalfAlgebraicity.lean#L148) |
| [494.5](manuscript/manuscript.tex#L494) | The same algebraic zero gives the table and the physical example | [`algebraic_table`](ChemProofs/CPEHalfAlgebraicity.lean#L160), [`common_witness`](ChemProofs/CPECalibratedExamples.lean#L38) |

## Appendix C. Secants and root counts

| Passage | Assertion under review | Lean evidence |
|---|---|---|
| [497.1](manuscript/manuscript.tex#L497) | The four reciprocal abscissae follow from their four assigned triples | [`point_of_poles`](ChemProofs/CPEDoubleCancellationCurve.lean#L22), [`coordinate_of_compatible`](ChemProofs/CPESharpCancellationCount.lean#L52) |
| [505.1](manuscript/manuscript.tex#L505) | The reversed ordering forces the stated strict divided-difference bound | [`reversed_bound`](ChemProofs/CPESecantIdentities.lean#L76) |
| [509.1](manuscript/manuscript.tex#L509) | The second divided difference has the printed partial-fraction expression | [`second_formula`](ChemProofs/CPESecantIdentities.lean#L44) |
| [509.2](manuscript/manuscript.tex#L509) | The formula extends continuously when arguments coincide | [`repeated_secants`](ChemProofs/CPEReciprocalCalculus.lean#L75) |
| [509.3](manuscript/manuscript.tex#L509) | The two arithmetic-geometric mean cases give the strict lower bound of eighteen | [`second_gt_eighteen`](ChemProofs/CPEDoubleCancellationCurve.lean#L125) |
| [509.4](manuscript/manuscript.tex#L509) | Each gap is below three halves and both comparisons in the pointwise estimate are strict | [`both_gaps`](ChemProofs/CPEExactInequalities.lean#L109), [`second_strict_chain`](ChemProofs/CPEExactInequalities.lean#L114), [`second_gt_value`](ChemProofs/CPEDoubleCancellationCurve.lean#L97) |
| [509.5](manuscript/manuscript.tex#L509) | A sum at most six gives lower-gap product at most one eighth. Above six the upper-gap product is strictly below one | [`gap_products`](ChemProofs/CPEExactInequalities.lean#L87) |
| [516.1](manuscript/manuscript.tex#L516) | Every second difference containing the first abscissa exceeds the reciprocal pole, in both size regimes | [`secant_controls`](ChemProofs/CPEExactInequalities.lean#L136), [`increment_bound`](ChemProofs/CPESecantIdentities.lean#L51), [`reversed_bound`](ChemProofs/CPESecantIdentities.lean#L76) |
| [516.2](manuscript/manuscript.tex#L516) | The abscissa bounds give the three linear inequalities. For P above eighteen they imply the product and curve comparisons | [`secant_controls`](ChemProofs/CPEExactInequalities.lean#L136) |
| [518.1](manuscript/manuscript.tex#L518) | The individual chords yield PN and QM, and the intermediate secant splits their difference into the two stated increments | [`secant_at_fixed_pair`](ChemProofs/CPEExactInequalities.lean#L157), [`step`](ChemProofs/CPEDoubleCancellationCurve.lean#L87), [`increment_bound`](ChemProofs/CPESecantIdentities.lean#L51) |
| [518.2](manuscript/manuscript.tex#L518) | The two coefficients are d and d plus e, both positive. The individual lower bounds give the strict inequality | [`secant_coefficients`](ChemProofs/CPEExactInequalities.lean#L163), [`increment_bound`](ChemProofs/CPESecantIdentities.lean#L51), [`reversed_bound`](ChemProofs/CPESecantIdentities.lean#L76) |
| [525.1](manuscript/manuscript.tex#L525) | At most two monic denominators can contain the prescribed opposite-sign pair | [`fixed_denominators`](ChemProofs/CPESecantIdentities.lean#L95) |
| [529.1](manuscript/manuscript.tex#L529) | Coefficient comparison and elimination give the stated exponent equation | [`pair_iff`](ChemProofs/CPEPoleGeometry.lean#L177) |
| [529.2](manuscript/manuscript.tex#L529) | Both endpoint values are positive and the degenerate polynomial is quadratic | [`pair_endpoints`](ChemProofs/CPEAuxiliaryClaims.lean#L92) |
| [529.3](manuscript/manuscript.tex#L529) | Three distinct interval roots contradict the endpoint signs for either sign of the leading term | [`cubic_factor`](ChemProofs/CPEPairMultiplicity.lean#L27), [`pair_root_bound`](ChemProofs/CPEAuxiliaryClaims.lean#L101) |
| [529.4](manuscript/manuscript.tex#L529) | Each exponent determines its shift and the denominator count follows | [`pair_at_most_two`](ChemProofs/CPEPairMultiplicity.lean#L38), [`shift_iff`](ChemProofs/CPEPoleGeometry.lean#L166), [`fixed_denominators`](ChemProofs/CPESecantIdentities.lean#L95) |
