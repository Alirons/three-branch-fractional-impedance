import ChemProofs.CPEPoleComparisons
import ChemProofs.CPEAllocationSteps
import ChemProofs.CPEExactInequalities
import ChemProofs.CPEFiniteMemory
import ChemProofs.CPEAuxiliaryClaims
import ChemProofs.CPERecordFactors
import ChemProofs.CPEHalfAlgebraicity
import ChemProofs.CPEHalfNorm
import ChemProofs.CPEQuantifiedPoles
import ChemProofs.CPEPhysicalCancellation
import ChemProofs.CPEPrescribedCircuit
import ChemProofs.CPESharedComplexLimits
import ChemProofs.CPEPolynomialDetails
import ChemProofs.CPEAppendixCalculus
import ChemProofs.CPEStripIdentities
import ChemProofs.CPECoverSizes
import ChemProofs.CPESecantIdentities
import ChemProofs.CPEArcLimits
import ChemProofs.CPEDensity
import ChemProofs.CPEComplexRecovery
import ChemProofs.CPEExchangeDetails
import ChemProofs.CPEBranchLaws
import ChemProofs.CPEReciprocalCalculus
import ChemProofs.CPEArcSlopes
import Lean.Util.CollectAxioms
import ChemProofs.CPEAlgebraicInputs
import ChemProofs.CPECalibratedExamples
import ChemProofs.CPECancellationRecovery
import ChemProofs.CPECanonical
import ChemProofs.CPECommonJet
import ChemProofs.CPECommonWeights
import ChemProofs.CPEComponents
import ChemProofs.CPEContinuous
import ChemProofs.CPECoprimeIdentification
import ChemProofs.CPEEliminantCalculus
import ChemProofs.CPEEndToEnd
import ChemProofs.CPEFigureFive
import ChemProofs.CPEFigureFour
import ChemProofs.CPEFrequencyLimits
import ChemProofs.CPEGlobalCount
import ChemProofs.CPEGlobalOptimum
import ChemProofs.CPEHalfPrecision
import ChemProofs.CPEHiddenRoot
import ChemProofs.CPELogSpectrum
import ChemProofs.CPELogistic
import ChemProofs.CPEMeasured
import ChemProofs.CPEMeasuredPoles
import ChemProofs.CPENyquistBounds
import ChemProofs.CPENyquistLaw
import ChemProofs.CPEObservedCancellation
import ChemProofs.CPEOcticAnalysis
import ChemProofs.CPEOcticCount
import ChemProofs.CPEOcticCriterion
import ChemProofs.CPEOcticDecision
import ChemProofs.CPEOcticDegree
import ChemProofs.CPEOcticDistribution
import ChemProofs.CPEOcticNarrowFamily
import ChemProofs.CPEOcticOnlyPair
import ChemProofs.CPEOcticReduction
import ChemProofs.CPEOwnExponents
import ChemProofs.CPEPairedArc
import ChemProofs.CPEPhysicalArcs
import ChemProofs.CPEPhysicalExamples
import ChemProofs.CPEPoleLimits
import ChemProofs.CPERepeatedPole
import ChemProofs.CPERootIsolation
import ChemProofs.CPESeven
import ChemProofs.CPESevenBounds
import ChemProofs.CPESharedLimits
import ChemProofs.CPESharedPositiveSharp
import ChemProofs.CPESharedSeven
import ChemProofs.CPESignal
import ChemProofs.CPETableRounding
import ChemProofs.CPETraceRecovery
import ChemProofs.CPEWeightChange

/-! Kernel dependency reports for the physical statements and their supporting results.
    Run tools/audit_axioms.py on the output of lake env lean ChemProofs.lean. -/

-- Check every theorem in the project modules, including support lemmas
-- outside the curated list of human-readable reports below.
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  for md in env.header.modules, data in env.header.moduleData do
    if (`ChemProofs).isPrefixOf md.module then
      modules := modules + 1
      for c in data.constants do
        match c with
        | .axiomInfo a => throwError "Unexpected project axiom {a.name}"
        | .thmInfo th =>
          for ax in (← collectAxioms th.name) do
            unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "Unexpected axiom {ax} in {th.name}"
          checked := checked + 1
        | _ => pure ()
  if checked == 0 then throwError "No project theorems found"
  logInfo m!"Checked axiom dependencies of {checked} theorems in {modules} project modules."

-- Physical coordinates and the zero-state register
#print axioms ChemProofs.CPERecovery.Model.CPE.recover_Q
#print axioms ChemProofs.CPERecovery.Model.Leg.recover_R
#print axioms ChemProofs.CPERecovery.Model.Signal.branch_law
#print axioms ChemProofs.CPERecovery.Model.Signal.cancel_den
#print axioms ChemProofs.CPERecovery.Model.Signal.faithful
#print axioms ChemProofs.CPERecovery.Model.Signal.update
#print axioms ChemProofs.CPERecovery.Model.realize_leg
#print axioms ChemProofs.CPERecovery.Model.realize_pure

-- Physical observation, reduction and uniqueness of the monic pair
#print axioms ChemProofs.CPERecovery.Model.Network.all_inputs_iff
#print axioms ChemProofs.CPERecovery.Model.Network.canonical
#print axioms ChemProofs.CPERecovery.Model.Network.equivalent_iff
#print axioms ChemProofs.CPERecovery.Model.Network.impulse_iff
#print axioms ChemProofs.CPERecovery.Model.Network.output_causal
#print axioms ChemProofs.CPERecovery.Model.Network.realize
#print axioms ChemProofs.CPERecovery.Model.Network.record_equivalence
#print axioms ChemProofs.CPERecovery.Model.Network.response_of_transfer
#print axioms ChemProofs.CPERecovery.Model.Network.restore
#print axioms ChemProofs.CPERecovery.Model.Network.strip
#print axioms ChemProofs.CPERecovery.Model.Network.terminal
#print axioms ChemProofs.CPERecovery.Model.Network.trace_iff
#print axioms ChemProofs.CPERecovery.Model.Network.transfer
#print axioms ChemProofs.CPERecovery.Model.Network.unique_pair

-- Section 2, common order at all memory indices T >= 2
#print axioms ChemProofs.CPERecovery.Model.Network.uniform_identifiable
#print axioms ChemProofs.CPERecovery.Model.Network.uniform_record
#print axioms ChemProofs.CommonOrderCPE.feedthrough
#print axioms ChemProofs.CommonOrderCPE.identifiable
#print axioms ChemProofs.CommonOrderCPE.ratio
#print axioms ChemProofs.CommonOrderCPE.record_jet
#print axioms ChemProofs.CommonOrderCPE.recover_order

-- Result 1, measured degree, pole allocation and exact physical competitors
#print axioms ChemProofs.CPERecovery.Model.Network.cover_three
#print axioms ChemProofs.CPERecovery.Model.Network.degree_nine
#print axioms ChemProofs.CPERecovery.Model.Network.distinct_of_three
#print axioms ChemProofs.CPERecovery.Model.Network.exchange_iff
#print axioms ChemProofs.CPERecovery.Model.Network.generated_simple
#print axioms ChemProofs.CPERecovery.Model.Network.octic_attained
#print axioms ChemProofs.CPERecovery.Model.Network.octic_iff
#print axioms ChemProofs.CPERecovery.Model.Network.product_eq
#print axioms ChemProofs.CPERecovery.Model.Network.record_iff
#print axioms ChemProofs.CPERecovery.Model.Network.recover_nine
#print axioms ChemProofs.CPERecovery.Model.Network.repeated_unique
#print axioms ChemProofs.CPERecovery.Model.Network.sort
#print axioms ChemProofs.CPERecovery.Model.Network.visible_three

-- Result 2, conductances and the two coordinate systems for the arcs
#print axioms ChemProofs.CPERecovery.Model.Network.admits_iff
#print axioms ChemProofs.CPERecovery.Model.Network.fixed_exponents
#print axioms ChemProofs.CPERecovery.Model.Network.half_order_attained
#print axioms ChemProofs.CPERecovery.Model.Network.necessary
#print axioms ChemProofs.CPERecovery.Model.Network.paired_arc
#print axioms ChemProofs.CPERecovery.Model.Network.paired_iff
#print axioms ChemProofs.CPERecovery.Model.Network.physical_arcs
#print axioms ChemProofs.CPERecovery.Model.Network.sufficient
#print axioms ChemProofs.CPERecovery.Model.Network.unique_shifts

-- Result 3, sharpness and the boundary of the distinct-denominator hypothesis
#print axioms ChemProofs.CPERecovery.Model.Network.global_optimum
#print axioms ChemProofs.CPERecovery.Model.Network.at_most_two
#print axioms ChemProofs.CPERecovery.Model.Network.attained_shared
#print axioms ChemProofs.CPERecovery.Model.Network.continuum
#print axioms ChemProofs.CPERecovery.Model.Network.count_traces
#print axioms ChemProofs.CPERecovery.Model.Network.exhaustive
#print axioms ChemProofs.CPERecovery.Model.Network.exhaustive_three
#print axioms ChemProofs.CPERecovery.Model.Network.pure_unique
#print axioms ChemProofs.CPERecovery.Model.Network.trace_sharp

-- Section 6, exact degree-seven and degree-eight comparisons and cancellation
#print axioms ChemProofs.CPERecovery.Hidden.cancellation
#print axioms ChemProofs.CPERecovery.Hidden.forced_shared
#print axioms ChemProofs.CPERecovery.Hidden.shared_exists
#print axioms ChemProofs.CPERecovery.Model.Network.Seven.reduced
#print axioms ChemProofs.CPERecovery.Model.Network.Seven.residues
#print axioms ChemProofs.CPERecovery.Model.Network.Seven.simple
#print axioms ChemProofs.CPERecovery.Model.Network.cancellation_iff
#print axioms ChemProofs.CPERecovery.Model.Network.cancelled_unique
#print axioms ChemProofs.CPERecovery.Model.Network.doubled
#print axioms ChemProofs.CPERecovery.Model.Network.match_positive
#print axioms ChemProofs.CPERecovery.Model.Network.same_poles_different_counts
#print axioms ChemProofs.CPERecovery.Model.Network.seven_unique
#print axioms ChemProofs.CPERecovery.Model.Network.wrong_ratio_unique

-- Section 6, the continuous-frequency comparison
#print axioms ChemProofs.CPERecovery.Model.Spectrum.background_unique
#print axioms ChemProofs.CPERecovery.Model.Spectrum.decomposition
#print axioms ChemProofs.CPERecovery.Model.Spectrum.entire
#print axioms ChemProofs.CPERecovery.Model.Spectrum.identify
#print axioms ChemProofs.CPERecovery.Model.Spectrum.independent
#print axioms ChemProofs.CPERecovery.Model.Spectrum.key_iff
#print axioms ChemProofs.CPERecovery.Model.Spectrum.logistic_comparison
#print axioms ChemProofs.CPERecovery.Model.Spectrum.normalized_eq
#print axioms ChemProofs.CPERecovery.Model.Spectrum.regular
#print axioms ChemProofs.CPERecovery.Model.Spectrum.spectrum_iff
#print axioms ChemProofs.CPERecovery.Model.Spectrum.survival_deriv
#print axioms ChemProofs.CPERecovery.Model.Spectrum.t_eq
#print axioms ChemProofs.CPERecovery.Model.Spectrum.unique_top

-- Supporting results, coefficient tests and algebraic classification
#print axioms ChemProofs.CPERecovery.Branch.pair_at_most_two
#print axioms ChemProofs.CPERecovery.Branch.positive_unique
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.no_same_impedance_of_two_cancellations
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.physical_pole_test_iff
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.point_of_poles
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.second_gt_eighteen
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.second_gt_value
#print axioms ChemProofs.CPERecovery.Collision.ambiguity_on_cancellation_locus
#print axioms ChemProofs.CPERecovery.Collision.excludes_crossed_factors
#print axioms ChemProofs.CPERecovery.Collision.excludes_crossed_with_common_pair
#print axioms ChemProofs.CPERecovery.CoprimeCubics.identifiable_of_observed_degree
#print axioms ChemProofs.CPERecovery.CoprimeCubics.match_of_common_factor
#print axioms ChemProofs.CPERecovery.CoprimeCubics.reduced_of_coprime
#print axioms ChemProofs.CPERecovery.Global.RealPair.exclusive_first
#print axioms ChemProofs.CPERecovery.Global.SharedPole.real_pairs_repeat
#print axioms ChemProofs.CPERecovery.Global.at_most_two_distinct_denominators
#print axioms ChemProofs.CPERecovery.Global.baseline_and_pure_unique_distinct_denominators
#print axioms ChemProofs.CPERecovery.Global.nonreal_match_of_distinct_denominators
#print axioms ChemProofs.CPERecovery.Global.positive_pole_sum
#print axioms ChemProofs.CPERecovery.Global.two_attained_shared_positive
#print axioms ChemProofs.CPERecovery.Octic.Observation.ambiguity_iff
#print axioms ChemProofs.CPERecovery.Octic.Observation.competitor_iff
#print axioms ChemProofs.CPERecovery.Octic.Observation.denominators_iff
#print axioms ChemProofs.CPERecovery.Octic.Observation.full_degree
#print axioms ChemProofs.CPERecovery.Octic.Observation.octic_to_quintic
#print axioms ChemProofs.CPERecovery.Octic.Observation.residual_iff_denominators
#print axioms ChemProofs.CPERecovery.Octic.ambiguity_of_degree_eight
#print axioms ChemProofs.CPERecovery.Octic.circuit_pair_exists
#print axioms ChemProofs.CPERecovery.Octic.table_pair
#print axioms ChemProofs.CPERecovery.Octic.exponent_order
#print axioms ChemProofs.CPERecovery.Octic.full_exchange_iff
#print axioms ChemProofs.CPERecovery.Octic.no_other_layout
#print axioms ChemProofs.CPERecovery.Octic.only_pair
#print axioms ChemProofs.CPERecovery.Octic.weight_ray_iff
#print axioms ChemProofs.CPERecovery.nominal_identifiable

-- Eliminant, endpoint bounds, analytic functions and checked global covers
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.exponents_increase
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.inverse_projection_analytic
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.observed_exponents_analytic
#print axioms ChemProofs.CPERecovery.Cert.branch_directions
#print axioms ChemProofs.CPERecovery.Cert.half_order_unique
#print axioms ChemProofs.CPERecovery.Cert.half_section
#print axioms ChemProofs.CPERecovery.Cert.left_section
#print axioms ChemProofs.CPERecovery.Cert.narrow_analytic_branch
#print axioms ChemProofs.CPERecovery.Cert.narrow_family
#print axioms ChemProofs.CPERecovery.Cert.physical_distribution
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.candidate_unique
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.conductances_unique
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.eliminant_degree
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.eliminant_iff
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.exponents_iff_pencil
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.from_record
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.isolated_cubic
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.isolated_right_pair
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.pass_unique
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.physical_discriminant
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.realize_conductances
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.right_degeneracy
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.to_record

-- Reduced degree seven with a shared positive pole
#print axioms ChemProofs.CPERecovery.SharedSeven.monic
#print axioms ChemProofs.CPERecovery.SharedSeven.degree
#print axioms ChemProofs.CPERecovery.SharedSeven.reduced
#print axioms ChemProofs.CPERecovery.SharedSeven.crossed
#print axioms ChemProofs.CPERecovery.SharedSeven.split
#print axioms ChemProofs.CPERecovery.SharedSeven.distinct

#print axioms ChemProofs.CPERecovery.SharedSeven.shared_trace
-- Exact half-order witness, Table 2 and Figure 5
#print axioms ChemProofs.CPERecovery.Octic.table_data

#print axioms ChemProofs.CPERecovery.Calibration.locate
#print axioms ChemProofs.CPERecovery.Calibration.enclose

#print axioms ChemProofs.CPERecovery.Calibration.table
#print axioms ChemProofs.CPERecovery.Calibration.components

#print axioms ChemProofs.CPERecovery.Calibration.figure5
-- Continuation and high- and low-frequency limits
#print axioms ChemProofs.CPERecovery.Model.Spectrum.extend_axis
#print axioms ChemProofs.CPERecovery.Model.Spectrum.normalized_axis
#print axioms ChemProofs.CPERecovery.Model.Spectrum.high
#print axioms ChemProofs.CPERecovery.Model.Spectrum.low
#print axioms ChemProofs.CPERecovery.Model.Spectrum.leading
#print axioms ChemProofs.CPERecovery.Model.Spectrum.recover_limits

-- Unit-circle law, Figure 4 and physical degree-eight trace
#print axioms ChemProofs.CPERecovery.Nyquist.points
#print axioms ChemProofs.CPERecovery.Nyquist.transfer
#print axioms ChemProofs.CPERecovery.Nyquist.dc
#print axioms ChemProofs.CPERecovery.Nyquist.regular
#print axioms ChemProofs.CPERecovery.Nyquist.exchange
#print axioms ChemProofs.CPERecovery.Nyquist.at_i
#print axioms ChemProofs.CPERecovery.Nyquist.at_zero
#print axioms ChemProofs.CPERecovery.Nyquist.infinity

#print axioms ChemProofs.CPERecovery.Nyquist.all_frequencies
#print axioms ChemProofs.CPERecovery.Nyquist.figure4
#print axioms ChemProofs.CPERecovery.Nyquist.table_trace

-- Root isolation and the physical decision in Appendix A
#print axioms ChemProofs.CPERecovery.Isolation.correct
#print axioms ChemProofs.CPERecovery.Isolation.isolate

#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.candidate_iff
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.unique_candidate
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.isolated_candidate
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.accepted_iff
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.physical_decision

#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.algebraic_candidate
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.algebraic_parameters

-- Recovery from a missing simple negative pole
#print axioms ChemProofs.CPERecovery.Model.Network.missing_negative
#print axioms ChemProofs.CPERecovery.Model.Network.cancellation_from_record

-- Principal coefficients and the coincident-pole limits
#print axioms ChemProofs.CPERecovery.PoleLimits.positive_residue
#print axioms ChemProofs.CPERecovery.PoleLimits.nonreal_residue

#print axioms ChemProofs.CPERecovery.Global.SharedPole.g_eq
#print axioms ChemProofs.CPERecovery.Global.SharedPole.at_infinity
#print axioms ChemProofs.CPERecovery.Global.SharedPole.nearest
-- Differential identities of Appendix A
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.deriv_S
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.curvature_Z

-- Strict numerical bounds for the Section 6 example
#print axioms ChemProofs.CPERecovery.Model.Network.Seven.labels

-- One physical witness for the nominal, shared-pole and changed-weight cases
#print axioms ChemProofs.CPERecovery.Calibration.separation
#print axioms ChemProofs.CPERecovery.Calibration.common_witness

#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.graph_signs
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.arc_slopes
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.physical_slopes

#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.quotient_formula
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.curvature
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.strict_convexity
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.repeated_secants
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.adjacent_secants

#print axioms ChemProofs.CPERecovery.Branch.increasing_quotient
#print axioms ChemProofs.CPERecovery.Branch.positive_simple
#print axioms ChemProofs.CPERecovery.Branch.pure_discriminant
#print axioms ChemProofs.CPERecovery.Branch.recover_order
#print axioms ChemProofs.CPERecovery.Branch.read_factors
#print axioms ChemProofs.CPERecovery.cubic_leg_iff
#print axioms ChemProofs.CPERecovery.small_pure_order

#print axioms ChemProofs.CPERecovery.Octic.leading_and_values
#print axioms ChemProofs.CPERecovery.Octic.omitted_monotone
#print axioms ChemProofs.CPERecovery.Octic.signs
#print axioms ChemProofs.CPERecovery.Octic.products
#print axioms ChemProofs.CPERecovery.Octic.ratio_iff
#print axioms ChemProofs.CPERecovery.Octic.prescribed_I
#print axioms ChemProofs.CPERecovery.Octic.prescribed_II

#print axioms ChemProofs.CPERecovery.PoleLimits.incidence_cubic
#print axioms ChemProofs.CPERecovery.PoleLimits.one_incident
#print axioms ChemProofs.CPERecovery.PoleLimits.nonreal_ratio
#print axioms ChemProofs.CPERecovery.PoleLimits.pure_pair

#print axioms ChemProofs.CPERecovery.Model.Spectrum.density_independent
#print axioms ChemProofs.CPERecovery.Model.Spectrum.density_identifies
#print axioms ChemProofs.CPERecovery.Model.Spectrum.density_weight
#print axioms ChemProofs.CPERecovery.Model.Spectrum.coincident_iff

#print axioms ChemProofs.CPERecovery.coefficient_derivatives
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.arc_limits
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.right_slope

#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.moving_negative
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.moving_positive
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.second_formula
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.increment_bound
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.reversed_bound
#print axioms ChemProofs.CPERecovery.Branch.fixed_denominators

#print axioms ChemProofs.CPERecovery.Cert.cover_sizes

#print axioms ChemProofs.CPERecovery.Cert.strip_formulas
#print axioms ChemProofs.CPERecovery.Cert.strip_coordinates
#print axioms ChemProofs.CPERecovery.Cert.strip_zero
#print axioms ChemProofs.CPERecovery.Cert.strip_vertical
#print axioms ChemProofs.CPERecovery.Cert.section_quotient

#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.Z_secants
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.eliminate_pole
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.divide_order
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.order_derivative
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.descending_order

#print axioms ChemProofs.CPERecovery.Branch.cubic_factor
#print axioms ChemProofs.CPERecovery.Branch.eq_of_weighted_denominator
#print axioms ChemProofs.CPERecovery.Branch.pair_iff
#print axioms ChemProofs.CPERecovery.Branch.polynomial_form
#print axioms ChemProofs.CPERecovery.Branch.shift_iff
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.endpoints
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.graph_analytic
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.inverseX_apply
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.physical_iff
#print axioms ChemProofs.CPERecovery.Cert.Span.contains_root
#print axioms ChemProofs.CPERecovery.Cert.all_narrow_cells
#print axioms ChemProofs.CPERecovery.Cert.continuation_cover
#print axioms ChemProofs.CPERecovery.Cert.divided_difference
#print axioms ChemProofs.CPERecovery.Cert.equations
#print axioms ChemProofs.CPERecovery.Cert.exterior_cover
#print axioms ChemProofs.CPERecovery.Cert.lower_cover
#print axioms ChemProofs.CPERecovery.Cert.pencil_matches
#print axioms ChemProofs.CPERecovery.Cert.physical_in_strip
#print axioms ChemProofs.CPERecovery.Cert.physical_inside_cover
#print axioms ChemProofs.CPERecovery.Cert.predictor_formula
#print axioms ChemProofs.CPERecovery.Cert.upper_cover
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.derivative_curve
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.step
#print axioms ChemProofs.CPERecovery.Collision.Pencil.forward
#print axioms ChemProofs.CPERecovery.Collision.Pencil.inverse
#print axioms ChemProofs.CPERecovery.Collision.coordinate_of_compatible
#print axioms ChemProofs.CPERecovery.Collision.pure_negative
#print axioms ChemProofs.CPERecovery.Collision.reciprocal_pole_equation
#print axioms ChemProofs.CPERecovery.CoprimeCubics.cubic_overlap
#print axioms ChemProofs.CPERecovery.CoprimeCubics.identifiable
#print axioms ChemProofs.CPERecovery.Global.RealPair.cover_extreme
#print axioms ChemProofs.CPERecovery.Global.Row.coefficients
#print axioms ChemProofs.CPERecovery.Global.Row.key_pos
#print axioms ChemProofs.CPERecovery.Global.Row.root_eq_of_denominator
#print axioms ChemProofs.CPERecovery.Global.SharedPole.mark_nonneg
#print axioms ChemProofs.CPERecovery.Global.SharedPole.moment_eq
#print axioms ChemProofs.CPERecovery.Global.SharedPole.unit_limit
#print axioms ChemProofs.CPERecovery.Global.at_most_two_roots
#print axioms ChemProofs.CPERecovery.Global.exclusive_divisibility
#print axioms ChemProofs.CPERecovery.Global.exclusive_equal
#print axioms ChemProofs.CPERecovery.Global.ordered_alignment
#print axioms ChemProofs.CPERecovery.Global.other_eq
#print axioms ChemProofs.CPERecovery.Global.pair_positive_cover
#print axioms ChemProofs.CPERecovery.Global.pure_at_pole
#print axioms ChemProofs.CPERecovery.Global.real_pairs_repeat
#print axioms ChemProofs.CPERecovery.Model.Network.Seven.reduction
#print axioms ChemProofs.CPERecovery.Model.Network.Seven.rejection
#print axioms ChemProofs.CPERecovery.Model.Network.bottom_zero
#print axioms ChemProofs.CPERecovery.Model.Network.parts_iff
#print axioms ChemProofs.CPERecovery.Model.Signal.cubic
#print axioms ChemProofs.CPERecovery.Model.Signal.voltage_init
#print axioms ChemProofs.CPERecovery.Model.Spectrum.resistance_tau
#print axioms ChemProofs.CPERecovery.Model.leg_injective
#print axioms ChemProofs.CPERecovery.Model.pure_injective
#print axioms ChemProofs.CPERecovery.Nyquist.circle
#print axioms ChemProofs.CPERecovery.Octic.Observation.Layout.eval_quadratic
#print axioms ChemProofs.CPERecovery.Octic.Observation.Layout.quintic_degree
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.candidate_of_factors
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.coefficients
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.coordinates
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.diagonal
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.physical_box
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.pure_below
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.recover
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.recovers_shift
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.roots
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.s_increases
#print axioms ChemProofs.CPERecovery.Octic.Observation.RegularSections.analytic_extension
#print axioms ChemProofs.CPERecovery.Octic.Observation.RegularSections.observable_slope
#print axioms ChemProofs.CPERecovery.Octic.Observation.RegularSections.unique_root
#print axioms ChemProofs.CPERecovery.Octic.at_most_two
#print axioms ChemProofs.CPERecovery.Octic.observable_weights
#print axioms ChemProofs.CPERecovery.Octic.possible_pairs
#print axioms ChemProofs.CPERecovery.Octic.repeated_unique
#print axioms ChemProofs.CPERecovery.TwoRate.complex_key
#print axioms ChemProofs.CPERecovery.TwoRate.factor_poly
#print axioms ChemProofs.CPERecovery.TwoRate.pure_quadratic_factor
#print axioms ChemProofs.CPERecovery.TwoRate.unknown_pure
#print axioms ChemProofs.CPERecovery.cancelled_factors
#print axioms ChemProofs.CommonOrderCPE.base_slope
#print axioms ChemProofs.CommonOrderCPE.base_sum
#print axioms ChemProofs.CommonOrderCPE.base_zero
#print axioms ChemProofs.CommonOrderCPE.branch_zero
#print axioms ChemProofs.CommonOrderCPE.common_variable
#print axioms ChemProofs.CommonOrderCPE.delay_slope
#print axioms ChemProofs.CommonOrderCPE.delay_zero
#print axioms ChemProofs.CommonOrderCPE.evaluate_weight
#print axioms ChemProofs.CommonOrderCPE.lag_pos

#print axioms ChemProofs.CPERecovery.Calibration.caption_rounding
#print axioms ChemProofs.CPERecovery.Global.SharedPole.complex_infinity
#print axioms ChemProofs.CPERecovery.Global.SharedPole.complex_nearest
#print axioms ChemProofs.CPERecovery.Global.SharedPole.complex_unit

#print axioms ChemProofs.CPERecovery.Model.Network.prescribed_circuit_iff

#print axioms ChemProofs.CPERecovery.Model.Network.cancellation_witness
#print axioms ChemProofs.CPERecovery.Model.Network.three_of_labels
#print axioms ChemProofs.CPERecovery.PoleLimits.octic_either_zero
#print axioms ChemProofs.CPERecovery.PoleLimits.incidence_root_bound
#print axioms ChemProofs.CPERecovery.HalfNorm.test_value
#print axioms ChemProofs.CPERecovery.HalfNorm.nonzero
#print axioms ChemProofs.CPERecovery.HalfNorm.algebraic
#print axioms ChemProofs.CPERecovery.Octic.half_root_algebraic
#print axioms ChemProofs.CPERecovery.Octic.half_eliminates
#print axioms ChemProofs.CPERecovery.Octic.Calibrated.algebraic_root
#print axioms ChemProofs.CPERecovery.Calibration.algebraic_table
#print axioms ChemProofs.CommonOrderCPE.no_common_variable
#print axioms ChemProofs.CPERecovery.reduced_divides_common
#print axioms ChemProofs.CPERecovery.smaller_common
#print axioms ChemProofs.CPERecovery.Octic.Observation.octic_least_common
#print axioms ChemProofs.CPERecovery.Octic.Observation.unique_quadratic
#print axioms ChemProofs.CPERecovery.Octic.Observation.numerator_degree
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.short_estimates
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.positive_J
#print axioms ChemProofs.CPERecovery.Nyquist.one_step_delay
#print axioms ChemProofs.CPERecovery.Nyquist.negative_at_pi
#print axioms ChemProofs.CPERecovery.Branch.pair_endpoints
#print axioms ChemProofs.CPERecovery.Branch.pair_root_bound
#print axioms ChemProofs.CPERecovery.Global.extremal_term
#print axioms ChemProofs.CommonOrderCPE.base_action
#print axioms ChemProofs.CommonOrderCPE.memory_equation
#print axioms ChemProofs.CommonOrderCPE.summed_record
#print axioms ChemProofs.CPERecovery.Model.Network.cancellation_either
#print axioms ChemProofs.CPERecovery.Global.shape_of_root_and_key
#print axioms ChemProofs.CPERecovery.Global.distinct_exponents_distinct_poles
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.product_over_sum
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.order_positive_on_lower_interval
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.physical_ratio
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.lower_reciprocal_identity
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.gap_products
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.both_gaps
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.second_strict_chain
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.secant_controls
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.secant_at_fixed_pair
#print axioms ChemProofs.CPERecovery.Collision.DoubleCancellation.secant_coefficients
#print axioms ChemProofs.CPERecovery.Global.SharedPole.selected_bounds
#print axioms ChemProofs.CPERecovery.Global.SharedPole.select_positive
#print axioms ChemProofs.CPERecovery.Global.SharedPole.fixed_pair_weights
#print axioms ChemProofs.CPERecovery.Cert.GlobalEnclosure.endpoint_sign_tests
#print axioms ChemProofs.CPERecovery.Octic.opposite_omissions
#print axioms ChemProofs.CPERecovery.Octic.middle_omission
#print axioms ChemProofs.CPERecovery.Octic.reversed_comparison
#print axioms ChemProofs.CPERecovery.Octic.positive_ray_entries
#print axioms ChemProofs.CPERecovery.Octic.coordinate_increases
#print axioms ChemProofs.CPERecovery.Octic.allocation_secants
#print axioms ChemProofs.CPERecovery.Cert.strip_inputs
#print axioms ChemProofs.CPERecovery.pure_endpoint_values
#print axioms ChemProofs.CPERecovery.Octic.Observation.Layout.distinct_extras
#print axioms ChemProofs.CPERecovery.Global.weak_pair_alignment
#print axioms ChemProofs.CPERecovery.Hidden.residue_weight
#print axioms ChemProofs.CPERecovery.Hidden.cancellation_interpolation
