import ChemProofs.CPEPairedArc
import ChemProofs.CPECanonical
import ChemProofs.CPELogistic
import ChemProofs.CPEContinuous
import ChemProofs.CPELogSpectrum
import ChemProofs.CPESeven
import ChemProofs.CPEEndToEnd
import ChemProofs.CPECancellationRecovery
import ChemProofs.CPEWeightChange
import ChemProofs.CPEHiddenRoot
import ChemProofs.CPECommonWeights
import ChemProofs.CPEPhysicalExamples
import ChemProofs.CPECommonJet
import ChemProofs.CPERepeatedPole
import ChemProofs.CPEPhysicalArcs
import ChemProofs.CPEMeasuredPoles
import ChemProofs.CPETraceRecovery
import ChemProofs.CPESignal
import ChemProofs.CPEMeasured
import ChemProofs.CPEComponents
import ChemProofs.CPECoprimeIdentification
import ChemProofs.CPEGlobalCount
import ChemProofs.CPEOcticAnalysis
import ChemProofs.CPEOcticCount
import ChemProofs.CPEOcticCriterion
import ChemProofs.CPEOcticDegree
import ChemProofs.CPEOcticDistribution
import ChemProofs.CPEOcticNarrowFamily
import ChemProofs.CPEOcticOnlyPair
import ChemProofs.CPEOcticReduction
import ChemProofs.CPEOwnExponents
import ChemProofs.CPESharedPositiveSharp

/-! Entry point for the results proved in the accompanying article. -/

-- Include the main classification and fixed-exponent criteria in the build's axiom report.
#print axioms ChemProofs.CPERecovery.CoprimeCubics.identifiable_of_observed_degree
#print axioms ChemProofs.CPERecovery.Octic.ambiguity_of_degree_eight
#print axioms ChemProofs.CPERecovery.Octic.only_pair
#print axioms ChemProofs.CPERecovery.Octic.full_exchange_iff
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.candidate_unique
#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.conductances_unique
#print axioms ChemProofs.CPERecovery.Model.Network.equivalent_iff
#print axioms ChemProofs.CPERecovery.Model.Network.realize
#print axioms ChemProofs.CPERecovery.Model.Network.transfer
#print axioms ChemProofs.CPERecovery.Model.Network.strip
#print axioms ChemProofs.CPERecovery.Model.Network.restore
#print axioms ChemProofs.CPERecovery.Model.Network.degree_nine
#print axioms ChemProofs.CPERecovery.Model.Network.pure_unique
#print axioms ChemProofs.CPERecovery.Model.Network.at_most_two
#print axioms ChemProofs.CPERecovery.Model.Network.attained_shared
#print axioms ChemProofs.CPERecovery.Model.Signal.branch_law
#print axioms ChemProofs.CPERecovery.Model.Signal.faithful
#print axioms ChemProofs.CPERecovery.Model.Signal.cancel_den
#print axioms ChemProofs.CPERecovery.Model.Network.terminal
#print axioms ChemProofs.CPERecovery.Model.Network.impulse_iff
#print axioms ChemProofs.CPERecovery.Model.Network.all_inputs_iff
#print axioms ChemProofs.CPERecovery.Model.Network.trace_iff
#print axioms ChemProofs.CPERecovery.Model.Network.recover_nine
#print axioms ChemProofs.CPERecovery.Model.Network.count_traces
#print axioms ChemProofs.CPERecovery.Model.Network.cover_three
#print axioms ChemProofs.CPERecovery.Model.Network.sort
#print axioms ChemProofs.CPERecovery.Model.Network.visible_three
#print axioms ChemProofs.CPERecovery.Model.Network.exchange_iff
#print axioms ChemProofs.CPERecovery.Model.Network.necessary
#print axioms ChemProofs.CPERecovery.Model.Network.sufficient
#print axioms ChemProofs.CPERecovery.Model.Network.admits_iff
#print axioms ChemProofs.CPERecovery.Model.Network.fixed_exponents
#print axioms ChemProofs.CPERecovery.Model.Network.unique_shifts
#print axioms ChemProofs.CPERecovery.Model.Network.physical_arcs
#print axioms ChemProofs.CPERecovery.Model.Network.half_order_attained
#print axioms ChemProofs.CPERecovery.Model.Network.product_eq
#print axioms ChemProofs.CPERecovery.Model.Network.generated_simple
#print axioms ChemProofs.CPERecovery.Model.Network.repeated_unique
#print axioms ChemProofs.CommonOrderCPE.record_jet
#print axioms ChemProofs.CommonOrderCPE.ratio
#print axioms ChemProofs.CommonOrderCPE.recover_order
#print axioms ChemProofs.CommonOrderCPE.identifiable
#print axioms ChemProofs.CPERecovery.Model.Network.uniform_identifiable
#print axioms ChemProofs.CPERecovery.Model.Network.octic_attained
#print axioms ChemProofs.CPERecovery.Model.Network.trace_sharp
#print axioms ChemProofs.CPERecovery.Model.Network.continuum
#print axioms ChemProofs.CPERecovery.Model.Network.cancelled_unique
#print axioms ChemProofs.CPERecovery.Model.Network.wrong_ratio_unique
#print axioms ChemProofs.CPERecovery.Model.Network.doubled
#print axioms ChemProofs.CPERecovery.Hidden.forced_shared
#print axioms ChemProofs.CPERecovery.Hidden.shared_exists
#print axioms ChemProofs.CPERecovery.Model.Network.match_positive
#print axioms ChemProofs.CPERecovery.Model.Network.cancellation_iff
#print axioms ChemProofs.CPERecovery.Model.Network.Seven.residues
#print axioms ChemProofs.CPERecovery.Model.Network.Seven.reduced
#print axioms ChemProofs.CPERecovery.Model.Network.Seven.simple
#print axioms ChemProofs.CPERecovery.Model.Network.seven_unique
#print axioms ChemProofs.CPERecovery.Model.Network.exhaustive
#print axioms ChemProofs.CPERecovery.Model.Network.exhaustive_three
#print axioms ChemProofs.CPERecovery.Model.Network.octic_iff
#print axioms ChemProofs.CPERecovery.Model.Network.same_poles_different_counts
#print axioms ChemProofs.CPERecovery.Model.Spectrum.entire
#print axioms ChemProofs.CPERecovery.Model.Spectrum.independent
#print axioms ChemProofs.CPERecovery.Model.Spectrum.decomposition
#print axioms ChemProofs.CPERecovery.Model.Spectrum.background_unique
#print axioms ChemProofs.CPERecovery.Model.Spectrum.spectrum_iff
#print axioms ChemProofs.CPERecovery.Model.Spectrum.identify
#print axioms ChemProofs.CPERecovery.Model.Network.unique_pair
#print axioms ChemProofs.CPERecovery.Model.Network.canonical
#print axioms ChemProofs.CPERecovery.Model.Network.record_equivalence
#print axioms ChemProofs.CPERecovery.Model.Spectrum.key_iff
#print axioms ChemProofs.CPERecovery.Model.Spectrum.logistic_comparison
#print axioms ChemProofs.CPERecovery.Model.Network.paired_iff
#print axioms ChemProofs.CPERecovery.Model.Network.paired_arc
