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
