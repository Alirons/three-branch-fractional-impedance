module

public import ChemProofs.CPEOcticSections

@[expose] public section
namespace ChemProofs.CPERecovery.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 1800000

theorem half_section : HalfSection := half_section_of_check (by decide +kernel)
theorem left_section : LeftSection := left_section_of_check (by decide +kernel)

end ChemProofs.CPERecovery.Cert

#print axioms ChemProofs.CPERecovery.Cert.half_section
#print axioms ChemProofs.CPERecovery.Cert.left_section
