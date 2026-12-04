module

public import ChemProofs.CPEOcticNarrowCells
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace ChemProofs.CPERecovery.Cert

def cellBlock (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => cellBlock start n && narrowCheck (start+n)

private theorem in_cellBlock {a n : ℕ} (ok : cellBlock a n=true) {r : ℕ} (bound : r<n) :
    narrowCheck (a+r)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ bound) with h|h
    · exact ih lo h
    · simpa only [h] using hi

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
private theorem block_checked (k : ℕ) (hk : k<25) : cellBlock (25*k) 25=true := by
  interval_cases k <;> decide +kernel

theorem all_narrow_cells (i : ℕ) (hi : i<625) : narrowCheck i=true := by
  have h := in_cellBlock (block_checked (i/25) (by omega)) (Nat.mod_lt i (by decide : 0<25))
  rwa [show 25*(i/25)+i%25=i by omega] at h

end ChemProofs.CPERecovery.Cert
