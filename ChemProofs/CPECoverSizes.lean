module

public import ChemProofs.CPEOcticGlobalChecks

/-! Appendix B. Read exactly one complete binary tree per tile. A zero
    hexadecimal digit is a split. Every nonzero digit is a leaf. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Cert

private def treeSize : ℕ → ℕ → ℕ × ℕ
  | 0,code => (0,code)
  | n+1,code =>
    if code=0 then (0,0)
    else if code%16=0 then
      let l := treeSize n (code/16)
      let r := treeSize n l.2
      (if l.1=0 || r.1=0 then 0 else l.1+r.1,r.2)
    else (1,code/16)

def leafCount (i : ℕ) : ℕ :=
  let r := treeSize 48 (tileCode i)
  if r.2=0 then r.1 else 0

/-- The second coordinate rejects truncated trees and trailing digits. -/
def countBlock (i : ℕ) : ℕ → ℕ × Bool
  | 0 => (0,true)
  | k+1 =>
    let rest := countBlock i k
    let n := leafCount (i+k)
    (rest.1+n,rest.2 && decide (0<n))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem cover_sizes :
    countBlock 0 266=(2288,true) ∧ countBlock 266 64=(128,true) ∧
    countBlock 330 6=(26,true) ∧ countBlock 336 6=(23,true) := by
  decide +kernel

end ChemProofs.CPERecovery.Cert
