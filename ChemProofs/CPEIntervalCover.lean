module

public import ChemProofs.CPEIntervalRectangle

/-! Each hexadecimal digit is either a split (zero) or the proposed reason
    for accepting one rectangle. The kernel checks the reason and proves
    coverage of the real domain by induction, irrespective of the generator. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert

def checkTree (accept : Rect → ℕ → Bool) : ℕ → Rect → ℕ → Bool × ℕ
  | 0,r,code => (decide (0<code%16) && accept r (code%16),code/16)
  | n+1,r,code =>
    if code=0 then (false,0)
    else if code%16=0 then
      let l := checkTree accept n r.children.1 (code/16)
      let h := checkTree accept n r.children.2 l.2
      (l.1 && h.1,h.2)
    else (accept r (code%16),code/16)

theorem checked_tree {accept : Rect → ℕ → Bool} {Q : ℝ → ℝ → Prop}
    (leaf : ∀ r k, accept r k=true → ∀ c x, r.Holds c x → Q c x)
    {depth code : ℕ} {r : Rect} (ok : (checkTree accept depth r code).1=true)
    {c x : ℝ} (h : r.Holds c x) : Q c x := by
  induction depth generalizing r code with
  | zero => exact leaf r _ (Bool.and_eq_true_iff.mp ok).2 c x h
  | succ n ih =>
    by_cases empty : code=0
    · simp [checkTree,empty] at ok
    simp only [checkTree,empty,if_false] at ok
    by_cases split : code%16=0
    · simp only [split,if_true,Bool.and_eq_true_iff] at ok
      exact (holds_child h).elim (ih ok.1) (ih ok.2)
    · exact leaf r _ (by simpa only [split,if_false] using ok) c x h

/-- Separate top-level pieces can be checked and cached independently. -/
def piece : ℕ → ℕ → Rect → Rect
  | 0,_,r => r
  | n+1,i,r => piece n (i/2) (if i%2=0 then r.children.1 else r.children.2)

theorem in_piece (n : ℕ) {r : Rect} {c x : ℝ} (h : r.Holds c x) :
    ∃ i < 2^n, (piece n i r).Holds c x := by
  induction n generalizing r with
  | zero => exact ⟨0,by decide,h⟩
  | succ n ih =>
    rcases holds_child h with l|q
    · obtain ⟨i,hi,here⟩ := ih l
      refine ⟨2*i,by rw [pow_succ]; omega,?_⟩
      simpa only [piece,show 2*i%2=0 by omega,if_true,show 2*i/2=i by omega] using here
    · obtain ⟨i,hi,here⟩ := ih q
      refine ⟨2*i+1,by rw [pow_succ]; omega,?_⟩
      simpa only [piece,show ¬(2*i+1)%2=0 by omega,if_false,show (2*i+1)/2=i by omega] using here

end ChemProofs.CPERecovery.Cert
