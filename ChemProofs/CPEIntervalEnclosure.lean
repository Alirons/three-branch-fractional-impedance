module

public import ChemProofs.CPECollisionData
import Mathlib.Tactic.NormNum

/-! Rational enclosures used by the GL existence certificates. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Enclosure
noncomputable section

structure Box where
  lo : ℚ
  hi : ℚ
  deriving Inhabited

def Box.Holds (b : Box) (x : ℝ) : Prop := (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)
def scaled (lo hi : ℤ) : Box :=
  ⟨(lo:ℚ)/10000000000000000, (hi:ℚ)/10000000000000000⟩

theorem literal (b : Box) (q : ℚ) (h : b.lo ≤ q ∧ q ≤ b.hi) : b.Holds (q:ℝ) :=
  ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem boundAdd {a b out : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (h : out.lo ≤ a.lo+b.lo ∧ a.hi+b.hi ≤ out.hi) : out.Holds (x+y) := by
  have hl : (out.lo:ℝ) ≤ (a.lo:ℝ)+(b.lo:ℝ) := by exact_mod_cast h.1
  have hu : (a.hi:ℝ)+(b.hi:ℝ) ≤ (out.hi:ℝ) := by exact_mod_cast h.2
  exact ⟨hl.trans (add_le_add hx.1 hy.1), (add_le_add hx.2 hy.2).trans hu⟩

theorem boundSub {a b out : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (h : out.lo ≤ a.lo-b.hi ∧ a.hi-b.lo ≤ out.hi) : out.Holds (x-y) := by
  have hl : (out.lo:ℝ) ≤ (a.lo:ℝ)-(b.hi:ℝ) := by exact_mod_cast h.1
  have hu : (a.hi:ℝ)-(b.lo:ℝ) ≤ (out.hi:ℝ) := by exact_mod_cast h.2
  exact ⟨hl.trans (sub_le_sub hx.1 hy.2), (sub_le_sub hx.2 hy.1).trans hu⟩

theorem boundMul {a b out : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (h : 0 ≤ a.lo ∧ 0 ≤ b.lo ∧ out.lo ≤ a.lo*b.lo ∧ a.hi*b.hi ≤ out.hi) :
    out.Holds (x*y) := by
  obtain ⟨ha,hb,hl,hu⟩ := h
  have pa : (0:ℝ) ≤ a.lo := by exact_mod_cast ha
  have pb : (0:ℝ) ≤ b.lo := by exact_mod_cast hb
  have l : (out.lo:ℝ) ≤ (a.lo:ℝ)*(b.lo:ℝ) := by exact_mod_cast hl
  have u : (a.hi:ℝ)*(b.hi:ℝ) ≤ (out.hi:ℝ) := by exact_mod_cast hu
  exact ⟨l.trans (mul_le_mul hx.1 hy.1 pb (pa.trans hx.1)),
    (mul_le_mul hx.2 hy.2 (pb.trans hy.1) (pa.trans (hx.1.trans hx.2))).trans u⟩

theorem boundDiv {a b out : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (h : 0 < b.lo ∧ 0 ≤ out.lo ∧ 0 ≤ out.hi ∧ out.lo*b.hi ≤ a.lo ∧ a.hi ≤ out.hi*b.lo) :
    out.Holds (x/y) := by
  obtain ⟨hb,hl,hu,h₁,h₂⟩ := h
  have py : 0 < y := (show (0:ℝ) < b.lo by exact_mod_cast hb).trans_le hy.1
  have l : (out.lo:ℝ)*(b.hi:ℝ) ≤ a.lo := by exact_mod_cast h₁
  have u : (a.hi:ℝ) ≤ (out.hi:ℝ)*(b.lo:ℝ) := by exact_mod_cast h₂
  exact ⟨(le_div_iff₀ py).2 ((mul_le_mul_of_nonneg_left hy.2 (by exact_mod_cast hl)).trans
      (l.trans hx.1)), (div_le_iff₀ py).2 (hx.2.trans (u.trans
      (mul_le_mul_of_nonneg_left hy.1 (by exact_mod_cast hu))))⟩

theorem boundSqrt {a out : Box} {x : ℝ} (hx : a.Holds x)
    (h : 0 ≤ out.hi ∧ out.lo^2 ≤ a.lo ∧ a.hi ≤ out.hi^2) :
    out.Holds (Real.sqrt x) := by
  have l : (out.lo:ℝ)^2 ≤ (a.lo:ℝ) := by exact_mod_cast h.2.1
  have u : (a.hi:ℝ) ≤ (out.hi:ℝ)^2 := by exact_mod_cast h.2.2
  exact ⟨Real.le_sqrt_of_sq_le (l.trans hx.1),
    Real.sqrt_le_iff.2 ⟨by exact_mod_cast h.1,hx.2.trans u⟩⟩

theorem loosen {b : Box} {x : ℝ} (h : b.Holds x) (l u : ℚ)
    (ok : l < b.lo ∧ b.hi < u) : (l:ℝ) < x ∧ x < (u:ℝ) := by
  exact ⟨(show (l:ℝ) < (b.lo:ℝ) by exact_mod_cast ok.1).trans_le h.1,
         h.2.trans_lt (show (b.hi:ℝ) < (u:ℝ) by exact_mod_cast ok.2)⟩

end
end ChemProofs.CPERecovery.Enclosure
