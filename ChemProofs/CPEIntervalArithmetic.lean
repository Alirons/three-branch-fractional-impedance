module

public import ChemProofs.CPEIntervalEnclosure
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Signed fixed-point interval arithmetic for the octic certificates. Every
    computation used below has an interpretation over the actual real numbers. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert

def grid : ℤ := 10000000000000000
abbrev scale : ℝ := (grid : ℝ)
theorem scale_pos : 0<scale := by norm_num [grid]
theorem grid_pos : 0<grid := by decide

structure Span where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq, Inhabited

namespace Span
def Holds (a : Span) (x : ℝ) : Prop := (a.lo:ℝ) ≤ x*scale ∧ x*scale ≤ (a.hi:ℝ)
def point (n : ℤ) : Span := ⟨n*grid,n*grid⟩
def add (a b : Span) : Span := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Span) : Span := ⟨-a.hi,-a.lo⟩
def sub (a b : Span) : Span := ⟨a.lo-b.hi,a.hi-b.lo⟩
def up (n d : ℤ) := -((-n)/d)
def mul (a b : Span) : Span :=
  let ll := a.lo*b.lo; let lh := a.lo*b.hi
  let hl := a.hi*b.lo; let hh := a.hi*b.hi
  ⟨min (min ll lh) (min hl hh) / grid,up (max (max ll lh) (max hl hh)) grid⟩
def posInv (a : Span) : Span := ⟨(grid*grid)/a.hi,up (grid*grid) a.lo⟩
def inv (a : Span) : Span := if 0<a.lo then posInv a else neg (posInv (neg a))
def apart (a : Span) := decide (0<a.lo ∨ a.hi<0)
def div (a b : Span) := mul a (inv b)
def root (a : Span) : Span :=
  ⟨(a.lo*grid).toNat.sqrt,(a.hi*grid).toNat.sqrt+1⟩
/-- The integer square-root routine only proposes endpoints. Squaring checks them. -/
def rootOK (a : Span) : Bool :=
  let r := a.root
  decide (0<a.lo ∧ 0<r.lo ∧ 0≤r.hi ∧ r.lo*r.lo≤a.lo*grid ∧ a.hi*grid≤r.hi*r.hi)

theorem atPoint (n : ℤ) : (point n).Holds (n:ℝ) := by simp [point,Holds]

theorem contains_add {a b : Span} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (add a b).Holds (x+y) := by
  obtain ⟨xl,xu⟩ := hx; obtain ⟨yl,yu⟩ := hy
  simp only [Holds,add,Int.cast_add,add_mul]
  exact ⟨add_le_add xl yl,add_le_add xu yu⟩

theorem contains_neg {a : Span} {x : ℝ} (hx : a.Holds x) : a.neg.Holds (-x) := by
  simpa [neg,Holds] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

theorem contains_sub {a b : Span} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (sub a b).Holds (x-y) := by
  simp only [Holds,sub,Int.cast_sub,sub_mul]
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

private theorem roundLower (n d : ℤ) (hd : 0<d) : ((n/d : ℤ):ℝ)*(d:ℝ)≤(n:ℝ) := by
  exact_mod_cast Int.ediv_mul_le n hd.ne'

private theorem roundUpper (n d : ℤ) (hd : 0<d) : (n:ℝ)≤(up n d:ℝ)*(d:ℝ) := by
  have h := roundLower (-n) d hd
  simp only [up,Int.cast_neg,neg_mul]
  simpa only [Int.cast_neg,neg_neg] using neg_le_neg h

private theorem corners {l h a b c d x y : ℝ} (hx : a≤x ∧ x≤b) (hy : c≤y ∧ y≤d)
    (ac : l≤a*c ∧ a*c≤h) (ad : l≤a*d ∧ a*d≤h)
    (bc : l≤b*c ∧ b*c≤h) (bd : l≤b*d ∧ b*d≤h) : l≤x*y ∧ x*y≤h := by
  have fix (p : ℝ) (pc : l≤p*c ∧ p*c≤h) (pd : l≤p*d ∧ p*d≤h) : l≤p*y ∧ p*y≤h := by
    rcases le_total 0 p with hp|hp
    · exact ⟨pc.1.trans (mul_le_mul_of_nonneg_left hy.1 hp),(mul_le_mul_of_nonneg_left hy.2 hp).trans pd.2⟩
    · exact ⟨pd.1.trans (mul_le_mul_of_nonpos_left hy.2 hp),(mul_le_mul_of_nonpos_left hy.1 hp).trans pc.2⟩
  rcases le_total 0 y with hp|hp
  · exact ⟨(fix a ac ad).1.trans (mul_le_mul_of_nonneg_right hx.1 hp),
      (mul_le_mul_of_nonneg_right hx.2 hp).trans (fix b bc bd).2⟩
  · exact ⟨(fix b bc bd).1.trans (mul_le_mul_of_nonpos_right hx.2 hp),
      (mul_le_mul_of_nonpos_right hx.1 hp).trans (fix a ac ad).2⟩

theorem contains_mul {a b : Span} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (mul a b).Holds (x*y) := by
  let ll := a.lo*b.lo; let lh := a.lo*b.hi; let hl := a.hi*b.lo; let hh := a.hi*b.hi
  let l := min (min ll lh) (min hl hh)
  let h := max (max ll lh) (max hl hh)
  have bounds : (l:ℝ)≤(x*scale)*(y*scale) ∧ (x*scale)*(y*scale)≤(h:ℝ) := by
    apply corners hx hy
    · exact_mod_cast And.intro (show l≤ll by simp [l]) (show ll≤h by simp [h])
    · exact_mod_cast And.intro (show l≤lh by simp [l]) (show lh≤h by simp [h])
    · exact_mod_cast And.intro (show l≤hl by simp [l]) (show hl≤h by simp [h])
    · exact_mod_cast And.intro (show l≤hh by simp [l]) (show hh≤h by simp [h])
  have id : (x*scale)*(y*scale)=(x*y*scale)*scale := by ring
  rw [id] at bounds
  exact ⟨(le_of_not_gt fun e => (not_lt_of_ge ((roundLower l grid grid_pos).trans bounds.1))
    (mul_lt_mul_of_pos_right e scale_pos)),
    (le_of_not_gt fun e => (not_lt_of_ge (bounds.2.trans (roundUpper h grid grid_pos)))
    (mul_lt_mul_of_pos_right e scale_pos))⟩

theorem positive {a : Span} {x : ℝ} (hx : a.Holds x) (h : 0<a.lo) : 0<x :=
  pos_of_mul_pos_left ((show (0:ℝ)<a.lo by exact_mod_cast h).trans_le hx.1) scale_pos.le

theorem nonzero {a : Span} {x : ℝ} (hx : a.Holds x) (h : a.apart=true) : x≠0 := by
  rcases of_decide_eq_true h with h|h
  · exact (positive hx h).ne'
  · intro e; subst x
    have hh : (a.hi:ℝ)<0 := by exact_mod_cast h
    simpa using (hx.2.trans_lt hh)

private theorem contains_posInv {a : Span} {x : ℝ} (hx : a.Holds x) (ha : 0<a.lo) :
    a.posInv.Holds (1/x) := by
  have xp := positive hx ha
  have u := mul_pos xp scale_pos
  have hi : 0<a.hi := by exact_mod_cast (u.trans_le hx.2)
  have lo' : (0:ℝ)<a.lo := by exact_mod_cast ha
  have hi' : (0:ℝ)<a.hi := by exact_mod_cast hi
  have l := (le_div_iff₀ hi').mpr (roundLower (grid*grid) a.hi hi)
  have r := (div_le_iff₀ lo').mpr (roundUpper (grid*grid) a.lo ha)
  push_cast at l r
  have mid : (scale*scale)/(x*scale)=(1/x)*scale := by field_simp [xp.ne',scale_pos.ne']
  constructor
  · exact l.trans ((div_le_div_of_nonneg_left (mul_nonneg scale_pos.le scale_pos.le) u hx.2).trans_eq mid)
  · exact mid.symm.le.trans ((div_le_div_of_nonneg_left (mul_nonneg scale_pos.le scale_pos.le) lo' hx.1).trans r)

theorem contains_inv {a : Span} {x : ℝ} (hx : a.Holds x) (ha : a.apart=true) :
    a.inv.Holds (1/x) := by
  unfold inv
  split
  · exact contains_posInv hx ‹_›
  · have hn : a.hi<0 := (of_decide_eq_true ha : 0<a.lo ∨ a.hi<0).resolve_left ‹_›
    have hh := contains_posInv (contains_neg hx) (show 0<a.neg.lo by simpa [neg] using hn)
    simpa only [one_div,inv_neg,neg_neg] using contains_neg hh

theorem contains_div {a b : Span} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (ok : b.apart=true) : (div a b).Holds (x/y) := by
  unfold div
  simpa only [div_eq_mul_inv,one_mul] using contains_mul hx (contains_inv hy ok)

theorem contains_root {a : Span} {x : ℝ} (hx : a.Holds x) (ha : a.rootOK=true) :
    0<x ∧ 0<a.root.lo ∧ a.root.Holds (Real.sqrt x) := by
  obtain ⟨hl,rl,ru,low,high⟩ := (of_decide_eq_true ha :
    0<a.lo ∧ 0<a.root.lo ∧ 0≤a.root.hi ∧ a.root.lo*a.root.lo≤a.lo*grid ∧ a.hi*grid≤a.root.hi*a.root.hi)
  have xx := positive hx hl
  have sq : (Real.sqrt x*scale)^2=x*scale*scale := by rw [mul_pow,Real.sq_sqrt xx.le]; ring
  have lower : (a.root.lo:ℝ)*(a.root.lo:ℝ)≤(a.lo:ℝ)*scale := by exact_mod_cast low
  have upper : (a.hi:ℝ)*scale≤(a.root.hi:ℝ)*(a.root.hi:ℝ) := by exact_mod_cast high
  have rr : (0:ℝ) ≤ a.root.hi := by exact_mod_cast ru
  have xr := mul_nonneg (Real.sqrt_nonneg x) scale_pos.le
  refine ⟨xx,rl,?_,?_⟩
  · by_contra! h
    have h' := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (xr.trans_lt h) xr)
    nlinarith only [lower.trans (mul_le_mul_of_nonneg_right hx.1 scale_pos.le),sq,h']
  · by_contra! h
    have h' := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (rr.trans_lt h) rr)
    nlinarith only [(mul_le_mul_of_nonneg_right hx.2 scale_pos.le).trans upper,sq,h']

end Span
end ChemProofs.CPERecovery.Cert
