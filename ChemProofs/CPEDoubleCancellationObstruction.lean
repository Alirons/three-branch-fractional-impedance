module

public import ChemProofs.CPEDoubleCancellationCurve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four ordered GL points with a steeper outer chord force a negative affine slope. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Collision.DoubleCancellation

noncomputable section

private def lin (a b x : ℝ) := a*x+b
private def quad (a b c x : ℝ) := lin a b x*x+c
private def cub (a b c d x : ℝ) := quad a b c x*x+d
private def quart (a b c d e x : ℝ) := cub a b c d x*x+e

private theorem four_roots {A B C D E a b c d : ℝ}
    (ab : a<b) (bc : b<c) (cd : c<d)
    (ra : quart A B C D E a=0) (rb : quart A B C D E b=0)
    (rc : quart A B C D E c=0) (rd : quart A B C D E d=0) (x : ℝ) :
    quart A B C D E x=A*((x-a)*(x-b))*((x-c)*(x-d)) := by
  let B₁ := lin A B a
  let C₁ := quad A B C a
  let D₁ := cub A B C D a
  have f₁ (t : ℝ) : quart A B C D E t=(t-a)*cub A B₁ C₁ D₁ t := by
    dsimp [quart,cub,quad,lin,B₁,C₁,D₁] at *
    linear_combination ra
  have zb := (mul_eq_zero.mp ((f₁ b).symm.trans rb)).resolve_left (sub_pos.mpr ab).ne'
  have zc := (mul_eq_zero.mp ((f₁ c).symm.trans rc)).resolve_left (sub_pos.mpr (ab.trans bc)).ne'
  have zd := (mul_eq_zero.mp ((f₁ d).symm.trans rd)).resolve_left (sub_pos.mpr (ab.trans (bc.trans cd))).ne'
  let B₂ := lin A B₁ b
  let C₂ := quad A B₁ C₁ b
  have f₂ (t : ℝ) : cub A B₁ C₁ D₁ t=(t-b)*quad A B₂ C₂ t := by
    dsimp [cub,quad,lin,B₂,C₂] at zb ⊢
    linear_combination zb
  have zc' := (mul_eq_zero.mp ((f₂ c).symm.trans zc)).resolve_left (sub_pos.mpr bc).ne'
  have zd' := (mul_eq_zero.mp ((f₂ d).symm.trans zd)).resolve_left (sub_pos.mpr (bc.trans cd)).ne'
  have f₃ (t : ℝ) : quad A B₂ C₂ t=(t-c)*lin A (lin A B₂ c) t := by
    dsimp [quad,lin] at zc' ⊢
    linear_combination zc'
  have zd'' := (mul_eq_zero.mp ((f₃ d).symm.trans zd')).resolve_left (sub_pos.mpr cd).ne'
  rw [f₁,f₂,f₃]
  unfold lin at zd'' ⊢
  linear_combination (x-a)*(x-b)*(x-c)*zd''

private theorem pole_to_left {a b c d ya yb yc yd s lam m n : ℝ}
    (pa : Point a ya) (pb : Point b yb) (pc : Point c yc) (pd : Point d yd)
    (ab : a<b) (bc : b<c) (cd : c<d) (hl : -1≤lam)
    (ga : (a-s)*(ya-lam*a-m)=n) (gb : (b-s)*(yb-lam*b-m)=n)
    (gc : (c-s)*(yc-lam*c-m)=n) (gd : (d-s)*(yd-lam*d-m)=n) : s≤3/2 := by
  let j := m-lam*s
  let k := n-m*s
  let poly := quart (1+lam) (j-s-(9/2)*lam) (k-(9/2)*j+(9/2)*lam) ((9/2)*(j-k)) ((9/2)*k)
  have formula (x : ℝ) : poly x=(x-s)*x^3-((lam*x+m)*(x-s)+n)*(x-3/2)*(3-x) := by
    dsimp [poly,quart,cub,quad,lin,j,k]
    ring
  have root {x y : ℝ} (p : Point x y) (g : (x-s)*(y-lam*x-m)=n) : poly x=0 := by
    rw [formula]
    linear_combination -(x-s)*p.law+(x-3/2)*(3-x)*g
  have val := four_roots ab bc cd (root pa ga) (root pb gb) (root pc gc) (root pd gd) (3/2)
  change poly (3/2) = _ at val
  rw [formula] at val
  have pos : 0 ≤ (1+lam)*((3/2-a)*(3/2-b))*((3/2-c)*(3/2-d)) :=
    mul_nonneg (mul_nonneg (by linarith)
      (mul_pos_of_neg_of_neg (sub_neg.mpr pa.lo) (sub_neg.mpr pb.lo)).le)
      (mul_pos_of_neg_of_neg (sub_neg.mpr pc.lo) (sub_neg.mpr pd.lo)).le
  linarith only [val,pos]

private theorem rational_chord {a b ya yb s lam m n : ℝ} (pa : Point a ya) (pb : Point b yb)
    (sa : s<a) (ab : a<b) (ga : (a-s)*(ya-lam*a-m)=n) (gb : (b-s)*(yb-lam*b-m)=n) :
    slope a b=lam-n/((a-s)*(b-s)) := by
  have sb := sa.trans ab
  have da := sub_pos.mpr sa
  have db := sub_pos.mpr sb
  have dc := sub_pos.mpr ab
  have diff := chord pa pb
  apply (mul_left_cancel₀ dc.ne')
  rw [← diff]
  field_simp [da.ne',db.ne']
  linear_combination (a-s)*gb-(b-s)*ga

/-- A common affine-plus-one-pole fit to the four physical curve values has slope below -1. -/
theorem four_point_slope {a b c d ya yb yc yd s lam m n : ℝ}
    (pa : Point a ya) (pb : Point b yb) (pc : Point c yc) (pd : Point d yd)
    (ab : a<b) (bc : b<c) (cd : c<d) (wide : d-c<b-a)
    (outer : slope b c<slope a d)
    (ga : (a-s)*(ya-lam*a-m)=n) (gb : (b-s)*(yb-lam*b-m)=n)
    (gc : (c-s)*(yc-lam*c-m)=n) (gd : (d-s)*(yd-lam*d-m)=n) : lam < -1 := by
  by_contra! hl
  have sa := (pole_to_left pa pb pc pd ab bc cd hl ga gb gc gd).trans_lt pa.lo
  have sb := sa.trans ab
  have sc := sb.trans bc
  have sd := sc.trans cd
  have grow := step (y:=b) pa pc
  have strong := second_gt_eighteen pa pb pc
  have inc : slope a b < slope b c := by
    have := mul_pos (sub_pos.mpr (ab.trans bc)) (show 0<second a b c by linarith)
    linarith
  rw [rational_chord pa pb sa ab ga gb,rational_chord pb pc sb bc gb gc] at inc
  have cmp : n/((b-s)*(c-s)) < n/((a-s)*(b-s)) := by linarith only [inc]
  have den := mul_pos (sub_pos.mpr sb) (sub_pos.mpr sc)
  have p := (div_lt_div_iff₀ den (mul_pos (sub_pos.mpr sa) (sub_pos.mpr sb))).mp cmp
  have npos : 0<n := by
    apply pos_of_mul_pos_left (b := (b-s)*(c-a)) _ (mul_pos (sub_pos.mpr sb) (sub_pos.mpr (ab.trans bc))).le
    nlinarith only [p]
  have gap : (a-s)*(d-s)<(b-s)*(c-s) := by
    nlinarith only [mul_pos (sub_pos.mpr wide) (sub_pos.mpr sc),
      mul_pos (sub_pos.mpr cd) (sub_pos.mpr (ab.trans bc))]
  have rev := div_lt_div_of_pos_left npos (mul_pos (sub_pos.mpr sa) (sub_pos.mpr sd)) gap
  rw [rational_chord pb pc sb bc gb gc,
    rational_chord pa pd sa (ab.trans (bc.trans cd)) ga gd] at outer
  linarith only [outer,rev]

end
end ChemProofs.CPERecovery.Collision.DoubleCancellation
