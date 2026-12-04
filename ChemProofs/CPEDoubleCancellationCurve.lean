module

public import ChemProofs.CPESharpCancellationCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Divided differences of the reciprocal GL pole curve and a four-point obstruction. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Collision.DoubleCancellation

noncomputable section

structure Point (x y : ℝ) : Prop where
  lo : 3/2 < x
  hi : x < 3
  law : y*(x-3/2)*(3-x) = x^3

theorem point_of_poles {p j k : ℝ} (hp : 0<p) (hj : 0<j) (hk : 0<k)
    (fit : admissiblePoles p j k) :
    Point (1/j+1/k-1/p) ((1/p)*(1/j)*(1/k)) := by
  obtain ⟨lo,hi,law⟩ := reciprocal_pole_equation hp hj hk fit
  exact ⟨lo,hi,law⟩

def low (x : ℝ) := 1/(x-3/2)
def high (x : ℝ) := 1/(3-x)
def curve (x : ℝ) := -x-9/2+(9/4)*low x+18*high x
def slope (x y : ℝ) := -1-(9/4)*low x*low y+18*high x*high y
def second (x y z : ℝ) := (9/4)*low x*low y*low z+18*high x*high y*high z

theorem Point.value {x y : ℝ} (a : Point x y) : curve x = y := by
  have l := (sub_pos.mpr a.lo).ne'
  have r := (sub_pos.mpr a.hi).ne'
  have ll : low x*(x-3/2)=1 := div_mul_cancel₀ 1 l
  have rr : high x*(3-x)=1 := div_mul_cancel₀ 1 r
  apply mul_right_cancel₀ (mul_ne_zero l r)
  unfold curve
  linear_combination (9/4)*(3-x)*ll+18*(x-3/2)*rr-a.law

theorem Point.big {x y : ℝ} (a : Point x y) : x^3 < y := by
  have l := sub_pos.mpr a.lo
  have r := sub_pos.mpr a.hi
  have hx : 0<x := by linarith [a.lo]
  have hy : 0<y := by
    have : 0 < y*((x-3/2)*(3-x)) := by rw [← mul_assoc,a.law]; positivity
    exact pos_of_mul_pos_left this (mul_pos l r).le
  have below : (x-3/2)*(3-x) < 1 := by nlinarith only [sq_nonneg (x-9/4)]
  calc x^3 = y*((x-3/2)*(3-x)) := by rw [← mul_assoc,a.law]
       _ < y*1 := mul_lt_mul_of_pos_left below hy
       _ = y := mul_one _

theorem Point.lower {x y : ℝ} (p : Point x y) : 27/2 < y := by
  have ht : 0≤(x-2)^2*(x+4) := mul_nonneg (sq_nonneg _) (by linarith [p.lo])
  have bound : (27/2)*((x-3/2)*(3-x)) < x^3 := by
    nlinarith only [ht,sq_nonneg (x-65/36)]
  have eqy : y*((x-3/2)*(3-x))=x^3 := by rw [← mul_assoc,p.law]
  rw [← eqy] at bound
  by_contra! small
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right small
    (mul_pos (sub_pos.mpr p.lo) (sub_pos.mpr p.hi)).le)) bound

private theorem reciprocal_diff {a b : ℝ} (ha : a≠0) (hb : b≠0) :
    1/b-1/a = (a-b)*(1/a)*(1/b) := by
  field_simp [ha,hb]

private theorem low_diff {x y : ℝ} (xl : 3/2<x) (yl : 3/2<y) :
    low y-low x = -(y-x)*low x*low y := by
  unfold low
  rw [reciprocal_diff (sub_pos.mpr xl).ne' (sub_pos.mpr yl).ne']
  ring

private theorem high_diff {x y : ℝ} (xr : x<3) (yr : y<3) :
    high y-high x = (y-x)*high x*high y := by
  unfold high
  rw [reciprocal_diff (sub_pos.mpr xr).ne' (sub_pos.mpr yr).ne']
  ring

theorem chord {x y u v : ℝ} (a : Point x u) (b : Point y v) :
    v-u = (y-x)*slope x y := by
  rw [← a.value,← b.value]
  unfold curve slope
  linear_combination (9/4)*low_diff a.lo b.lo+18*high_diff a.hi b.hi

theorem step {x y z u v : ℝ} (a : Point x u) (b : Point z v) :
    slope y z - slope x y = (z-x)*second x y z := by
  unfold slope second
  linear_combination -(9/4)*low y*low_diff a.lo b.lo+18*high y*high_diff a.hi b.hi

private theorem low_pos {x y : ℝ} (a : Point x y) : 0<low x :=
  one_div_pos.mpr (sub_pos.mpr a.lo)
private theorem high_pos {x y : ℝ} (a : Point x y) : 0<high x :=
  one_div_pos.mpr (sub_pos.mpr a.hi)

theorem second_gt_value {x y z u v w : ℝ} (a : Point x u) (b : Point y v) (c : Point z w) :
    (4/9)*u < second x y z := by
  have ll {i j : ℝ} (p : Point i j) : 2/3 < low i := by
    unfold low
    apply (lt_div_iff₀ (sub_pos.mpr p.lo)).mpr
    linarith [p.hi]
  have rr {i j : ℝ} (p : Point i j) : 2/3 < high i := by
    unfold high
    apply (lt_div_iff₀ (sub_pos.mpr p.hi)).mpr
    linarith [p.lo]
  have l : 4/9 < low y*low z := by
    calc (4/9:ℝ) = (2/3)*(2/3) := by norm_num
         _ < (2/3)*low z := mul_lt_mul_of_pos_left (ll c) (by norm_num)
         _ ≤ low y*low z := mul_le_mul_of_nonneg_right (ll b).le (low_pos c).le
  have r : 4/9 < high y*high z := by
    calc (4/9:ℝ) = (2/3)*(2/3) := by norm_num
         _ < (2/3)*high z := mul_lt_mul_of_pos_left (rr c) (by norm_num)
         _ ≤ high y*high z := mul_le_mul_of_nonneg_right (rr b).le (high_pos c).le
  rw [← a.value]
  unfold curve second
  nlinarith only [mul_pos (low_pos a) (sub_pos.mpr l),
    mul_pos (high_pos a) (sub_pos.mpr r),a.lo]

private theorem prod_le_cube {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (a+b-2*c)) (show 0≤4*(a+b)+c by positivity),
    mul_nonneg hc (sq_nonneg (a-b))]

theorem second_gt_eighteen {x y z u v w : ℝ} (a : Point x u) (b : Point y v) (c : Point z w) :
    18 < second x y z := by
  have xl := sub_pos.mpr a.lo
  have yl := sub_pos.mpr b.lo
  have zl := sub_pos.mpr c.lo
  have xr := sub_pos.mpr a.hi
  have yr := sub_pos.mpr b.hi
  have zr := sub_pos.mpr c.hi
  have lt : (9/4)*low x*low y*low z = (9/4)/((x-3/2)*(y-3/2)*(z-3/2)) := by
    unfold low
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have rt : 18*high x*high y*high z = 18/((3-x)*(3-y)*(3-z)) := by
    unfold high
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  unfold second
  rw [lt,rt]
  by_cases h : x+y+z≤6
  · have c3 := pow_le_pow_left₀ (show 0≤(x-3/2)+(y-3/2)+(z-3/2) by linarith)
      (show (x-3/2)+(y-3/2)+(z-3/2)≤3/2 by linarith) 3
    have k : 18≤(9/4)/((x-3/2)*(y-3/2)*(z-3/2)) := by
      apply (le_div_iff₀ (mul_pos (mul_pos xl yl) zl)).mpr
      linarith only [(prod_le_cube xl.le yl.le zl.le).trans c3]
    linarith only [k,show 0<18/((3-x)*(3-y)*(3-z)) by positivity]
  · have c3 := pow_le_pow_left₀ (show 0≤(3-x)+(3-y)+(3-z) by linarith)
      (show (3-x)+(3-y)+(3-z)≤3 by linarith) 3
    have k : 18≤18/((3-x)*(3-y)*(3-z)) := by
      apply (le_div_iff₀ (mul_pos (mul_pos xr yr) zr)).mpr
      linarith only [(prod_le_cube xr.le yr.le zr.le).trans c3]
    linarith only [k,show 0<(9/4)/((x-3/2)*(y-3/2)*(z-3/2)) by positivity]

end
end ChemProofs.CPERecovery.Collision.DoubleCancellation
