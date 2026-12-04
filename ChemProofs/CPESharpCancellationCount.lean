module

public import ChemProofs.CPECollisionData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pole triples for the two resistive branches at memory length two. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Collision

noncomputable section

/-- Coefficient compatibility is necessary even before imposing positive conductance. -/
def admissiblePoles (p j k : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ a < 1 ∧ Compatible a p j k

theorem compatible_of_factor (A : Branch) {p j k : ℝ}
    (factor : ∀ z : ℝ, A.val z = (z-p)*(z+j)*(z+k)) : Compatible A.a p j k := by
  have atZero := factor 0
  have atOne := factor 1
  have atNeg := factor (-1)
  unfold Branch.val at atZero atOne atNeg
  constructor
  · change A.v = p*(j+k)-j*k
    linear_combination (atNeg-atOne)/2
  · calc
      w A.a = A.w := by unfold w v Branch.w Branch.v; ring
      _ = p*j*k := by linear_combination -atZero

theorem admissiblePoles_of_factor (A : Branch) {p j k : ℝ}
    (factor : ∀ z : ℝ, A.val z = (z-p)*(z+j)*(z+k)) : admissiblePoles p j k :=
  ⟨A.a,A.ha,A.ha',compatible_of_factor A factor⟩

private def coord (p j k : ℝ) := 1/j + 1/k - 1/p
private def curve (x : ℝ) := -x - 9/2 + (9/2)/(2*x-3) + 18/(3-x)
private def secant (x y : ℝ) := -1 - 9/((2*x-3)*(2*y-3)) + 18/((3-x)*(3-y))

private theorem curve_at_order {a : ℝ} (ha : 0<a) (ha' : a<1) :
    curve (3/(2-a)) = 1/w a := by
  have h : 0 < 2-a := by linarith
  have hl : 2*(3/(2-a))-3 = 3*a/(2-a) := by field_simp [h.ne']; ring
  have hr : 3-3/(2-a) = 3*(1-a)/(2-a) := by field_simp [h.ne']; ring
  unfold curve
  rw [hl,hr]
  unfold w v
  field_simp [h.ne',ha.ne',(sub_pos.mpr ha').ne']
  ring

theorem coordinate_of_compatible {a p j k : ℝ} (hp : 0<p) (hj : 0<j) (hk : 0<k)
    (ha' : a<1) (fit : Compatible a p j k) : 1/j+1/k-1/p=3/(2-a) := by
  obtain ⟨hv,hw⟩ := fit
  have hwa : 0 < w a := by rw [hw]; positivity
  have hwv : (2-a)*v a = 3*w a := by unfold w; ring
  have obs : coord p j k * w a = v a := by
    rw [hw,hv]
    unfold coord
    field_simp [hp.ne',hj.ne',hk.ne']
    ring
  have prod : (coord p j k * (2-a)-3)*w a = 0 := by
    linear_combination (2-a)*obs + hwv
  have hd : 0 < 2-a := by linarith
  exact (eq_div_iff hd.ne').mpr (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right hwa.ne'))

private theorem on_curve {p j k : ℝ} (hp : 0<p) (hj : 0<j) (hk : 0<k)
    (hfit : admissiblePoles p j k) :
    3/2 < coord p j k ∧ coord p j k < 3 ∧ curve (coord p j k) = (1/p)*(1/j)*(1/k) := by
  obtain ⟨a,ha,ha',fit⟩ := hfit
  have hw := fit.2
  have hd : 0 < 2-a := by linarith
  have x : coord p j k=3/(2-a) := coordinate_of_compatible hp hj hk ha' fit
  rw [x]
  refine ⟨(lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith), ?_⟩
  rw [curve_at_order ha ha',hw]
  field_simp [hp.ne',hj.ne',hk.ne']

private theorem fraction_diff (c : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    c/b - c/a = c*(a-b)/(a*b) := by
  field_simp [ha,hb]

/-- Reciprocal pole data of any physical real factor, with the denominators cleared. -/
theorem reciprocal_pole_equation {p j k : ℝ} (hp : 0<p) (hj : 0<j) (hk : 0<k)
    (fit : admissiblePoles p j k) :
    let x := 1/j + 1/k - 1/p
    3/2 < x ∧ x < 3 ∧ ((1/p)*(1/j)*(1/k)) * (x-3/2)*(3-x) = x^3 := by
  change 3/2 < coord p j k ∧ coord p j k < 3 ∧ _
  obtain ⟨lo,hi,h⟩ := on_curve hp hj hk fit
  refine ⟨lo,hi,?_⟩
  change (1/p)*(1/j)*(1/k)*(coord p j k-3/2)*(3-coord p j k) = (coord p j k)^3
  rw [← h]
  generalize he : coord p j k = x at *
  have hl : 0 < 2*x-3 := by linarith
  have hr : 0 < 3-x := by linarith
  unfold curve
  have left := div_mul_cancel₀ (9/2 : ℝ) hl.ne'
  have right := div_mul_cancel₀ (18 : ℝ) hr.ne'
  linear_combination ((3-x)/2)*left+(x-3/2)*right

private theorem chord {x y : ℝ} (xl : 0<2*x-3) (yl : 0<2*y-3)
    (xr : 0<3-x) (yr : 0<3-y) : curve y - curve x = (y-x)*secant x y := by
  have left := fraction_diff (9/2) xl.ne' yl.ne'
  have right := fraction_diff 18 xr.ne' yr.ne'
  rw [show (2*x-3)-(2*y-3) = -2*(y-x) by ring] at left
  rw [show (3-x)-(3-y) = y-x by ring] at right
  unfold curve secant
  linear_combination left + right

/-- Consecutive chord slopes of the reciprocal-pole curve increase strictly. -/
private theorem no_peak {x y z : ℝ} (lo : 3/2<x) (xy : x<y) (yz : y<z) (hi : z<3)
    (up : curve x < curve y) : curve y < curve z := by
  have xl : 0<2*x-3 := by linarith
  have yl : 0<2*y-3 := by linarith
  have zl : 0<2*z-3 := by linarith
  have xr : 0<3-x := by linarith
  have yr : 0<3-y := by linarith
  have zr : 0<3-z := by linarith
  have dl : (2*x-3)*(2*y-3) < (2*y-3)*(2*z-3) := by
    rw [mul_comm (2*x-3)]
    exact mul_lt_mul_of_pos_left (by linarith) yl
  have dr : (3-y)*(3-z) < (3-x)*(3-y) := by
    rw [mul_comm (3-x)]
    exact mul_lt_mul_of_pos_left (by linarith) yr
  have sl := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<9) (mul_pos xl yl) dl
  have sr := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<18) (mul_pos yr zr) dr
  have grow : secant x y < secant y z := by unfold secant; linarith
  have inc : 0 < (y-x)*secant x y := by
    rw [← chord xl yl xr yr]
    exact sub_pos.mpr up
  have pos : 0 < secant x y := by
    by_contra! nonpos
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xy.le) nonpos)) inc
  apply sub_pos.mp
  rw [chord yl zl yr zr]
  exact mul_pos (sub_pos.mpr yz) (pos.trans grow)

/-- If two branches with positive poles q<p share both negative poles -n,-m,
    a branch at q cannot retain -n and replace -m by -k with k>m. -/
theorem excludes_crossed_with_common_pair {p q n m k : ℝ}
    (hq : 0<q) (qp : q<p) (hn : 0<n) (hm : 0<m) (mk : m<k)
    (large : admissiblePoles p n m) (small : admissiblePoles q n m) :
    ¬ admissiblePoles q n k := by
  intro crossed
  have hp := hq.trans qp
  obtain ⟨xlo,_,hx⟩ := on_curve hq hn (hm.trans mk) crossed
  obtain ⟨_,_,hy⟩ := on_curve hq hn hm small
  obtain ⟨_,zhi,hz⟩ := on_curve hp hn hm large
  have ik := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<1) hm mk
  have ip := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<1) hq qp
  have xy : coord q n k < coord q n m := by unfold coord; linarith
  have yz : coord q n m < coord p n m := by unfold coord; linarith
  have up : curve (coord q n k) < curve (coord q n m) := by
    rw [hx,hy]
    exact mul_lt_mul_of_pos_left ik (mul_pos (one_div_pos.mpr hq) (one_div_pos.mpr hn))
  have down : curve (coord p n m) < curve (coord q n m) := by
    rw [hz,hy]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right ip (one_div_pos.mpr hn)) (one_div_pos.mpr hm)
  exact (not_lt_of_gt down) (no_peak xlo xy yz zhi up)

/-- Exclusion stated directly for the denominator factorizations of physical GL branches. -/
theorem excludes_crossed_factors (A B C : Branch) {p q n m k : ℝ}
    (hq : 0<q) (qp : q<p) (hn : 0<n) (hm : 0<m) (mk : m<k)
    (large : ∀ z : ℝ, A.val z = (z-p)*(z+n)*(z+m))
    (small : ∀ z : ℝ, B.val z = (z-q)*(z+n)*(z+m)) :
    ¬ (∀ z : ℝ, C.val z = (z-q)*(z+n)*(z+k)) := by
  intro crossed
  exact excludes_crossed_with_common_pair hq qp hn hm mk
    (admissiblePoles_of_factor A large) (admissiblePoles_of_factor B small)
    (admissiblePoles_of_factor C crossed)

/-- Possible allocations of the visible negative poles -n,-m to the positive poles p>q. -/
inductive PoleAssignment
  | shared
  | largerWithN
  | smallerWithN

/-- Necessary GL coefficient conditions for each allocation, allowing any hidden pole. -/
def PoleAssignment.fits (p q n m : ℝ) : PoleAssignment → Prop
  | .shared => admissiblePoles p n m ∧ admissiblePoles q n m
  | .largerWithN => ∃ t, m<t ∧ t<n ∧ admissiblePoles p n t ∧ admissiblePoles q m t
  | .smallerWithN => ∃ k, m<k ∧ k<n ∧ admissiblePoles p m k ∧ admissiblePoles q n k

/-- All compatible assignments belong to one of two specified pairs.
    Both pairs contain the assignment that matches p to the more negative pole -n. -/
theorem at_most_two_pole_assignments {p q n m : ℝ}
    (hq : 0<q) (qp : q<p) (hn : 0<n) (hm : 0<m) :
    (∀ l, PoleAssignment.fits p q n m l → l = .largerWithN ∨ l = .shared) ∨
    (∀ l, PoleAssignment.fits p q n m l → l = .largerWithN ∨ l = .smallerWithN) := by
  by_cases common : PoleAssignment.fits p q n m .shared
  · left
    intro l hl
    cases l with
    | shared => exact Or.inr rfl
    | largerWithN => exact Or.inl rfl
    | smallerWithN =>
      obtain ⟨k,mk,_,_,crossed⟩ := hl
      exact (excludes_crossed_with_common_pair hq qp hn hm mk common.1 common.2 crossed).elim
  · right
    intro l hl
    cases l with
    | shared => exact (common hl).elim
    | largerWithN => exact Or.inl rfl
    | smallerWithN => exact Or.inr rfl

theorem swap_negative {p j k : ℝ} (h : admissiblePoles p j k) :
    admissiblePoles p k j := by
  obtain ⟨a,ha,ha',hv,hw⟩ := h
  exact ⟨a,ha,ha',by rw [add_comm k j, mul_comm k j]; exact hv,
    by rw [mul_right_comm p k j]; exact hw⟩

/-- If both single-cancellation assignments are realized, their hidden roots differ. -/
theorem different_hidden_poles {p q n m t k : ℝ}
    (hq : 0<q) (qp : q<p) (hm : 0<m) (mn : m<n) (hk : 0<k)
    (firstQ : admissiblePoles q m t) (secondP : admissiblePoles p m k)
    (secondQ : admissiblePoles q n k) : t ≠ k := by
  rintro rfl
  exact excludes_crossed_with_common_pair hq qp hk hm mn
    (swap_negative secondP) (swap_negative firstQ) (swap_negative secondQ)

end
end ChemProofs.CPERecovery.Collision
