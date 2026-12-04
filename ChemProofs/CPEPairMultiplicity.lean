module

public import ChemProofs.CPEPoleGeometry
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! Sharp multiplicity of the exponent for a pair of oppositely signed real poles. -/

@[expose] public section

namespace ChemProofs.CPERecovery.Branch

noncomputable section

private theorem three_values {a b c x y z : ℝ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : a*x^2+b*x+c = 0) (hy : a*y^2+b*y+c = 0) (hz : a*z^2+b*z+c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₁ : (x-y)*(a*(x+y)+b) = 0 := by linear_combination hx-hy
  have h₂ : (x-z)*(a*(x+z)+b) = 0 := by linear_combination hx-hz
  have u := (mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr xy)
  have v := (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr xz)
  have w : a*(y-z) = 0 := by linear_combination u-v
  have ha := (mul_eq_zero.mp w).resolve_right (sub_ne_zero.mpr yz)
  subst a
  simp_all

theorem cubic_factor {a b c d x y z : ℝ} (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) (hx : a*x^3+b*x^2+c*x+d = 0) (hy : a*y^3+b*y^2+c*y+d = 0)
    (hz : a*z^3+b*z^2+c*z+d = 0) (t : ℝ) :
    a*t^3+b*t^2+c*t+d = a*(t-x)*(t-y)*(t-z) := by
  obtain ⟨h₁,h₂,h₃⟩ := three_values (a := b+a*(x+y+z)) (b := c-a*(x*y+x*z+y*z))
    (c := d+a*x*y*z) xy xz yz (by linear_combination hx) (by linear_combination hy)
    (by linear_combination hz)
  linear_combination t^2*h₁+t*h₂+h₃

/-- For fixed p,n>0 there are at most two distinct feasible exponents, including
when the cubic in a drops degree. The comparison permits every real shift. -/
theorem pair_at_most_two {A B D : Branch} {p n : ℝ} (hp : 0 < p) (hn : 0 < n)
    (ha : A.val p = 0 ∧ A.val (-n) = 0) (hb : B.val p = 0 ∧ B.val (-n) = 0)
    (hd : D.val p = 0 ∧ D.val (-n) = 0) :
    A.a = B.a ∨ A.a = D.a ∨ B.a = D.a := by
  by_contra! h
  obtain ⟨ab,ad,bd⟩ := h
  let s := p-n
  let t := p*n
  have ht : 0 < t := mul_pos hp hn
  have root (I : Branch) (hi : I.val p = 0 ∧ I.val (-n) = 0) :
      s*I.a^3+(3*t-3*s)*I.a^2+(2*s-3*t)*I.a+6*t^2 = 0 := by
    have e := ((I.pair_iff hp hn).mp hi).2
    dsimp [s,t]
    linear_combination e
  have f := cubic_factor ab ad bd (root A ha) (root B hb) (root D hd)
  have left := f 0
  have right := f 1
  by_cases sg : 0 ≤ s
  · have sg' : 0 ≤ s*(A.a*B.a*D.a) := mul_nonneg sg (mul_nonneg (mul_nonneg A.ha.le B.ha.le) D.ha.le)
    nlinarith only [left,sg',sq_pos_of_pos ht]
  · have ar := sub_pos.mpr A.ha'
    have br := sub_pos.mpr B.ha'
    have dr := sub_pos.mpr D.ha'
    have sg' := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge sg))
      (mul_nonneg (mul_nonneg ar.le br.le) dr.le)
    nlinarith only [right,sg',sq_pos_of_pos ht]

/-- Sharpness with two strictly positive conductances. The common real poles
are ±sqrt(3/32) and the exponents are 1/4 and 3/4. -/
theorem pair_two_attained :
    ∃ (p : ℝ) (A B : Branch), 0 < p ∧ A.a ≠ B.a ∧ 0 < A.h ∧ 0 < B.h ∧
      A.val p = 0 ∧ A.val (-p) = 0 ∧ B.val p = 0 ∧ B.val (-p) = 0 := by
  let A : Branch := ⟨1/4,5/6,1,by norm_num,by norm_num⟩
  let B : Branch := ⟨3/4,7/6,1,by norm_num,by norm_num⟩
  let p : ℝ := Real.sqrt (3/32)
  have sq : p^2 = 3/32 := Real.sq_sqrt (by norm_num)
  have f (x : ℝ) (hx : x^2 = 3/32) : A.val x = 0 ∧ B.val x = 0 := by
    dsimp [A,B,val,e,w,v]
    constructor
    · linear_combination (x+7/12)*hx
    · linear_combination (x+5/12)*hx
  have g := f (-p) (by nlinarith)
  exact ⟨p,A,B,Real.sqrt_pos.2 (by norm_num),by norm_num [A,B],by norm_num [A],
    by norm_num [B],(f p sq).1,g.1,(f p sq).2,g.2⟩

end
end ChemProofs.CPERecovery.Branch
