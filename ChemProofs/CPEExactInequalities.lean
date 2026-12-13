module

public import ChemProofs.CPEAppendixCalculus
public import ChemProofs.CPESecantIdentities
public import ChemProofs.CPEOcticPhysicalBox
public import ChemProofs.CPEBranchLaws
public import ChemProofs.CPEGlobalComplex
import Mathlib.Tactic.LinearCombination

/-! Direct statements of the intermediate implications in §5 and Appendices B–C.
The auxiliary inequalities are independent of the endpoint conclusions. -/
@[expose] public section
namespace ChemProofs.CPERecovery
noncomputable section

namespace Global

/-- The pole and cofactor determine the entire polynomial and both shape
parameters. The two weights need not be equal. -/
theorem shape_of_root_and_key {R S : Row} (root : R.root=S.root) (key : R.key=S.key) :
    R.branch.P=S.branch.P ∧ R.branch.a=S.branch.a ∧ R.branch.h=S.branch.h := by
  have v : R.branch.v=S.branch.v := by
    rw [R.coefficients.1,S.coefficients.1,root,key]
  have w : R.branch.w=S.branch.w := by
    rw [R.coefficients.2,S.coefficients.2,root,key]
  have a : R.branch.a=S.branch.a := by
    rw [R.branch.recover_order,S.branch.recover_order,v,w]
  have first := congrArg Prod.fst key
  change R.branch.h-R.branch.a+R.root=S.branch.h-S.branch.a+S.root at first
  exact ⟨by rw [R.factor,S.factor,key,root],a,by linarith only [first,a,root]⟩

theorem distinct_exponents_distinct_poles {R S : Row} (key : R.key=S.key)
    (diff : R.branch.a≠S.branch.a) : R.root≠S.root :=
  fun p => diff (shape_of_root_and_key p key).2.1

end Global

namespace Octic.Observation.Own
open Collision

theorem product_over_sum {n m : ℝ} (hn : 0<n) (hm : 0<m) :
    0<n*m/(n+m) ∧ n*m/(n+m)<m := by
  refine ⟨div_pos (mul_pos hn hm) (add_pos hn hm),(div_lt_iff₀ (add_pos hn hm)).mpr ?_⟩
  nlinarith only [sq_pos_of_pos hm]

/-- Applicable before any root test, including x = 1/6. -/
theorem order_positive_on_lower_interval {n m x : ℝ} (hn : 0<n) (hm : 0<m)
    (small : m<1/2) (tiny : x≤1/6) :
    0<deriv (orderPolynomial (n+m) (n*m)) x := by
  have s := add_pos hn hm
  have ratio := (div_lt_iff₀ s).mp ((product_over_sum hn hm).2.trans small)
  have one : 0<1-2*x := by linarith
  have mid : 0<1/2-3*x+3*x^2 := by
    rcases eq_or_ne x 0 with rfl|h
    · norm_num
    · nlinarith only [tiny,sq_pos_of_ne_zero h]
  rw [(order_derivative (n+m) (n*m) x).deriv]
  nlinarith only [mul_pos (sub_pos.mpr ratio) one,mul_pos s mid]

/-- The ratio in the manuscript notation, at every physical zero. -/
theorem physical_ratio {c x : ℝ} (h : PencilDomain c x) (zero : Pencil.residual c x=0) :
    Pencil.P c x / Pencil.S c x < Pencil.m c x ∧ Pencil.m c x < 1/2 := by
  have hm := h.low.trans h.middle
  exact ⟨(product_over_sum (hm.trans h.high) hm).2,(physical_box h zero).short⟩

theorem lower_reciprocal_identity {q n m t g y : ℝ} (hq : 0<q) (hn : 0<n)
    (hm : 0<m) (ht : 0<t) (hg : g ∈ Set.Ioo (0:ℝ) 1) (hy : y<1)
    (fg : Compatible g q n m) (fy : Compatible y q m t) :
    1/t-1/n=3/(2-y)-3/(2-g) ∧ 3/(2-y)-3/(2-g)<3/2 := by
  have gEq := coordinate_of_compatible hq hn hm hg.2 fg
  have yEq := coordinate_of_compatible hq hm ht hy fy
  have ly : (3:ℝ)/(2-y)<3 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have lg : (3:ℝ)/2<3/(2-g) := (lt_div_iff₀ (by linarith [hg.2])).mpr (by linarith [hg.1])
  exact ⟨by linarith only [gEq,yEq],by linarith only [ly,lg]⟩

end Octic.Observation.Own

namespace Collision.DoubleCancellation

private theorem scaled_product {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (a+b-2*c)) (show 0≤4*(a+b)+c by positivity),
    mul_nonneg hc (sq_nonneg (a-b))]

/-- Equality of the sum to six belongs to the first case. The second case
uses the strict inequality before taking the cube. -/
theorem gap_products {x y z : ℝ} (hx : x ∈ domain) (hy : y ∈ domain) (hz : z ∈ domain) :
    (x+y+z≤6 → (x-3/2)*(y-3/2)*(z-3/2)≤1/8) ∧
    (6<x+y+z → (3-x)*(3-y)*(3-z)<1) := by
  constructor
  · intro h
    have xl := sub_pos.mpr hx.1
    have yl := sub_pos.mpr hy.1
    have zl := sub_pos.mpr hz.1
    have cube := pow_le_pow_left₀ (show 0≤(x-3/2)+(y-3/2)+(z-3/2) by linarith)
      (show (x-3/2)+(y-3/2)+(z-3/2)≤3/2 by linarith) 3
    linarith only [(scaled_product xl.le yl.le zl.le).trans cube]
  · intro h
    have xu := sub_pos.mpr hx.2
    have yu := sub_pos.mpr hy.2
    have zu := sub_pos.mpr hz.2
    let s := (3-x)+(3-y)+(3-z)
    have hs : 0<s := add_pos (add_pos xu yu) zu
    have small : s<3 := by dsimp [s]; linarith
    have cube : s^3<27 := by
      nlinarith only [mul_pos (sub_pos.mpr small) (show 0<s^2+3*s+9 by positivity)]
    linarith only [(scaled_product xu.le yu.le zu.le).trans_lt cube]

theorem both_gaps {x : ℝ} (hx : x ∈ domain) :
    x-3/2 ∈ Set.Ioo (0:ℝ) (3/2) ∧ 3-x ∈ Set.Ioo (0:ℝ) (3/2) :=
  ⟨⟨sub_pos.mpr hx.1,by linarith [hx.2]⟩,⟨sub_pos.mpr hx.2,by linarith [hx.1]⟩⟩

/-- The two strict comparisons in the last sentence of the product estimate. -/
theorem second_strict_chain {x y z : ℝ} (hx : x ∈ domain) (hy : y ∈ domain) (hz : z ∈ domain) :
    (4/9)*curve x < (4/9)*((9/4)/(x-3/2)+18/(3-x)) ∧
    (4/9)*((9/4)/(x-3/2)+18/(3-x)) < second x y z := by
  have bound {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) (3/2)) : 2/3<1/a :=
    (lt_div_iff₀ ha.1).mpr (by linarith [ha.2])
  have prod {a b : ℝ} (u : 2/3<a) (v : 2/3<b) : 4/9<a*b := by
    nlinarith only [mul_pos (sub_pos.mpr u) (sub_pos.mpr v),u,v]
  have al : 4/9 < low y*low z := prod (bound (both_gaps hy).1) (bound (both_gaps hz).1)
  have au : 4/9 < high y*high z := prod (bound (both_gaps hy).2) (bound (both_gaps hz).2)
  have xl : 0<low x := one_div_pos.mpr (sub_pos.mpr hx.1)
  have xu : 0<high x := one_div_pos.mpr (sub_pos.mpr hx.2)
  have eq : (9/4)/(x-3/2)+18/(3-x)=(9/4)*low x+18*high x := by
    unfold low high
    ring
  rw [eq]
  unfold curve second
  constructor
  · linarith only [hx.1]
  · nlinarith only [mul_pos xl (sub_pos.mpr al),mul_pos xu (sub_pos.mpr au)]

/-- Bounds used before comparing either second difference. Only the
upper abscissa and the ordinate at U are needed. -/
theorem secant_controls {P N M T : ℝ} (hp : 0<P) (mn : M<N) (nt : N<T)
    (u : Point (N+M-P) (P*N*M)) (ha : N+T-P<3) :
    2*N-P<3 ∧ P<N+M-3/2 ∧ P<2*M ∧
    (18<P → 9/4<N*M ∧ P<(4/9)*curve (N+M-P)) ∧
    ∀ y z : ℝ, y ∈ domain → z ∈ domain → P<second (N+M-P) y z := by
  have half : P<2*M := by linarith only [u.lo,ha,nt]
  have large (h : 18<P) : 9/4<N*M ∧ P<(4/9)*curve (N+M-P) := by
    have big : 3/2<M := by linarith
    have prod : 9/4<N*M := by
      nlinarith only [mul_pos (show 0<M by linarith) (sub_pos.mpr mn),
        mul_pos (sub_pos.mpr big) (show 0<M+3/2 by linarith)]
    rw [u.value]
    exact ⟨prod,by nlinarith only [mul_pos hp (sub_pos.mpr prod)]⟩
  refine ⟨by linarith,by linarith [u.lo],half,large,?_⟩
  intro y z hy hz
  rcases le_or_gt P 18 with small|big
  · exact small.trans_lt (second_gt_eighteen u (curve_point hy) (curve_point hz))
  · obtain ⟨s,t⟩ := second_strict_chain (x:=N+M-P) ⟨u.lo,u.hi⟩ hy hz
    exact (large big).2.trans (s.trans t)

/-- One chord at a time, without assuming simultaneous admissibility. -/
theorem secant_at_fixed_pair {P N M T : ℝ} (ne : M≠T)
    (u : Point (N+M-P) (P*N*M)) (a : Point (N+T-P) (P*N*T)) :
    slope (N+M-P) (N+T-P)=P*N := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show N+T-P≠N+M-P by intro e; apply ne; linarith))
  linear_combination -(chord u a)

theorem secant_coefficients {P Q N M T : ℝ} (pq : P<Q) (mn : M<N) :
    (N+M-P)-(N+M-Q)=Q-P ∧ (N+T-P)-(M+T-Q)=(Q-P)+(N-M) ∧
    0<Q-P ∧ 0<N-M ∧ 0<(Q-P)+(N-M) :=
  ⟨by ring,by ring,sub_pos.mpr pq,sub_pos.mpr mn,add_pos (sub_pos.mpr pq) (sub_pos.mpr mn)⟩

end Collision.DoubleCancellation
end
end ChemProofs.CPERecovery
