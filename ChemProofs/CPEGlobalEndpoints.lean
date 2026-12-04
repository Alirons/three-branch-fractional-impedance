module

public import ChemProofs.CPEGlobalRecord
public import ChemProofs.CPESharpCancellationCount
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Roots

/-! Visibility and identification at the outermost real negative poles. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Global
open Polynomial
open scoped Polynomial
noncomputable section

local instance : Infinite ℝ := Infinite.of_injective (fun k : ℕ => (k : ℝ)) Nat.cast_injective

structure Split (p : ℝ) where
  branch : Branch
  x : ℝ
  y : ℝ
  hx : 0<x
  hy : 0<y
  weight : 0<branch.b
  factor : ∀ z, branch.val z=(z-p)*(z+x)*(z+y)

namespace Split
variable {p : ℝ} (I : Split p)
def Has (r : ℝ) := r=I.x ∨ r=I.y
theorem posRoot : I.branch.val p=0 := by rw [I.factor]; ring
theorem posAway {q : ℝ} (hp : 0<p) (hq : 0<q) (ne : q≠p) : I.branch.val q≠0 :=
  fun h => ne (I.branch.positive_unique hq hp h I.posRoot)
theorem negRoot {r : ℝ} (h : I.Has r) : I.branch.val (-r)=0 := by
  rcases h with rfl|rfl <;> rw [I.factor] <;> ring
theorem negAway {r : ℝ} (hp : 0<p) (hr : 0<r) (h : ¬I.Has r) : I.branch.val (-r)≠0 := by
  rw [I.factor]
  exact mul_ne_zero (mul_ne_zero (by linarith) (fun e => h (Or.inl (by linarith))))
    (fun e => h (Or.inr (by linarith)))
theorem select {r : ℝ} (h : I.Has r) : ∃ s, I.Has s ∧
    (∀ z, I.branch.val z=(z-p)*(z+r)*(z+s)) := by
  rcases h with rfl|rfl
  · exact ⟨I.y,Or.inr rfl,I.factor⟩
  · exact ⟨I.x,Or.inl rfl,fun z => by rw [I.factor]; ring⟩
theorem from_two {r s : ℝ} (ne : r≠s) (hr : I.Has r) (hs : I.Has s) :
    ∀ z, I.branch.val z=(z-p)*(z+r)*(z+s) := by
  rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> first
    | exact (ne rfl).elim
    | exact I.factor
    | exact fun z => by rw [I.factor]; ring
theorem positive_at {r : ℝ} (h : I.Has r) : 0<r := h.elim (fun e => e ▸ I.hx) (fun e => e ▸ I.hy)
end Split

structure RealPair (p q : ℝ) where
  A : Split p
  B : Split q

namespace RealPair
variable {p q : ℝ}
def obs (I : RealPair p q) := pair I.A.branch I.B.branch
def Equiv (I J : RealPair p q) := I.A.branch=J.A.branch ∧ I.B.branch=J.B.branch
def flip (I : RealPair p q) : RealPair q p := ⟨I.B,I.A⟩
theorem flip_obs (I : RealPair p q) : I.flip.obs=I.obs := pair_flip _ _
theorem of_first {I J : RealPair p q} (h : I.obs=J.obs) (a : I.A.branch=J.A.branch) :
    I.Equiv J := ⟨a,other_eq h a I.B.weight.ne'⟩
theorem of_last {I J : RealPair p q} (h : I.obs=J.obs) (b : I.B.branch=J.B.branch) :
    I.Equiv J := ⟨other_eq (I.flip_obs.trans (h.trans J.flip_obs.symm)) b I.A.weight.ne',b⟩

theorem exclusive_first {I J : RealPair p q} (hp : 0<p) (hq : 0<q) (ne : p≠q)
    (h : I.obs=J.obs) {r : ℝ} (hr : 0<r) (a : I.A.Has r) (u : J.A.Has r)
    (b : ¬I.B.Has r) (v : ¬J.B.Has r) : I.Equiv J :=
  of_first h (exclusive_equal h I.A.weight.ne' (by linarith : p≠-r)
    I.A.posRoot J.A.posRoot (I.B.posAway hq hp ne) (J.B.posAway hq hp ne)
    (I.A.negRoot a) (J.A.negRoot u) (I.B.negAway hq hr b) (J.B.negAway hq hr v))

theorem as_poly (A : Branch) {p n m : ℝ} (h : ∀ z, A.val z=(z-p)*(z+n)*(z+m)) :
    A.P=lin p*lin (-n)*lin (-m) := by
  apply Polynomial.funext
  intro z
  simp [lin,Branch.eval_P,h]

theorem same_first_shape {I J : RealPair p q} (hp : 0<p) (hq : 0<q) (pq : p≠q)
    (h : I.obs=J.obs) {n m : ℝ} (hn : 0<n) (hm : 0<m)
    (f : ∀ z, I.A.branch.val z=(z-p)*(z+n)*(z+m))
    (g : ∀ z, J.A.branch.val z=(z-p)*(z+n)*(z+m)) : I.Equiv J := by
  have fa := as_poly _ f
  have fu := as_poly _ g
  have pol := fa.trans fu.symm
  have sl : I.A.branch.slope p=J.A.branch.slope p := by rw [← Branch.slope_P,← Branch.slope_P,pol]
  have slope : J.A.branch.slope p=(p+n)*(p+m) := by
    rw [← Branch.slope_P,fu]
    simp [lin,derivative_mul]
  have w := positive_residue h I.A.posRoot J.A.posRoot (I.B.posAway hq hp pq) (J.B.posAway hq hp pq)
  rw [sl] at w
  have sn : J.A.branch.slope p ≠ 0 := slope.symm ▸ (mul_pos (add_pos hp hn) (add_pos hp hm)).ne'
  have bw := mul_right_cancel₀ sn w
  exact of_first h (Branch.eq_of_weighted_denominator I.A.weight.ne' (by rw [bw,pol]))

theorem broad_first {I J : RealPair p q} (hp : 0<p) (hq : 0<q) (pq : p≠q) (h : I.obs=J.obs)
    {n m : ℝ} (hm : 0<m) (mn : m<n) (an : I.A.Has n) (am : I.A.Has m)
    (un : J.A.Has n) (um : J.A.Has m) : I.Equiv J :=
  same_first_shape hp hq pq h (hm.trans mn) hm (I.A.from_two mn.ne' an am) (J.A.from_two mn.ne' un um)

private theorem exterior_balance {u v r s t : ℝ} (hu : 0<u) (hv : 0<v) (st : s≠t)
    (outer : (r≤s ∧ r≤t) ∨ (s≤r ∧ t≤r)) : u*(t-r)+v*(s-r)≠0 := by
  intro zero
  rcases outer with ⟨a,b⟩|⟨a,b⟩
  · have x := mul_nonneg hu.le (sub_nonneg.mpr b)
    have y := mul_nonneg hv.le (sub_nonneg.mpr a)
    have t₀ := (mul_eq_zero.mp (show u*(t-r)=0 by linarith only [x,y,zero])).resolve_left hu.ne'
    have s₀ := (mul_eq_zero.mp (show v*(s-r)=0 by linarith only [x,y,zero])).resolve_left hv.ne'
    exact st ((sub_eq_zero.mp s₀).trans (sub_eq_zero.mp t₀).symm)
  · have x := mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr b)
    have y := mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr a)
    have t₀ := (mul_eq_zero.mp (show u*(t-r)=0 by linarith only [x,y,zero])).resolve_left hu.ne'
    have s₀ := (mul_eq_zero.mp (show v*(s-r)=0 by linarith only [x,y,zero])).resolve_left hv.ne'
    exact st ((sub_eq_zero.mp s₀).trans (sub_eq_zero.mp t₀).symm)

private theorem shared_visible {I J : RealPair p q} (hp : 0<p) (hq : 0<q)
    (h : I.obs=J.obs) {r s t : ℝ} (hr : 0<r)
    (a : ∀ z, I.A.branch.val z=(z-p)*(z+r)*(z+s))
    (b : ∀ z, I.B.branch.val z=(z-q)*(z+r)*(z+t))
    (outer : (r≤s ∧ r≤t) ∨ (s≤r ∧ t≤r))
    (ju : J.A.branch.val (-r)≠0) (jv : J.B.branch.val (-r)≠0) : False := by
  have H := pair_cross h
  unfold pairNum at H
  rw [as_poly _ a,as_poly _ b] at H
  have reg := mul_ne_zero ju jv
  have lr := (monic_X_sub_C (-r) (R:=ℝ)).ne_zero
  by_cases same : s=t
  · subst t
    have reduced : (C I.A.branch.b*lin q+C I.B.branch.b*lin p)*(J.A.branch.P*J.B.branch.P)=
        pairNum J.A.branch J.B.branch*(lin p*lin q*lin (-r)*lin (-s)) := by
      apply mul_right_cancel₀ (mul_ne_zero lr (monic_X_sub_C (-s)).ne_zero)
      unfold pairNum
      linear_combination H
    have atR := congrArg (fun f : ℝ[X] => f.eval (-r)) reduced
    simp only [lin,eval_add,eval_sub,eval_mul,eval_X,eval_C,Branch.eval_P,sub_self,mul_zero,zero_mul] at atR
    have neg := add_neg (mul_neg_of_pos_of_neg I.A.weight (show -r-q<0 by linarith))
      (mul_neg_of_pos_of_neg I.B.weight (show -r-p<0 by linarith))
    exact neg.ne ((mul_eq_zero.mp atR).resolve_right reg)
  · have reduced :
        (C I.A.branch.b*lin q*lin (-t)+C I.B.branch.b*lin p*lin (-s))*(J.A.branch.P*J.B.branch.P)=
        pairNum J.A.branch J.B.branch*(lin p*lin q*lin (-r)*lin (-s)*lin (-t)) := by
      apply mul_right_cancel₀ lr
      unfold pairNum
      linear_combination H
    have atR := congrArg (fun f : ℝ[X] => f.eval (-r)) reduced
    simp only [lin,eval_add,eval_sub,eval_mul,eval_X,eval_C,Branch.eval_P,sub_self,mul_zero,zero_mul] at atR
    have balance := (mul_eq_zero.mp atR).resolve_right reg
    apply exterior_balance (mul_pos I.A.weight (add_pos hr hq)) (mul_pos I.B.weight (add_pos hr hp)) same outer
    linear_combination -balance

theorem cover_extreme {I J : RealPair p q} (hp : 0<p) (hq : 0<q) (h : I.obs=J.obs)
    {r : ℝ} (hr : 0<r) (hit : I.A.Has r ∨ I.B.Has r)
    (outside : (∀ s, I.A.Has s ∨ I.B.Has s → r≤s) ∨ (∀ s, I.A.Has s ∨ I.B.Has s → s≤r)) :
    J.A.Has r ∨ J.B.Has r := by
  by_contra! absent
  obtain ⟨au,av⟩ := absent
  have ju := J.A.negAway hp hr au
  have jv := J.B.negAway hq hr av
  have H := congrArg (fun f : ℝ[X] => f.eval (-r)) (pair_cross h)
  simp only [pairNum,eval_add,eval_mul,eval_C,Branch.eval_P] at H
  by_cases a : I.A.Has r
  · by_cases b : I.B.Has r
    · obtain ⟨s,hs,fa⟩ := I.A.select a
      obtain ⟨t,ht,fb⟩ := I.B.select b
      exact shared_visible hp hq h hr fa fb
        (outside.elim (fun f => Or.inl ⟨f s (Or.inl hs),f t (Or.inr ht)⟩)
          (fun f => Or.inr ⟨f s (Or.inl hs),f t (Or.inr ht)⟩)) ju jv
    · rw [I.A.negRoot a] at H
      simp only [mul_zero,zero_mul,add_zero] at H
      exact (mul_ne_zero (mul_ne_zero I.A.weight.ne' (I.B.negAway hq hr b)) (mul_ne_zero ju jv)) H
  · have b := hit.resolve_left a
    rw [I.B.negRoot b] at H
    simp only [mul_zero,zero_add] at H
    exact (mul_ne_zero (mul_ne_zero I.B.weight.ne' (I.A.negAway hp hr a)) (mul_ne_zero ju jv)) H

end RealPair
end
end ChemProofs.CPERecovery.Global
