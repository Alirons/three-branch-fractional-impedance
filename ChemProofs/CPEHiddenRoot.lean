module

public import ChemProofs.CPEMeasuredPoles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Completing the single-cancellation criterion in Section 6. We index p by
    the branch with the larger remaining negative magnitude n. Either p or q
    may be larger. No hidden root is assumed for the competing pair. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Hidden
open Polynomial Global Octic.Observation Collision.DoubleCancellation
open scoped Polynomial
noncomputable section

theorem slope {A : Branch} {p j t : ℝ} (fa : Factors A p j t) :
    A.slope (-t)=(p+t)*(t-j) := by
  rw [← Branch.slope_P, RealPair.as_poly A fa]
  simp [lin,derivative_mul]
  ring

def Balance (A B : Branch) (p q n m t : ℝ) : Prop :=
  A.b * ((q+t)*(t-m)) = B.b * ((p+t)*(n-t))

theorem cancellation {A B D : Branch} {p q n m t : ℝ}
    (hp : 0<p) (hq : 0<q) (hm : 0<m) (mt : m<t) (tn : t<n)
    (hd : D.h=0) (fa : Factors A p n t) (fb : Factors B q m t)
    (h : Balance A B p q n m t) : Cancelled A B D (-t) := by
  have ht := hm.trans mt
  apply shared_cancel (by rw [fa]; ring) (by rw [fb]; ring)
  · rw [slope fa]; exact mul_ne_zero (add_pos hp ht).ne' (sub_neg.mpr tn).ne
  · rw [slope fb]; exact mul_ne_zero (add_pos hq ht).ne' (sub_pos.mpr mt).ne'
  · exact (Collision.pure_negative D hd ht).ne
  · rw [slope fa,slope fb]
    unfold Balance at h
    linear_combination h

private theorem at_other {A B U V : Branch} {p q n : ℝ}
    (hp : 0<p) (hq : 0<q) (pq : p≠q) (hn : 0<n) (wa : 0<A.b) (wb : 0<B.b)
    (ap : A.val p=0) (bq : B.val q=0) (up : U.val p=0) (vq : V.val q=0)
    (an : A.val (-n)=0) (bn : B.val (-n)≠0)
    (fit : pair A B=pair U V) (diff : ¬ (A=U ∧ B=V)) : V.val (-n)=0 := by
  by_contra vn
  have bp : B.val p≠0 := fun k => pq (B.positive_unique hp hq k bq)
  have vp : V.val p≠0 := fun k => pq (V.positive_unique hp hq k vq)
  have z := congrArg (fun F : ℝ[X] => F.eval (-n)) (pair_cross fit)
  simp only [pairNum,eval_add,eval_mul,eval_C,Branch.eval_P,an,mul_zero,add_zero,zero_mul] at z
  have un : U.val (-n)=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero wa.ne' bn))).resolve_right vn
  have au := exclusive_equal fit wa.ne' (by linarith : p ≠ -n) ap up bp vp an un bn vn
  exact diff ⟨au,other_eq fit au wb.ne'⟩

/-- Cancel the two copies of the hidden factor in the rational identity,
    keeping the two unknown secondary roots of the competitor independent. -/
private theorem residual {A B U V : Branch} {p q n m t x y : ℝ}
    (fa : Factors A p n t) (fb : Factors B q m t)
    (fu : Factors U p m x) (fv : Factors V q n y)
    (bal : Balance A B p q n m t) (eq : pair A B=pair U V) :
    ∃ L : ℝ[X], L * lin (-x) * lin (-y) =
      C U.b * lin q * lin (-n) * lin (-y) + C V.b * lin p * lin (-m) * lin (-x) := by
  have dv : lin (-t) ∣ C A.b * lin q * lin (-m) + C B.b * lin p * lin (-n) := by
    apply dvd_iff_isRoot.mpr
    simp only [IsRoot,lin,eval_add,eval_mul,eval_sub,eval_X,eval_C]
    unfold Balance at bal
    linear_combination bal
  obtain ⟨L,el⟩ := dv
  have eqn := pair_cross eq
  unfold pairNum at eqn
  rw [RealPair.as_poly _ fa,RealPair.as_poly _ fb,RealPair.as_poly _ fu,
    RealPair.as_poly _ fv] at eqn
  have nz (z : ℝ) : lin z ≠ 0 := (monic_X_sub_C z).ne_zero
  refine ⟨L,?_⟩
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (nz p) (nz q)) (nz (-n))) (nz (-m))) (pow_ne_zero 2 (nz (-t))))
  linear_combination eqn -
    (lin p*lin q*lin (-n)*lin (-m)*lin (-x)*lin (-y)*lin (-t))*el

private theorem ordered_hidden {p q n m x u v : ℝ}
    (hp : 0<p) (hq : 0<q) (mn : m<n) (hx : 0<x) (hu : 0<u) (hv : 0<v)
    (h : u*((q+x)*(x-n)) = v*((p+x)*(m-x))) : m<x ∧ x<n := by
  constructor
  · by_contra! hxm
    have neg := mul_neg_of_pos_of_neg hu (mul_neg_of_pos_of_neg (add_pos hq hx)
      (sub_neg.mpr (hxm.trans_lt mn)))
    have pos := mul_nonneg hv.le (mul_nonneg (add_pos hp hx).le (sub_nonneg.mpr hxm))
    exact neg.not_ge (h.symm ▸ pos)
  · by_contra! hnx
    have pos := mul_nonneg hu.le (mul_nonneg (add_pos hq hx).le (sub_nonneg.mpr hnx))
    have neg := mul_neg_of_pos_of_neg hv (mul_neg_of_pos_of_neg (add_pos hp hx)
      (sub_neg.mpr (mn.trans_le hnx)))
    exact neg.not_ge (h ▸ pos)

private theorem residual_cases {U V : Branch} {p q n m x y : ℝ} {L : ℝ[X]}
    (hp : 0<p) (hq : 0<q) (mn : m<n) (hx : 0<x) (hy : 0<y) (wu : 0<U.b) (wv : 0<V.b)
    (eq : L * lin (-x) * lin (-y) =
      C U.b * lin q * lin (-n) * lin (-y) + C V.b * lin p * lin (-m) * lin (-x)) :
    (x=n ∧ y=m) ∨ (x=y ∧ m<x ∧ x<n ∧ Balance V U q p n m x) := by
  by_cases e : x=y
  · subst y
    have z := mul_right_cancel₀ (show lin (-x)≠0 from (monic_X_sub_C _).ne_zero)
      (eq.trans (add_mul _ _ _).symm)
    have atX := congrArg (fun F : ℝ[X] => F.eval (-x)) z
    simp only [lin,eval_mul,eval_sub,eval_add,eval_C,eval_X,sub_self,mul_zero] at atX
    have b : U.b*((q+x)*(x-n))=V.b*((p+x)*(m-x)) := by linear_combination -atX
    have mk := ordered_hidden hp hq mn hx wu wv b
    exact Or.inr ⟨rfl,mk.1,mk.2,by unfold Balance; linear_combination b⟩
  · left
    have ax := congrArg (fun F : ℝ[X] => F.eval (-x)) eq
    have ay := congrArg (fun F : ℝ[X] => F.eval (-y)) eq
    simp only [lin,eval_mul,eval_sub,eval_add,eval_C,eval_X,sub_self,mul_zero,
      zero_mul,add_zero,zero_add] at ax ay
    have a := (mul_eq_zero.mp ax.symm).resolve_right (by linarith : -x - -y ≠ 0)
    have b := (mul_eq_zero.mp ay.symm).resolve_right (by linarith : -y - -x ≠ 0)
    have h₁ := (mul_eq_zero.mp a).resolve_left (mul_ne_zero wu.ne' (by linarith : -x-q≠0))
    have h₂ := (mul_eq_zero.mp b).resolve_left (mul_ne_zero wv.ne' (by linarith : -y-p≠0))
    exact ⟨by linarith,by linarith⟩

theorem cancel_flip {A B D : Branch} {z : ℝ} (h : Cancelled A B D z) : Cancelled B A D z := by
  obtain ⟨a,b,sa,sb,d,ne,eq⟩ := h
  refine ⟨b,a,sb,sa,d,by rwa [mul_comm],fun x => ?_⟩
  linear_combination eq x

/-- A distinct positive competitor must use both visible negatives twice.
    Only its positive-pole alignment is given. -/
theorem forced_shared {A B U V D : Branch} {d p q n m t : ℝ}
    (hp : 0<p) (hq : 0<q) (pq : p≠q) (hm : 0<m) (mt : m<t) (tn : t<n)
    (wa : 0<A.b) (wb : 0<B.b) (wu : 0<U.b) (wv : 0<V.b)
    (hd : D.h=0) (dp : D.val p≠0) (dq : D.val q≠0)
    (fa : Factors A p n t) (fb : Factors B q m t)
    (bal : Balance A B p q n m t) (up : U.val p=0) (vq : V.val q=0)
    (same : Same d A B D d U V D) (ne : bag A B D ≠ bag U V D) :
    Factors U p n m ∧ Factors V q n m := by
  have ht := hm.trans mt
  have hn := ht.trans tn
  have mn := mt.trans tn
  have fit := (same_response same).2
  change pair A B + term D = pair U V + term D at fit
  have f := add_right_cancel fit
  have ap : A.val p=0 := by rw [fa]; ring
  have bq : B.val q=0 := by rw [fb]; ring
  have bn : B.val (-n)≠0 := by
    rw [fb]; exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  have am : A.val (-m)≠0 := by
    rw [fa]; exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  have vn := at_other hp hq pq hn wa wb ap bq up vq (by rw [fa]; ring) bn f
    (fun h => ne (by rw [h.1,h.2]))
  have um := at_other hq hp (Ne.symm pq) hm wb wa bq ap vq up (by rw [fb]; ring) am
    ((pair_flip _ _).trans (f.trans (pair_flip _ _))) (fun h => ne (by rw [h.1,h.2]))
  obtain ⟨x,hx,fu,_⟩ := TwoRate.negative_other hp hm up um
  obtain ⟨y,hy,fv,_⟩ := TwoRate.negative_other hq hn vq vn
  obtain ⟨L,e⟩ := residual fa fb fu fv bal f
  rcases residual_cases hp hq mn hx hy wu wv e with ⟨rfl,rfl⟩|⟨rfl,mx,xn,reverse⟩
  · exact ⟨fun z => by rw [fu]; ring,fv⟩
  · have c := cancellation hp hq hm mt tn hd fa fb bal
    have k := cancellation hq hp hm mx xn hd fv fu reverse
    rcases lt_or_gt_of_ne pq with lt|gt
    · have rev : Same d V U D d B A D := by
        unfold Same den num at same ⊢
        linear_combination -same
      exact (no_same_impedance_of_two_cancellations hp lt hm mx xn mt tn wv.ne' dq dp
        fv fu fb fa k (cancel_flip c) rev).elim
    · exact (no_same_impedance_of_two_cancellations hq gt hm mt tn mx xn wa.ne' dp dq
        fa fb fu fv c (cancel_flip k) same).elim

/-- Conversely the two coefficient tests construct positive weights directly.
    An arbitrary common scale survives the cancellation. -/
theorem shared_exists {A B D : Branch} {p q n m t : ℝ} (d : ℝ)
    (hp : 0<p) (hq : 0<q) (hm : 0<m) (mt : m<t) (tn : t<n)
    (wa : 0<A.b) (fa : Factors A p n t) (fb : Factors B q m t)
    (bal : Balance A B p q n m t)
    (pu : PhysicalPoleTest p n m) (pv : PhysicalPoleTest q n m) :
    ∃ U V : Branch, 0<U.h ∧ 0<V.h ∧ 0<U.b ∧ 0<V.b ∧
      Factors U p n m ∧ Factors V q n m ∧ Same d A B D d U V D := by
  have ht := hm.trans mt
  have hn := ht.trans tn
  let k := A.b/((p+t)*(n-t))
  have denPos := mul_pos (add_pos hp ht) (sub_pos.mpr tn)
  have kp : 0<k := div_pos wa denPos
  have aa : A.b=k*((p+t)*(n-t)) := (div_mul_cancel₀ _ denPos.ne').symm
  have bb : B.b=k*((q+t)*(t-m)) := by
    apply mul_right_cancel₀ denPos.ne'
    unfold Balance at bal
    linear_combination -bal + ((q+t)*(t-m))*aa
  obtain ⟨U,hu,u,fu⟩ := (physical_pole_test_iff _ _ _ (k*((p+m)*(n-t)))).mp pu
  obtain ⟨V,hv,v,fv⟩ := (physical_pole_test_iff _ _ _ (k*((q+n)*(t-m)))).mp pv
  refine ⟨U,V,hu,hv,by rw [u]; exact mul_pos kp (mul_pos (add_pos hp hm) (sub_pos.mpr tn)),
    by rw [v]; exact mul_pos kp (mul_pos (add_pos hq hn) (sub_pos.mpr mt)),fu,fv,?_⟩
  have point (z : ℝ) :
      (A.b*B.val z + B.b*A.val z)*(U.val z*V.val z) =
      (U.b*V.val z + V.b*U.val z)*(A.val z*B.val z) := by
    rw [aa,bb,u,v,fa,fb,fu,fv]
    ring
  have pairEq : TwoRate.PairFits A B U V := by
    letI : Infinite ℝ := Infinite.of_injective (fun i : ℕ => (i:ℝ)) Nat.cast_injective
    apply Polynomial.funext
    intro z
    simpa only [eval_mul,eval_add,eval_C,Branch.eval_P] using point z
  unfold Same den num
  unfold TwoRate.PairFits at pairEq
  linear_combination (X^2*D.P^2)*pairEq

end
end ChemProofs.CPERecovery.Hidden
