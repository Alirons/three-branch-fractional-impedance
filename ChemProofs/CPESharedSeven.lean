module

public import ChemProofs.CPEEndToEnd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree

/-! Figure 5. A common positive pole leaves a reduced polynomial of degree
seven. This construction uses the octic pair, not the cancelling example. -/
@[expose] public section
namespace ChemProofs.CPERecovery.SharedSeven
open Polynomial Global Octic.Observation
open scoped Polynomial
noncomputable section

variable (e : Octic.CircuitPair)

def tail := lin e.q * (lin (-e.n) * lin (-e.t) * lin (-e.m))
def bottom (k : ℝ × ℝ) := quad k * (lin e.p * tail e)
def top (D : Branch) (k : ℝ × ℝ) :=
  C e.A.b * lin e.q * lin (-e.m) * quad k +
  C e.V.b * lin e.p * lin (-e.t) * quad k + C D.b * tail e

theorem monic (k) : (bottom e k).Monic := by
  unfold bottom tail lin quad
  monicity!

theorem degree (k) : (bottom e k).natDegree = 7 := by
  unfold bottom tail lin quad
  compute_degree!

theorem quad_pos {k : ℝ × ℝ} (h : TwoRate.nonreal k) (x : ℝ) : 0 < (quad k).eval x := by
  simp only [quad,eval_add,eval_mul,eval_pow,eval_X,eval_C]
  unfold TwoRate.nonreal at h
  nlinarith only [h,sq_nonneg (2*x+k.1)]

theorem crossed {D : Branch} (z : D.val e.p=0) :
    top e D (TwoRate.key D e.p) * den e.A e.V D =
      num e.A e.V D * bottom e (TwoRate.key D e.p) := by
  have fac : D.P=lin e.p*quad (TwoRate.key D e.p) := TwoRate.factor_poly D z
  unfold den num
  rw [RealPair.as_poly _ e.splitA,RealPair.as_poly _ e.splitV,fac]
  unfold top bottom tail
  ring

set_option maxHeartbeats 650000 in
theorem reduced {D : Branch} {k : ℝ × ℝ} (hd : 0<D.b) (hk : TwoRate.nonreal k) :
    IsCoprime (top e D k) (bottom e k) := by
  obtain ⟨hq,qp,_⟩ := e.positives
  obtain ⟨ht,tm,mn⟩ := e.negatives
  obtain ⟨wa,wv,_,_⟩ := e.weights
  have h (x : ℝ) : IsCoprime (quad k) (lin x) := Octic.coprime_linear_of_eval (quad_pos hk x).ne'
  have cop : IsCoprime (quad k) (tail e) :=
    (h _).mul_right (((h _).mul_right (h _)).mul_right (h _))
  have unit : IsCoprime (C D.b) (quad k) := ⟨C D.b⁻¹,0,by simp [← C_mul,hd.ne']⟩
  have pure : IsCoprime (top e D k) (quad k) := by
    unfold top
    rw [← add_mul,add_comm]
    exact (unit.mul_left cop.symm).add_mul_right_left _
  have val (x : ℝ) : (top e D k).eval x =
      e.A.b*(x-e.q)*(x+e.m)*(quad k).eval x +
      e.V.b*(x-e.p)*(x+e.t)*(quad k).eval x +
      D.b*((x-e.q)*((x+e.n)*(x+e.t)*(x+e.m))) := by
    simp only [top,tail,lin,eval_mul,eval_sub,eval_C,eval_X,eval_add,sub_neg_eq_add]
  have hp := hq.trans qp
  have hm := ht.trans tm
  have hn := hm.trans mn
  unfold bottom tail
  refine pure.mul_right ((Octic.coprime_linear_of_eval ?_).mul_right
    ((Octic.coprime_linear_of_eval ?_).mul_right (((Octic.coprime_linear_of_eval ?_).mul_right
      (Octic.coprime_linear_of_eval ?_)).mul_right (Octic.coprime_linear_of_eval ?_))))
  · rw [val]
    simp only [sub_self,mul_zero,zero_mul,add_zero]
    exact (add_pos (mul_pos (mul_pos (mul_pos wa (sub_pos.mpr qp)) (add_pos hp hm))
      (quad_pos hk _)) (mul_pos hd (mul_pos (sub_pos.mpr qp)
      (mul_pos (mul_pos (add_pos hp hn) (add_pos hp ht)) (add_pos hp hm))))).ne'
  · rw [val]
    simp only [sub_self,mul_zero,zero_mul,add_zero,zero_add]
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg wv
      (sub_neg.mpr qp)) (add_pos hq ht)) (quad_pos hk _)).ne
  · rw [val]
    simp only [neg_add_cancel,mul_zero,zero_mul,add_zero]
    exact (add_pos
      (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg wa (by linarith))
        (by linarith)) (quad_pos hk _))
      (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg wv (by linarith))
        (by linarith)) (quad_pos hk _))).ne'
  · rw [val]
    simp only [neg_add_cancel,mul_zero,zero_mul,add_zero]
    exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg wa
      (by linarith)) (by linarith)) (quad_pos hk _)).ne
  · rw [val]
    simp only [neg_add_cancel,mul_zero,zero_mul,add_zero,zero_add]
    exact (mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg wv (by linarith))
      (by linarith)) (quad_pos hk _)).ne'

/-- These seven distinct factors over the complex numbers exhaust the
    reduced denominator. The last two are nonreal conjugates. -/
def roots7 (k : ℝ × ℝ) : List ℂ :=
  [e.p,e.q,-(e.n:ℂ),-(e.t:ℂ),-(e.m:ℂ),TwoRate.point k,star (TwoRate.point k)]

theorem split {k : ℝ × ℝ} (hk : TwoRate.nonreal k) (z : ℂ) :
    (bottom e k).eval₂ Complex.ofRealHom z =
      ((roots7 e k).map (fun r => z-r)).prod := by
  have quadEq : (quad k).eval₂ Complex.ofRealHom z =
      (z-TwoRate.point k)*(z-star (TwoRate.point k)) := by
    have sq := Real.sq_sqrt (sub_nonneg.mpr hk.le)
    simp only [quad,eval₂_add,eval₂_pow,eval₂_mul,eval₂_C,eval₂_X,Complex.ofRealHom_eq_coe]
    apply Complex.ext <;> simp [TwoRate.point,pow_two,Complex.mul_im,Complex.mul_re] <;>
      nlinarith only [sq]
  simp only [bottom,tail,lin,eval₂_mul,eval₂_sub,eval₂_C,eval₂_X,Complex.ofRealHom_eq_coe,
    Complex.ofReal_neg,quadEq,roots7,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
  ring

theorem distinct {k : ℝ × ℝ} (hk : TwoRate.nonreal k) :
    (roots7 e k).Nodup ∧ 0 < (TwoRate.point k).im ∧ (star (TwoRate.point k)).im < 0 := by
  have im : 0 < (TwoRate.point k).im :=
    div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hk)) (by norm_num)
  have im' : (star (TwoRate.point k)).im < 0 := by simpa using neg_lt_zero.mpr im
  have diff : TwoRate.point k ≠ star (TwoRate.point k) :=
    fun z => (im'.trans im).ne (congrArg Complex.im z.symm)
  have ap (x : ℝ) : (x:ℂ) ≠ TwoRate.point k :=
    fun h => im.ne (by simpa using congrArg Complex.im h)
  have an (x : ℝ) : (x:ℂ) ≠ star (TwoRate.point k) :=
    fun h => im'.ne (by simpa using congrArg Complex.im h.symm)
  obtain ⟨hq,qp,_⟩ := e.positives
  obtain ⟨ht,tm,mn⟩ := e.negatives
  refine ⟨?_,im,im'⟩
  simp only [roots7,← Complex.ofReal_neg,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    List.nodup_nil,Complex.ofReal_inj,not_or,not_false_eq_true,and_true,ap,an,diff]
  all_goals repeat' first | constructor | linarith

end
end ChemProofs.CPERecovery.SharedSeven
