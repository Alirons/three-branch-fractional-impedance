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
    simp only [pow_two] at sq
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

open Model Model.Signal
set_option maxHeartbeats 800000 in
theorem shared_trace (s : Step) {d : ℝ} (hdBase : 0<d) {D : Branch}
    (hd : D.h=0) (wd : D.b=1) (zD : D.val e.p=0) :
    ∃ (K L : Network) (N : ℝ[X]), K.d=d ∧ L.d=d ∧
      K.A s=e.A ∧ K.B s=e.V ∧ L.A s=e.U ∧ L.B s=e.B ∧ K.D s=D ∧ L.D s=D ∧
      K.Distinct s ∧ L.Distinct s ∧ K.output s pulse = L.output s pulse ∧ ¬K.Equivalent L ∧
      Network.FitsTrace 7 N (bottom e (TwoRate.key D e.p)) (K.output s pulse) ∧
      (∀ J : Network, J.Distinct s → K.output s pulse=J.output s pulse →
        K.Equivalent J ∨ L.Equivalent J) := by
  obtain ⟨hq,qp,_⟩ := e.positives
  have hp := hq.trans qp
  have wd' : 0<D.b := by rw [wd]; norm_num
  have za : e.A.val e.p=0 := by rw [e.splitA]; ring
  have zv : e.V.val e.q=0 := by rw [e.splitV]; ring
  have zu : e.U.val e.p=0 := by rw [e.splitU]; ring
  have zb : e.B.val e.q=0 := by rw [e.splitB]; ring
  let A : Row := ⟨e.A,e.p,hp,za⟩
  let V : Row := ⟨e.V,e.q,hq,zv⟩
  let U : Row := ⟨e.U,e.p,hp,zu⟩
  let B : Row := ⟨e.B,e.q,hq,zb⟩
  have away (S : Branch) {n : ℝ} (hn : 0<n) (root : S.val (-n)=0) : S.P≠D.P := by
    intro eqn
    have val := congrArg (fun P : ℝ[X] => P.eval (-n)) eqn
    simp only [Branch.eval_P,root] at val
    exact (Collision.pure_negative D hd hn).ne val.symm
  obtain ⟨ht,tm,mn⟩ := e.negatives
  obtain ⟨ha,hv,hu,hb⟩ := e.conductances
  obtain ⟨wa,wv,wu,wb⟩ := e.weights
  have hA : DistinctPhysical e.A e.V D := ⟨fun pol => qp.ne' (Row.root_eq_of_denominator (R:=A) (S:=V) pol),
    away _ ht (by rw [e.splitA]; ring),away _ (ht.trans (tm.trans mn)) (by rw [e.splitV]; ring),
    ha,hv,hd,wa,wv,wd'⟩
  have hU : DistinctPhysical e.U e.B D := ⟨fun pol => qp.ne' (Row.root_eq_of_denominator (R:=U) (S:=B) pol),
    away _ (ht.trans tm) (by rw [e.splitU]; ring),away _ ht (by rw [e.splitB]; ring),
    hu,hb,hd,wu,wb,wd'⟩
  have fit := TwoRate.remove_common (e.sameImpedance d)
  have same : Same d e.A e.V D d e.U e.B D := by
    unfold Same den num
    unfold TwoRate.PairFits at fit
    linear_combination (X^2*D.P^2)*fit
  obtain ⟨K,k,ka,kv,kd⟩ := Network.realize s hdBase ha hv hd wa wv wd'
  obtain ⟨L,l,lu,lb,ld⟩ := Network.realize s hdBase hu hb hd wu wb wd'
  have dk : K.Distinct s := by rw [Network.distinct_iff,ka,kv,kd]; exact hA
  have dl : L.Distinct s := by rw [Network.distinct_iff,lu,lb,ld]; exact hU
  have eq : K.output s pulse = L.output s pulse := by
    rw [Network.impulse_iff,Network.same_iff,k,l,ka,kv,kd,lu,lb,ld]
    exact same
  have diff : ¬K.Equivalent L := by
    rw [Network.diff_iff s K L eq]
    unfold Network.parts
    rw [ka,kv,kd,lu,lb,ld]
    intro eqn
    unfold bag at eqn
    exact e.unequal (congrArg (fun M : Multiset Branch => M+{nominalD}) (add_right_cancel eqn))
  let key := TwoRate.key D e.p
  have hk := TwoRate.pure_key D hd hp zD
  have rep : top e D key * K.bottom s = K.properNum s * bottom e key := by
    unfold Network.bottom Network.properNum
    rw [ka,kv,kd]
    exact crossed e zD
  have obs := (K.trace_iff s).mpr (K.restore s (monic e key) (degree e key) (reduced e wd' hk) rep)
  exact ⟨K,L,_,k,l,ka,kv,lu,lb,kd,ld,dk,dl,eq,diff,obs,K.exhaustive s L dk dl eq diff⟩

end
end ChemProofs.CPERecovery.SharedSeven
