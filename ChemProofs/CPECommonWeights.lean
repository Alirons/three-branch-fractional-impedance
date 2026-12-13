module

public import ChemProofs.CPECommonJet
public import ChemProofs.CPEMeasured
import Mathlib.Tactic.LinearCombination

/-! Common-order partial fractions without adjoining any roots: for a tested
    h ≥ 0 evaluate the cleared sum at a positive real zero of its denominator. -/
@[expose] public section
namespace ChemProofs.CommonOrderCPE
open CPERecovery.Global Polynomial
open scoped Polynomial
noncomputable section

def weightAt (h : ℝ) : Rows → ℝ
  | [] => 0
  | r :: L => (if r.1 = h then r.2 else 0) + weightAt h L

theorem value_one (a : ℝ) (k : ℕ) :
    a * (base a k).eval 1 = ((k:ℝ)+1-a)*lag a k := by
  induction k with
  | zero => simp [base,lag,mul_comm]
  | succ k ih =>
    rw [base,eval_sub,eval_mul,eval_X,eval_C,one_mul,mul_sub,ih,lag,Nat.cast_succ]
    have h : (k:ℝ)+2 ≠ 0 := by positivity
    field_simp
    ring

theorem pos_root {a h : ℝ} (lo : 0<a) (hi : a<1) (n : ℕ) (hh : 0≤h) :
    ∃ z : ℝ, 0<z ∧ (branch a n h).eval z = 0 := by
  have l : (branch a n h).eval 0 < 0 := by
    rw [branch_zero]; exact neg_lt_zero.mpr (lag_pos lo hi _)
  have b : 0 < (base a (n+2)).eval 1 := by
    apply pos_of_mul_pos_right _ lo.le
    rw [value_one]
    have : (0:ℝ) ≤ ((n+2:ℕ):ℝ) := by positivity
    exact mul_pos (by linarith) (lag_pos lo hi _)
  have r : 0 < (branch a n h).eval 1 := by
    simpa [branch,delay] using add_pos_of_pos_of_nonneg b hh
  have cont : Continuous (fun z : ℝ => (branch a n h).eval z) := (branch a n h).continuous
  obtain ⟨z,hz,e⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ)≤1) cont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨l,r⟩)
  exact ⟨z,hz.1,e⟩

private theorem regular {P : ℝ[X]} {x : ℝ} (nz : P.eval x ≠ 0) : emb P ≠ 0 :=
  emb_nz (fun z => nz (by simp [z]))

theorem evaluate_weight {a h z : ℝ} {n : ℕ} (lo : 0<a) (hi : a<1)
    (hz : 0<z) (root : (branch a n h).eval z = 0) (L : Rows) :
    At (evalRingHom z) (emb (branch a n h) * sum a n L) (weightAt h L) := by
  induction L with
  | nil =>
    rw [sum,mul_zero,weightAt]
    exact ⟨0,1,by simp,by simp,by simp⟩
  | cons r rest ih =>
    rw [sum,mul_add,weightAt]
    apply At.add _ ih
    by_cases e : r.1 = h
    · rw [ite_eq_left e,e]
      have nz : (branch a n h).eval 0 ≠ 0 := by simp [(lag_pos lo hi (n+2)).ne']
      refine ⟨C r.2,1,by simp,?_,?_⟩
      · rw [map_one,div_one,mul_comm,div_mul_cancel₀ _ (regular nz)]
      · simp
    · rw [ite_eq_right e]
      have nz : (branch a n r.1).eval z ≠ 0 := by
        intro eq
        have sep : (r.1-h) * (delay n).eval z = 0 := by
          simp only [branch,eval_add,eval_mul,eval_C] at eq root
          linear_combination eq-root
        have dx : (delay n).eval z ≠ 0 := by simp [delay,hz.ne']
        exact e (sub_eq_zero.mp ((mul_eq_zero.mp sep).resolve_right dx))
      refine ⟨branch a n h * C r.2, branch a n r.1,nz,?_,?_⟩
      · rw [map_mul,mul_div_assoc]
      · change 0 = (branch a n h * C r.2).eval z / (branch a n r.1).eval z
        simp [root]

theorem identifiable {d e a c : ℝ} {n : ℕ} {L K : Rows}
    (la : 0<a) (ha : a<1) (lc : 0<c) (hc : c<1)
    (m : 0<mass L) (w : 0<mass K) (eq : record d a n L = record e c n K) :
    d=e ∧ a=c ∧ ∀ h : ℝ, 0≤h → weightAt h L = weightAt h K := by
  obtain ⟨de,ac⟩ := recover_order la ha lc hc m w eq
  subst e
  subst c
  have sums := mul_left_cancel₀ (emb_nz (delay_ne n)) (add_left_cancel eq)
  refine ⟨rfl,rfl,fun h hh => ?_⟩
  obtain ⟨z,hz,root⟩ := pos_root la ha n hh
  exact At.single (evaluate_weight la ha hz root L) (evaluate_weight la ha hz root K)
    (congrArg (fun f => emb (branch a n h) * f) sums)

end
end ChemProofs.CommonOrderCPE

namespace ChemProofs.CPERecovery.Model.Network
open CommonOrderCPE Global
noncomputable section
variable (s : Step)

def rows (I : Network) : CommonOrderCPE.Rows :=
  [((I.A s).h,(I.A s).b), ((I.B s).h,(I.B s).b), (0,(I.D s).b)]

def Uniform (I : Network) := I.first.cpe.a = I.pureCPE.a ∧ I.second.cpe.a = I.pureCPE.a

theorem uniform_record (I : Network) (h : I.Uniform) :
    I.H s = record I.d I.pureCPE.a 0 (I.rows s) := by
  rw [transfer]
  simp only [record,rows,CommonOrderCPE.sum,Global.response,Global.term,Branch.P,
    A,B,D,Leg.normal,CPE.normal,h.1,h.2,delay,pow_zero,one_mul,pow_two,map_mul,add_zero,add_assoc]

theorem uniform_identifiable {I J : Network} (a : I.Uniform) (b : J.Uniform) (e : I.H s = J.H s) :
    I.d=J.d ∧ I.pureCPE.a=J.pureCPE.a ∧ ∀ h : ℝ, 0≤h → weightAt h (I.rows s) = weightAt h (J.rows s) := by
  have pos (K : Network) : 0 < mass (K.rows s) :=
    add_pos (K.first.cpe.weight_pos s) (add_pos (K.second.cpe.weight_pos s)
      (add_pos_of_pos_of_nonneg (K.pureCPE.weight_pos s) le_rfl))
  rw [I.uniform_record s a,J.uniform_record s b] at e
  exact CommonOrderCPE.identifiable I.pureCPE.lo I.pureCPE.hi J.pureCPE.lo J.pureCPE.hi
    (pos I) (pos J) e

end
end ChemProofs.CPERecovery.Model.Network
