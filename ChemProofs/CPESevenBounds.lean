module

public import ChemProofs.CPESeven
public import ChemProofs.CPEDoubleCancellationImpedance
import Mathlib.Tactic.FunProp

/-! Section 6. Strict endpoint bounds in the degree-seven uniqueness
    example, including the numerical rejection of the alternative. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network.Seven
open Polynomial Collision.DoubleCancellation
noncomputable section

theorem rejection {q n m : ℝ} (hq : q ∈ Set.Ioo (2678/10000:ℝ) (2679/10000))
    (hn : n ∈ Set.Ioo (5367/10000:ℝ) (5368/10000))
    (hm : m ∈ Set.Ioo (3025/10000:ℝ) (3026/10000)) :
    let V := q*(n+m)-n*m
    0<V ∧ V<62524/1000000 ∧ 2-3*(q*n*m)/V<0 ∧ ¬PhysicalPoleTest q n m := by
  have q0 : 0<q := by linarith [hq.1]
  have n0 : 0<n := by linarith [hn.1]
  have m0 : 0<m := by linarith [hm.1]
  have nm := mul_le_mul hn.1.le hm.1.le (by norm_num) n0.le
  have nm' := mul_le_mul hn.2.le hm.2.le m0.le (by norm_num)
  have lo := mul_le_mul hq.1.le (add_le_add hn.1.le hm.1.le) (by norm_num) q0.le
  have hi := mul_le_mul hq.2.le (add_le_add hn.2.le hm.2.le) (add_pos n0 m0).le (by norm_num)
  have w := mul_le_mul hq.1.le nm (by norm_num) q0.le
  have pos : 0<q*(n+m)-n*m := by linarith only [lo,nm']
  have bd : q*(n+m)-n*m<62524/1000000 := by linarith only [hi,nm]
  have bad : 2-3*(q*n*m)/(q*(n+m)-n*m)<0 := by
    apply sub_neg.mpr
    apply (lt_div_iff₀ pos).mpr
    linarith only [w,bd]
  exact ⟨pos,bd,bad,fun h => bad.not_ge h.2.1.le⟩

theorem labels :
    ∃ p q n m : ℝ,
      p ∈ Set.Ioo (3492/10000:ℝ) (3493/10000) ∧
      q ∈ Set.Ioo (2678/10000:ℝ) (2679/10000) ∧
      n ∈ Set.Ioo (5367/10000:ℝ) (5368/10000) ∧
      m ∈ Set.Ioo (3025/10000:ℝ) (3026/10000) ∧
      quadA.eval p=0 ∧ quadA.eval (-n)=0 ∧ quadB.eval q=0 ∧ quadB.eval (-m)=0 ∧
      Q.eval p=0 ∧ Q.eval q=0 ∧ Q.eval (-n)=0 ∧ Q.eval (-m)=0 ∧
      0<q*(n+m)-n*m ∧ q*(n+m)-n*m<62524/1000000 ∧
      2-3*(q*n*m)/(q*(n+m)-n*m)<0 ∧ ¬PhysicalPoleTest q n m := by
  have between (P : Polynomial ℝ) (sign l u : ℝ) (hl : l≤u)
      (b : P.eval (sign*l)<0 ∧ 0<P.eval (sign*u)) :
      ∃ x ∈ Set.Ioo l u, P.eval (sign*x)=0 := by
    have cont : Continuous (fun x => P.eval (sign*x)) := by fun_prop
    exact intermediate_value_Ioo hl cont.continuousOn b
  obtain ⟨p,hp,zp⟩ := between quadA 1 (3492/10000) (3493/10000)
    (by norm_num) (by norm_num [quadA])
  obtain ⟨q,hq,zq⟩ := between quadB 1 (2678/10000) (2679/10000)
    (by norm_num) (by norm_num [quadB])
  obtain ⟨n,hn,zn⟩ := between quadA (-1) (5367/10000) (5368/10000)
    (by norm_num) (by norm_num [quadA])
  obtain ⟨m,hm,zm⟩ := between quadB (-1) (3025/10000) (3026/10000)
    (by norm_num) (by norm_num [quadB])
  simp only [one_mul,neg_one_mul] at zp zq zn zm
  refine ⟨p,q,n,m,hp,hq,hn,hm,zp,zn,zq,zm,?_,?_,?_,?_,rejection hq hn hm⟩
  all_goals simp [Q,zp,zq,zn,zm]

end
end ChemProofs.CPERecovery.Model.Network.Seven
