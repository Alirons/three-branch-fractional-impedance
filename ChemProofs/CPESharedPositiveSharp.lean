module

public import ChemProofs.CPEGlobalCount
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-! Two realizations attaining the bound with a positive pole actually shared. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Global
open Polynomial
noncomputable section

/-- A pure branch can have any prescribed positive pole strictly below one. -/
theorem pure_at_pole {p : ℝ} (hp : 0<p) (h1 : p<1) :
    ∃ D : Branch, D.h=0 ∧ D.b=1 ∧ D.val p=0 := by
  let g (a : ℝ) := -p^3+a*p^2+(a*(1-a)/2)*p+(2-a)/3*(a*(1-a)/2)
  have left : g 0<0 := by simpa [g] using neg_lt_zero.mpr (pow_pos hp 3)
  have right : 0<g 1 := by
    dsimp [g]
    nlinarith only [mul_pos (sq_pos_of_pos hp) (sub_pos.mpr h1)]
  have cont : Continuous g := by unfold g; fun_prop
  obtain ⟨a,ha,zero⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) cont.continuousOn
    (show 0∈Set.Icc (g 0) (g 1) from ⟨left.le,right.le⟩)
  change g a=0 at zero
  have a₀ : 0<a := lt_of_le_of_ne ha.1 (fun e => left.ne (e.symm ▸ zero))
  have a₁ : a<1 := lt_of_le_of_ne ha.2 (fun e => right.ne' (e ▸ zero))
  refine ⟨⟨a,0,1,a₀,a₁⟩,rfl,rfl,?_⟩
  dsimp [Branch.val,Branch.e,Branch.v,Branch.w]
  dsimp [g] at zero
  linear_combination -zero

/-- Both realizations have a positive pole shared by the pure CPE and a resistive
    branch. All three cubic denominators remain distinct in each realization. -/
theorem two_attained_shared_positive (d : ℝ) : ∃ (A B D U V : Branch) (p : ℝ),
    DistinctPhysical A B D ∧ DistinctPhysical U V D ∧
    0<p ∧ A.val p=0 ∧ U.val p=0 ∧ D.val p=0 ∧
    Same d A B D d U V D ∧ bag A B D≠bag U V D := by
  obtain ⟨e⟩ := Octic.circuit_pair_exists
  obtain ⟨hq,qp,ps⟩ := e.positives
  have hp := hq.trans qp
  obtain ⟨s,hs,sz⟩ := Collision.pure_pos_root
  have sSame := nominalD.positive_unique (hp.trans ps) (show 0<s by linarith [hs.1]) e.pureRoot sz
  have p₁ := ps.trans_le (sSame.trans_le hs.2)
  obtain ⟨D,hd,wd,zD⟩ := pure_at_pole hp p₁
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
  refine ⟨e.A,e.V,D,e.U,e.B,e.p,hA,hU,hp,za,zu,zD,?_,?_⟩
  · unfold Same den num
    unfold TwoRate.PairFits at fit
    linear_combination (X^2*D.P^2)*fit
  · intro eqn
    unfold bag at eqn
    exact e.unequal (congrArg (fun M : Multiset Branch => M+{nominalD}) (add_right_cancel eqn))

end
end ChemProofs.CPERecovery.Global

#print axioms ChemProofs.CPERecovery.Global.at_most_two_distinct_denominators
#print axioms ChemProofs.CPERecovery.Global.two_attained_shared_positive
