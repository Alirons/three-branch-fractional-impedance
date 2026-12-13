module

public import ChemProofs.CPECommonWeights
public import ChemProofs.CPEOcticDegree
public import ChemProofs.CPESeven
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Polynomial identities printed in Sections 2, 5 and 6. -/
@[expose] public section
namespace ChemProofs
open Polynomial CPERecovery CPERecovery.Global
open scoped Polynomial
noncomputable section
namespace CommonOrderCPE

theorem base_sum (a : ℝ) (T : ℕ) :
    base a T=X^(T+1)-∑ j ∈ Finset.range (T+1), C (lag a j)*X^(T-j) := by
  induction T with
  | zero => simp [base,lag]
  | succ T ih =>
    have eq : X*(∑ j ∈ Finset.range (T+1), C (lag a j)*X^(T-j)) =
        ∑ j ∈ Finset.range (T+1), C (lag a j)*X^(T+1-j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [show T+1-j=T-j+1 by have := Finset.mem_range.mp hj; omega,pow_succ]
      ring
    rw [base,ih,mul_sub,eq,Finset.sum_range_succ _ (T+1),Nat.sub_self,pow_zero,pow_succ _ (T+1)]
    ring

theorem common_variable (a h b : ℝ) (n : ℕ) :
    emb (delay n) * (emb (C b) / emb (branch a n h)) =
      emb (C b) / (emb (base a (n+2)) / emb (delay n) + emb (C h)) := by
  have nz := emb_nz (delay_ne n)
  rw [branch,map_add,map_mul,div_add' _ _ _ nz,div_div_eq_mul_div,mul_comm (emb (delay n)),
    div_mul_eq_mul_div]

end CommonOrderCPE

namespace CPERecovery
namespace Global

private theorem two_roots_divide {F : ℝ[X]} {p s : ℝ} (ne : p≠s)
    (hp : F.eval p=0) (hs : F.eval s=0) : (X-C p)*(X-C s) ∣ F := by
  obtain ⟨M,e⟩ := dvd_iff_isRoot.mpr (show IsRoot F p from hp)
  rw [e,eval_mul,eval_sub,eval_X,eval_C] at hs
  have z := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr ne.symm)
  exact e.symm ▸ mul_dvd_mul_left (X-C p) (dvd_iff_isRoot.mpr (show IsRoot M s from z))

/-- Divisibility before using the degree bound or the equality of the two branches. -/
theorem exclusive_divisibility {A B U V : Branch} {p s : ℝ} (h : pair A B=pair U V)
    (ps : p≠s) (ap : A.val p=0) (up : U.val p=0) (bp : B.val p≠0) (vp : V.val p≠0)
    (ar : A.val s=0) (ur : U.val s=0) (br : B.val s≠0) (vr : V.val s≠0) :
    (X-C p)^2*(X-C s)^2 ∣ C A.b*U.P-C U.b*A.P := by
  let L := (X-C p)*(X-C s)
  have a : L ∣ A.P := two_roots_divide ps (by rwa [Branch.eval_P]) (by rwa [Branch.eval_P])
  have u : L ∣ U.P := two_roots_divide ps (by rwa [Branch.eval_P]) (by rwa [Branch.eval_P])
  have cop (D : Branch) (x : D.val p≠0) (y : D.val s≠0) : IsCoprime L D.P :=
    ((Octic.coprime_linear_of_eval (F:=D.P) (r:=p) (by rwa [Branch.eval_P])).mul_right
      (Octic.coprime_linear_of_eval (by rwa [Branch.eval_P]))).symm
  have cop' := (cop B bp br).mul_right (cop V vp vr)
  rw [← mul_pow,pow_two]
  apply (cop'.mul_left cop').dvd_of_dvd_mul_right
  apply dvd_trans (mul_dvd_mul a u)
  have e := pair_cross h
  unfold pairNum at e
  refine ⟨C V.b*B.P-C B.b*V.P,?_⟩
  linear_combination e

end Global

theorem cancelled_factors (z : ℝ) :
    nominalA.val z=(3*z+1)*(16*z^2+3*z-3)/48 ∧
    nominalB.val z=(3*z+1)*(432*z^2+15*z-35)/1296 ∧
    nominalA.slope (-(1/3))≠0 ∧ nominalB.slope (-(1/3))≠0 := by
  norm_num [Branch.val,Branch.e,Branch.v,Branch.w,Branch.slope,nominalA,nominalB]
  constructor <;> ring

end CPERecovery
end
end ChemProofs
