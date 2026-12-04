module

public import ChemProofs.CPERecovery
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Equality of the two-branch record fixes the sum of its weights. -/

@[expose] public section
namespace ChemProofs.CPERecovery.TwoRate

open Polynomial
open scoped Polynomial
noncomputable section

def PairFits (A B U V : Branch) :=
  (C A.b*B.P+C B.b*A.P)*(U.P*V.P) = (C U.b*V.P+C V.b*U.P)*(A.P*B.P)

theorem remove_common {d e : ℝ} {A B D U V : Branch} (eqn : Same d A B D e U V D) :
    PairFits A B U V := by
  have nonzero : D.P ≠ 0 := by
    intro z
    have atZero := congrArg (fun p : ℝ[X] => p.eval 0) z
    simp [Branch.eval_P,Branch.val] at atZero
    linarith [D.w_pos]
  have h := (baseline eqn).2
  unfold PairFits
  apply mul_left_cancel₀ (pow_ne_zero 2 nonzero)
  unfold Fits den num at h
  linear_combination h

private theorem coeffs (A B I : Branch) :
    ((A.P*B.P)*I.P).coeff 9 = 1 ∧ (A.P*B.P).coeff 6 = 1 := by
  simp only [Branch.polynomial_form]
  constructor <;> compute_degree!

theorem mass_eq {A B U V : Branch} (h : PairFits A B U V) : A.b+B.b=U.b+V.b := by
  have pp : C A.b*((B.P*U.P)*V.P)+C B.b*((A.P*U.P)*V.P) =
      C U.b*((V.P*A.P)*B.P)+C V.b*((U.P*A.P)*B.P) := by
    unfold PairFits at h
    linear_combination h
  have e := congrArg (fun p : ℝ[X] => p.coeff 9) pp
  simpa only [coeff_add,coeff_C_mul,(coeffs B U V).1,(coeffs A U V).1,
    (coeffs V A B).1,(coeffs U A B).1,mul_one] using e

end
end ChemProofs.CPERecovery.TwoRate
