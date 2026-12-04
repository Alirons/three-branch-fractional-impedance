module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-memory Grünwald–Letnikov coefficients and branch polynomials. -/

@[expose] public section

namespace ChemProofs.CommonOrderCPE

open Polynomial
open scoped BigOperators Polynomial

noncomputable section

/-- Absolute values of the negative binomial coefficients at lags 1, 2, ... . -/
def lag (a : ℝ) : ℕ → ℝ
  | 0 => a
  | k + 1 => (((k : ℝ) + 1 - a) / ((k : ℝ) + 2)) * lag a k

theorem lag_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1) (k : ℕ) : 0 < lag a k := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    have hk : 0 ≤ (k : ℝ) := by positivity
    exact mul_pos (div_pos (by linarith) (by positivity)) ih

def base (a : ℝ) : ℕ → ℝ[X]
  | 0 => X - C a
  | k + 1 => X * base a k - C (lag a (k + 1))

/-- Written as a product to expose the double zero at the origin. -/
def delay (n : ℕ) : ℝ[X] := X ^ n * X * X

def branch (a : ℝ) (n : ℕ) (h : ℝ) : ℝ[X] :=
  base a (n + 2) + C h * delay n

@[simp] theorem base_zero (a : ℝ) (k : ℕ) : (base a k).eval 0 = -lag a k := by
  cases k <;> simp [base, lag]

@[simp] theorem base_slope (a : ℝ) (k : ℕ) :
    (base a (k + 1)).derivative.eval 0 = -lag a k := by
  simp [base, derivative_mul]

@[simp] theorem delay_zero (n : ℕ) : (delay n).eval 0 = 0 := by simp [delay]
@[simp] theorem delay_slope (n : ℕ) : (delay n).derivative.eval 0 = 0 := by
  simp [delay, derivative_mul]

theorem delay_ne (n : ℕ) : delay n ≠ 0 := by simp [delay]

@[simp] theorem branch_zero (a : ℝ) (n : ℕ) (h : ℝ) :
    (branch a n h).eval 0 = -lag a (n + 2) := by simp [branch]

end
end ChemProofs.CommonOrderCPE
