module

public import ChemProofs.CommonOrderCPE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact cancellation of a pole in the three-branch, heterogeneous-order GL model. -/

@[expose] public section

namespace ChemProofs.HeterogeneousCPE

noncomputable section

/-- The repository's finite-memory branch polynomial at memory index T = 2. -/
def branchAtTwo (a h z : ℝ) : ℝ :=
  (CommonOrderCPE.branch a 0 h).eval z

private theorem branchAtTwo_eq (a h z : ℝ) :
    branchAtTwo a h z =
      z ^ 3 + (h - a) * z ^ 2 - a * (1 - a) / 2 * z -
        (2 - a) / 3 * (a * (1 - a) / 2) := by
  norm_num [branchAtTwo, CommonOrderCPE.branch, CommonOrderCPE.base,
    CommonOrderCPE.delay, CommonOrderCPE.lag] <;> ring

/-- Necessary coefficient tests for a cubic z^3 + e*z^2 - v*z - w. -/
theorem admissible_coefficients {a v w : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hv : v = a * (1 - a) / 2) (hw : w = (2 - a) / 3 * v) :
    0 < v ∧ v ≤ 1 / 8 ∧ 2 * v - 3 * w = a * v ∧ 0 < 2 * v - 3 * w := by
  have hp : 0 < v := by
    rw [hv]
    exact div_pos (mul_pos ha (sub_pos.mpr ha')) (by norm_num)
  have hupper : v ≤ 1 / 8 := by
    rw [hv]
    nlinarith [sq_nonneg (a - 1 / 2)]
  have hid : 2 * v - 3 * w = a * v := by
    rw [hw]
    ring
  refine ⟨hp, hupper, hid, ?_⟩
  rw [hid]
  exact mul_pos ha hp

def first (z : ℝ) : ℝ := branchAtTwo (1 / 2) (49 / 48) z
def second (z : ℝ) : ℝ := branchAtTwo (5 / 6) (173 / 144) z
def pureBranch (z : ℝ) : ℝ := branchAtTwo (1 / 3) 0 z

def firstCofactor (z : ℝ) : ℝ := 16 * z ^ 2 + 3 * z - 3
def secondCofactor (z : ℝ) : ℝ := 432 * z ^ 2 + 15 * z - 35

theorem branch_factorizations (z : ℝ) :
    48 * first z = (3 * z + 1) * firstCofactor z ∧
    1296 * second z = (3 * z + 1) * secondCofactor z := by
  constructor <;> simp only [first, second, branchAtTwo_eq, firstCofactor, secondCofactor] <;> ring

/-- Each resistive branch has a simple pole here; the third branch is regular. -/
theorem values_at_shared_root :
    first (-(1 / 3)) = 0 ∧ second (-(1 / 3)) = 0 ∧
    firstCofactor (-(1 / 3)) = -(20 / 9) ∧ secondCofactor (-(1 / 3)) = 8 ∧
    pureBranch (-(1 / 3)) = -(8 / 81) := by
  norm_num [first, second, pureBranch, branchAtTwo_eq, firstCofactor, secondCofactor]

/-- Cross multiplication identifies the sum with a rational function whose
denominator is nonzero at the shared root, without dividing by zero there. -/
theorem cancellation_identity (z : ℝ) :
    (15 * second z + 2 * first z) * (firstCofactor z * secondCofactor z) =
      (144 * (816 * z - 229)) * (first z * second z) := by
  simp only [first, second, branchAtTwo_eq, firstCofactor, secondCofactor]
  ring

end
end ChemProofs.HeterogeneousCPE
