module

public import ChemProofs.CPEComponents
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.LinearCombination

/-! Time-domain semantics. X acts as the forward shift on bilateral sequences.
    All inputs and initial states vanish at negative times. No analytic convergence
    or stability of a pole expansion is needed. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Signal
open Polynomial
open scoped Polynomial
noncomputable section

abbrev Trace := ℤ → ℝ
def Causal (u : Trace) := ∀ k : ℤ, k < 0 → u k = 0
def pulse : Trace := fun k => if k = 0 then 1 else 0
theorem pulse_causal : Causal pulse := fun _ h => ite_eq_right h.ne

/-- The voltage register before sample k contains u(k), u(k-1), u(k-2). -/
def register (a : Branch) (i : Trace) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0,0,0)
  | n+1 =>
    let t := register a i n
    ((a.a-a.h)*t.1 + a.v*t.2.1 + a.w*t.2.2 + a.b*i n, t.1, t.2.1)

def voltage (a : Branch) (i : Trace) : Trace := fun k => (register a i k.toNat).1

theorem voltage_init (a : Branch) (i : Trace) (k : ℤ) (h : k ≤ 0) : voltage a i k = 0 := by
  simp [voltage,show k.toNat = 0 by omega,register]

theorem update (a : Branch) {i : Trace} (hi : Causal i) (k : ℤ) :
    voltage a i (k+1) = (a.a-a.h)*voltage a i k + a.v*voltage a i (k-1) +
      a.w*voltage a i (k-2) + a.b*i k := by
  by_cases h : k < 0
  · rw [voltage_init a i _ (by omega),voltage_init a i k (by omega),
        voltage_init a i (k-1) (by omega),voltage_init a i (k-2) (by omega),hi k h]
    ring
  have prev (n : ℕ) : (register a i n).2.1 = (register a i (n-1)).1 := by
    cases n <;> rfl
  have prev2 (n : ℕ) : (register a i n).2.2 = (register a i (n-2)).1 := by
    cases n with
    | zero => rfl
    | succ n => exact prev n
  unfold voltage
  rw [show (k+1).toNat = k.toNat+1 by omega,register]
  simp only [prev,prev2,show (k.toNat : ℤ) = k by omega,
    show (k-1).toNat = k.toNat-1 by omega,show (k-2).toNat = k.toNat-2 by omega]

def shift : Module.End ℝ Trace where
  toFun u k := u (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act : ℝ[X] →ₐ[ℝ] Module.End ℝ Trace := aeval shift

theorem act_mul (P Q : ℝ[X]) (u : Trace) : act (P*Q) u = act P (act Q u) := by
  rw [map_mul]; rfl

theorem act_C (b : ℝ) (u : Trace) : act (C b) u = b • u := by
  rw [show C b = algebraMap ℝ ℝ[X] b from rfl, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
  rfl

theorem act_X (u : Trace) (k : ℤ) : act X u k = u (k+1) := by
  unfold act
  rw [aeval_X]; rfl

theorem act_pow (u : Trace) (n : ℕ) (k : ℤ) : act (X^n) u k = u (k+n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',act_mul,act_X,ih,show k+1+(n:ℤ) = k+↑(n+1) by omega]

theorem cubic (a : Branch) (u : Trace) (k : ℤ) :
    act a.P u k = u (k+3) + (a.h-a.a)*u (k+2) - a.v*u (k+1) - a.w*u k := by
  rw [a.polynomial_form]
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,Pi.add_apply,
    Pi.sub_apply,act_mul,act_C,Pi.smul_apply,smul_eq_mul,act_pow,act_X,Branch.e]
  norm_num
  ring

/-- Clearing the two lags in the register equation gives exactly D(X)u=bX²i. -/
theorem branch_law (a : Branch) {i : Trace} (hi : Causal i) :
    act a.P (voltage a i) = act (X^2 * C a.b) i := by
  funext k
  have e := update a hi (k+2)
  rw [show k+2+1 = k+3 by omega,show k+2-1 = k+1 by omega,show k+2-2 = k by omega] at e
  rw [cubic,act_mul,act_pow,act_C]
  norm_num [Pi.smul_apply]
  linear_combination e

/-- Reading the impulse at -n extracts the coefficient of X^n. -/
theorem read_coeff (P : ℝ[X]) (n : ℕ) : act P pulse (-(n : ℤ)) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,Pi.add_apply,hp,hq,coeff_add]
  | monomial m b =>
    rw [← C_mul_X_pow_eq_monomial,act_mul,act_C,Pi.smul_apply,smul_eq_mul,act_pow,coeff_C_mul_X_pow]
    by_cases h : m = n
    · simp [pulse,h]
    · simp [pulse,Ne.symm h,show -(n:ℤ) + (m:ℤ) ≠ 0 by omega]

theorem faithful {P Q : ℝ[X]} (h : act P pulse = act Q pulse) : P = Q := by
  ext n
  rw [← read_coeff, ← read_coeff,h]

/-- Finite shifts may move the first nonzero index into the negative half-line. -/
def BoundedBelow (u : Trace) := ∃ b : ℤ, ∀ k : ℤ, k < b → u k = 0

theorem shifted (a : Branch) {u : Trace} (h : BoundedBelow u) : BoundedBelow (act a.P u) := by
  obtain ⟨b,h⟩ := h
  refine ⟨b-3,?_⟩
  intro k hk
  rw [cubic,h (k+3) (by omega),h (k+2) (by omega),h (k+1) (by omega),h k (by omega)]
  ring

theorem kill (a : Branch) {u : Trace} (h : BoundedBelow u) (z : act a.P u = 0) : u = 0 := by
  obtain ⟨b,h⟩ := h
  have early (n : ℕ) : ∀ k : ℤ, k < b+n → u k = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro k hk
      have e := congrFun z (k-3)
      rw [cubic,show k-3+3 = k by omega,ih (k-3+2) (by omega),
          ih (k-3+1) (by omega),ih (k-3) (by omega)] at e
      simpa using e
  funext k
  exact early ((k-b).toNat+1) k (by omega)

theorem cancel_den (a b c : Branch) {u : Trace} (h : BoundedBelow u)
    (z : act (den a b c) u = 0) : u = 0 := by
  rw [den,act_mul,act_mul] at z
  exact kill c h (kill b (shifted c h) (kill a (shifted b (shifted c h)) z))

theorem shift_den (a b c : Branch) {u : Trace} (h : BoundedBelow u) :
    BoundedBelow (act (den a b c) u) := by
  rw [den,act_mul,act_mul]
  exact shifted a (shifted b (shifted c h))

end
end ChemProofs.CPERecovery.Model.Signal
