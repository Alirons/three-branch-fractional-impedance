module

public import ChemProofs.CPEPolynomialDetails
public import ChemProofs.CPESignal
public import ChemProofs.CPEObservedCancellation
import Mathlib.Tactic.LinearCombination

/-! Index-independent finite-memory comparison and symmetry of the cancellation test. -/
@[expose] public section
namespace ChemProofs
open CPERecovery CPERecovery.Global CPERecovery.Model CPERecovery.Model.Signal Polynomial
open scoped Polynomial
noncomputable section

namespace CommonOrderCPE

theorem base_action (a : ℝ) (u : Trace) (T : ℕ) (k : ℤ) :
    act (base a T) u k = u (k+T+1) -
      ∑ j ∈ Finset.range (T+1), lag a j * u (k+T-j) := by
  induction T generalizing k with
  | zero =>
    simp [base,lag,act_X,act_C]
  | succ T ih =>
    rw [base,map_sub,LinearMap.sub_apply,Pi.sub_apply,act_mul,act_X,ih,act_C,
      Pi.smul_apply,smul_eq_mul,Finset.sum_range_succ _ (T+1)]
    rw [show k + 1 + (T:ℤ) = k + ↑(T+1) by omega,
        show k + ↑(T+1) - (↑(T+1):ℤ)=k by omega]
    ring

/-- The cleared polynomial law is equivalent to the update at every
sample, with T=n+2. This includes zero-extended causal traces. -/
theorem memory_equation (a h b : ℝ) (n : ℕ) (u i : Trace) :
    (∀ k : ℤ, u (k+1)=(∑ j ∈ Finset.range (n+2+1), lag a j*u (k-j))-h*u k+b*i k) ↔
      act (branch a n h) u=act (delay n*C b) i := by
  have delayed (v : Trace) (k : ℤ) : act (delay n) v k = v (k+↑(n+2:ℕ)) := by
    rw [show delay n = X^(n+2) by rw [delay,pow_succ,pow_succ],act_pow]
  have atK (k : ℤ) : act (branch a n h) u k =
      u (k+↑(n+2:ℕ)+1)-(∑ j ∈ Finset.range (n+2+1), lag a j*u (k+↑(n+2:ℕ)-j))
        +h*u (k+↑(n+2:ℕ)) := by
    rw [branch,map_add,LinearMap.add_apply,Pi.add_apply,base_action,act_mul,act_C,
      Pi.smul_apply,smul_eq_mul,delayed]
  have rhs (k : ℤ) : act (delay n*C b) i k=b*i (k+↑(n+2:ℕ)) := by
    rw [act_mul,delayed,act_C,Pi.smul_apply,smul_eq_mul]
  constructor
  · intro law
    funext k
    rw [atK,rhs,law]
    ring
  · intro eq k
    have v := congrFun eq (k-↑(n+2:ℕ))
    rw [atK,rhs,sub_add_cancel] at v
    linear_combination v

/-- Any finite list of transformed branches satisfying the cleared
equations sums to exactly the common-order rational record. -/
theorem summed_record {a : ℝ} (lo : 0<a) (hi : a<1) (d : ℝ) (n : ℕ)
    (T : ℝ × ℝ → CPERecovery.Global.Field) (L : Rows)
    (law : ∀ r ∈ L, emb (branch a n r.1)*T r=emb (delay n*C r.2)) :
    emb (C d)+(L.map T).sum=record d a n L := by
  unfold record
  congr 1
  induction L with
  | nil => simp [sum]
  | cons r L ih =>
    have nz : branch a n r.1 ≠ 0 := by
      intro e
      have z := branch_zero a n r.1
      rw [e,eval_zero] at z
      linarith [lag_pos lo hi (n+2)]
    have one : T r=emb (delay n)*(emb (C r.2)/emb (branch a n r.1)) := by
      rw [← mul_div_assoc,eq_div_iff (emb_nz nz),mul_comm (T r),law r (by simp),map_mul]
    rw [List.map_cons,List.sum_cons,one,sum,mul_add,ih (fun u m => law u (List.mem_cons_of_mem r m))]

end CommonOrderCPE

namespace CPERecovery.Model.Network
open Hidden Octic.Observation Collision.DoubleCancellation

/-- Either resistive label may supply the absent simple root. -/
theorem cancellation_either (s : Step) (I : Network) {N Q : ℝ[X]} {k : ℕ}
    (o : FitsTrace k N Q (I.output s pulse)) (pos : Three Q)
    {t : ℝ} (ht : 0<t)
    (incident : ((I.A s).val (-t)=0 ∧ (I.A s).slope (-t)≠0) ∨
      ((I.B s).val (-t)=0 ∧ (I.B s).slope (-t)≠0))
    (missing : Q.eval (-t)≠0) :
    ∃ (K : Network) (p q n m : ℝ), (K=I ∨ K=I.swap) ∧
      0<p ∧ 0<q ∧ p≠q ∧ 0<m ∧ m<t ∧ t<n ∧
      Factors (K.A s) p n t ∧ Factors (K.B s) q m t ∧
      Balance (K.A s) (K.B s) p q n m t ∧
      ((∃ J : Network, I.output s pulse=J.output s pulse ∧ ¬ I.Equivalent J) ↔
        PhysicalPoleTest p n m ∧ PhysicalPoleTest q n m) := by
  have a : (I.A s).val (-t)=0 ∧ (I.A s).slope (-t)≠0 := by
    rcases incident with h|⟨z,b⟩
    · exact h
    · rw [I.swap_response s] at o
      obtain ⟨za,sa,_⟩ := I.swap.missing_negative s o ht z b missing
      exact ⟨za,sa⟩
  exact I.cancellation_from_record s o pos ht a.1 a.2 missing

end CPERecovery.Model.Network
end
end ChemProofs
