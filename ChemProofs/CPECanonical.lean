module

public import ChemProofs.CPETraceRecovery
import Mathlib.FieldTheory.RatFunc.Basic

/-! The monic reduced pair used to state a degree hypothesis always exists
    and is unique. The observable predicate itself only involves the trace. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Signal Polynomial Global
open scoped Polynomial
noncomputable section

theorem unique_pair {y : Trace} {N Q M R : ℝ[X]} {i j : ℕ}
    (x : FitsTrace i N Q y) (z : FitsTrace j M R y) : N=M ∧ Q=R ∧ i=j := by
  have eq : N*R=M*Q := by
    apply faithful
    rw [mul_comm N,act_mul,← x.2.2.2,← act_mul,mul_comm R,act_mul,
      z.2.2.2,← act_mul,mul_comm]
  have qr := x.2.2.1.symm.dvd_of_dvd_mul_left (show Q ∣ N*R from ⟨M,eq.trans (mul_comm _ _)⟩)
  have rq := z.2.2.1.symm.dvd_of_dvd_mul_left (show R ∣ M*Q from ⟨N,eq.symm.trans (mul_comm _ _)⟩)
  have h := eq_of_monic_of_dvd_of_natDegree_le x.1 z.1 qr (natDegree_le_of_dvd rq x.1.ne_zero)
  subst R
  exact ⟨mul_right_cancel₀ x.1.ne_zero eq,rfl,x.2.1.symm.trans z.2.1⟩

variable (s : Step) (K L : Network)

theorem canonical :
    ∃! f : ℝ[X] × ℝ[X], FitsTrace f.2.natDegree f.1 f.2 (K.output s pulse) := by
  let e := RatFunc.toFractionRingAlgEquiv ℝ ℝ[X]
  let t := e.symm (K.H s)
  have h : K.H s = emb t.num / emb t.denom := by
    have eq := congrArg e (RatFunc.num_div_denom t)
    rw [map_div₀,e.commutes,e.commutes] at eq
    exact (e.apply_symm_apply (K.H s)).symm.trans eq.symm
  have o : FitsTrace t.denom.natDegree t.num t.denom (K.output s pulse) :=
    (K.trace_iff s).mpr ⟨t.monic_denom,rfl,t.isCoprime_num_denom,h⟩
  refine ⟨(t.num,t.denom),o,?_⟩
  rintro ⟨N,Q⟩ obs
  obtain ⟨a,b,_⟩ := unique_pair obs o
  exact Prod.ext a b

theorem record_equivalence :
    (∀ i, Causal i → K.output s i = L.output s i) ↔
      ∃ (N Q : ℝ[X]), FitsTrace Q.natDegree N Q (K.output s pulse) ∧
        FitsTrace Q.natDegree N Q (L.output s pulse) := by
  constructor
  · intro h
    obtain ⟨⟨N,Q⟩,o,_⟩ := K.canonical s
    exact ⟨N,Q,o,h _ pulse_causal ▸ o⟩
  · rintro ⟨N,Q,a,b⟩
    exact (K.all_inputs_iff s L).mpr (((K.trace_iff s).mp a).2.2.2.trans
      ((L.trace_iff s).mp b).2.2.2.symm)

end
end ChemProofs.CPERecovery.Model.Network
