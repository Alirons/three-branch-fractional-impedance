module

public import ChemProofs.CPESignal
public import ChemProofs.CPEMeasured
import Mathlib.Tactic.Ring

/-! Exact input/output meaning of the impedance of a physical network. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Polynomial Signal
open scoped Polynomial
noncomputable section
variable (s : Step) (I J : Network)

def output (i : Trace) : Trace :=
  I.d • i + voltage (I.A s) i + voltage (I.B s) i + voltage (I.D s) i

theorem output_causal {i : Trace} (hi : Causal i) : Causal (I.output s i) := by
  intro k hk
  simp only [output,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hi k hk,voltage_init _ _ k hk.le]
  ring

/-- The terminal equation holds for every causal current, before any reduction
    of common polynomial factors. -/
theorem terminal {i : Trace} (hi : Causal i) :
    act (I.bottom s) (I.output s i) = act (I.top s) i := by
  have remove (a : Branch) (m : ℝ[X]) (eq : I.bottom s = m * a.P) :
      act (I.bottom s) (voltage a i) = act (m * (X^2 * C a.b)) i := by
    rw [eq,act_mul,branch_law a hi,← act_mul]
  have h1 := remove (I.A s) ((I.B s).P * (I.D s).P) (by unfold bottom den; ring)
  have h2 := remove (I.B s) ((I.A s).P * (I.D s).P) (by unfold bottom den; ring)
  have h3 := remove (I.D s) ((I.A s).P * (I.B s).P) (by unfold bottom den; ring)
  rw [output,map_add,map_add,map_add,h1,h2,h3,← act_C,← act_mul]
  simp only [← LinearMap.add_apply,← map_add]
  unfold top properNum num
  ring_nf

theorem response_of_transfer (h : I.H s = J.H s) {i : Trace} (hi : Causal i) :
    I.output s i = J.output s i := by
  have poly : I.top s * J.bottom s = J.top s * I.bottom s := (I.same_iff s J).mp h
  have eq : act (I.bottom s * J.bottom s) (I.output s i) =
      act (I.bottom s * J.bottom s) (J.output s i) := by
    calc
      _ = act (I.top s * J.bottom s) i := by
        rw [mul_comm (I.bottom s),act_mul,I.terminal s hi,← act_mul,mul_comm]
      _ = act (J.top s * I.bottom s) i := by rw [poly]
      _ = _ := by rw [mul_comm (J.top s),act_mul,act_mul,J.terminal s hi]
  have early : BoundedBelow (I.output s i - J.output s i) := by
    refine ⟨0,fun k hk => ?_⟩
    rw [Pi.sub_apply,I.output_causal s hi k hk,J.output_causal s hi k hk,sub_zero]
  rw [← sub_eq_zero,← map_sub,act_mul] at eq
  exact sub_eq_zero.mp (cancel_den (J.A s) (J.B s) (J.D s) early
    (cancel_den (I.A s) (I.B s) (I.D s) (shift_den (J.A s) (J.B s) (J.D s) early) eq))

/-- Equality of complete impulse responses is equivalent to equality in the
    rational function field. Poles need not be simple, visible or stable. -/
theorem impulse_iff : I.output s pulse = J.output s pulse ↔ I.H s = J.H s := by
  refine ⟨fun h => ?_,fun h => I.response_of_transfer s J h pulse_causal⟩
  apply (I.same_iff s J).mpr
  change I.top s * J.bottom s = J.top s * I.bottom s
  apply faithful
  rw [mul_comm (I.top s),mul_comm (J.top s),act_mul,act_mul,
      ← I.terminal s pulse_causal,← J.terminal s pulse_causal,h,← act_mul,← act_mul,
      mul_comm (J.bottom s)]

theorem all_inputs_iff :
    (∀ i : Trace, Causal i → I.output s i = J.output s i) ↔ I.H s = J.H s :=
  ⟨fun h => (I.impulse_iff s J).mp (h _ pulse_causal),
    fun h _ hi => I.response_of_transfer s J h hi⟩

/-- Definition of an observed fraction using only sequences and the data
    polynomials, independent of the model's rational expression. -/
def FitsTrace (k : ℕ) (N Q : ℝ[X]) (y : Trace) : Prop :=
  Q.Monic ∧ Q.natDegree = k ∧ IsCoprime N Q ∧ act Q y = act N pulse

theorem trace_iff {k : ℕ} {N Q : ℝ[X]} :
    FitsTrace k N Q (I.output s pulse) ↔ I.Observed s k N Q := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,?_⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,?_⟩⟩
  · apply (I.cross s h.1).mpr
    apply faithful
    rw [mul_comm (I.top s),act_mul,← I.terminal s pulse_causal,← act_mul,
        mul_comm Q,act_mul,h.2.2.2,← act_mul,mul_comm]
  · have rep := (I.cross s h.1).mp h.2.2.2
    obtain ⟨m,hm⟩ := h.2.2.1.symm.dvd_of_dvd_mul_left
      (show Q ∣ N * I.bottom s from ⟨I.top s,rep.symm.trans (mul_comm _ _)⟩)
    have tn : I.top s = N*m := by
      rw [hm] at rep
      apply mul_right_cancel₀ h.1.ne_zero
      rw [rep]; ring
    have h0 := I.terminal s pulse_causal
    rw [hm,tn,mul_comm Q,mul_comm N,act_mul,act_mul] at h0
    have he : act (I.bottom s) (act Q (I.output s pulse) - act N pulse) = 0 := by
      rw [hm,act_mul,map_sub,h0,sub_self,map_zero]
    have lower (P : ℝ[X]) {u : Trace} (a : Causal u) : BoundedBelow (act P u) := by
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨b,hb⟩ := hp
        obtain ⟨c,hc⟩ := hq
        refine ⟨min b c,fun k hk => ?_⟩
        rw [map_add,LinearMap.add_apply,Pi.add_apply,hb k (lt_min_iff.mp hk).1,
            hc k (lt_min_iff.mp hk).2,add_zero]
      | monomial n b =>
        refine ⟨-(n:ℤ),fun k hk => ?_⟩
        rw [← C_mul_X_pow_eq_monomial,act_mul,act_C,Pi.smul_apply,smul_eq_mul,
            act_pow,a _ (by omega),mul_zero]
    obtain ⟨b,hb⟩ := lower Q (I.output_causal s pulse_causal)
    obtain ⟨c,hc⟩ := lower N pulse_causal
    apply sub_eq_zero.mp
    apply cancel_den (I.A s) (I.B s) (I.D s) _ he
    refine ⟨min b c,fun k hk => ?_⟩
    rw [Pi.sub_apply,hb k (lt_min_iff.mp hk).1,hc k (lt_min_iff.mp hk).2,sub_zero]

theorem recover_nine {N Q : ℝ[X]} (o : FitsTrace 9 N Q (I.output s pulse))
    (same : I.output s pulse = J.output s pulse) : I.Equivalent J :=
  I.degree_nine s J ((I.trace_iff s).mp o) ((I.impulse_iff s J).mp same)

theorem count_traces (T : Fin 3 → Network) (distinct : ∀ i, (T i).Distinct s)
    (agree : ∀ i, (T 0).output s pulse = (T i).output s pulse) :
    ∃ i j, i ≠ j ∧ (T i).Equivalent (T j) :=
  at_most_two s T distinct (fun i => ((T 0).impulse_iff s (T i)).mp (agree i))

end
end ChemProofs.CPERecovery.Model.Network
