module

public import ChemProofs.CPEComponents
public import ChemProofs.CPECoprimeIdentification
public import ChemProofs.CPESharedPositiveSharp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The observed rational function includes d and X².  Its degree is never
    supplied as a hypothesis about the auxiliary fraction F. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Polynomial
open scoped Polynomial
open Global
noncomputable section
variable (s : Step) (I J : Network)

def bottom : ℝ[X] := den (I.A s) (I.B s) (I.D s)
def properNum : ℝ[X] := num (I.A s) (I.B s) (I.D s)
def top : ℝ[X] := C I.d * I.bottom s + X^2 * I.properNum s
def H : Global.Field := emb (I.top s) / emb (I.bottom s)
def Observed (k : ℕ) (N Q : ℝ[X]) : Prop :=
  Q.Monic ∧ Q.natDegree = k ∧ IsCoprime N Q ∧ I.H s = emb N / emb Q

theorem bottom_ne : I.bottom s ≠ 0 :=
  ((CoprimeCubics.cubic_monic (I.A s)).mul
    ((CoprimeCubics.cubic_monic (I.B s)).mul (CoprimeCubics.cubic_monic (I.D s)))).ne_zero

theorem bottom_zero : (I.bottom s).eval 0 ≠ 0 := by
  have nz (a : Branch) : a.P.eval 0 ≠ 0 := by
    simpa [Branch.eval_P,Branch.val] using (neg_ne_zero.mpr a.w_pos.ne')
  simp only [bottom,den,eval_mul]
  exact mul_ne_zero (nz _) (mul_ne_zero (nz _) (nz _))

theorem cross {N Q : ℝ[X]} (mon : Q.Monic) :
    I.H s = emb N / emb Q ↔ I.top s * Q = N * I.bottom s := by
  unfold H
  rw [div_eq_div_iff (emb_nz (I.bottom_ne s)) (emb_nz mon.ne_zero),
      ← map_mul, ← map_mul, emb_inj.eq_iff]

theorem same_iff :
    I.H s = J.H s ↔ Same I.d (I.A s) (I.B s) (I.D s) J.d (J.A s) (J.B s) (J.D s) := by
  exact I.cross s ((CoprimeCubics.cubic_monic (J.A s)).mul
    ((CoprimeCubics.cubic_monic (J.B s)).mul (CoprimeCubics.cubic_monic (J.D s))))

theorem transfer :
    I.H s = emb (C I.d) + emb X ^ 2 * response (I.A s) (I.B s) (I.D s) := by
  apply (div_eq_iff (emb_nz (I.bottom_ne s))).mpr
  have hn : response (I.A s) (I.B s) (I.D s) * emb (I.bottom s) =
      emb (I.properNum s) := response_num _ _ _
  rw [top,map_add,map_mul,map_mul,map_pow,add_mul,mul_assoc,hn]

/-- Subtracting the feedthrough and removing X² preserves the whole reduced
    denominator, including multiplicities. This works at any reduced degree. -/
theorem strip {k : ℕ} {N Q : ℝ[X]} (h : I.Observed s k N Q) :
    ∃ M : ℝ[X], N = C I.d * Q + X^2 * M ∧ IsCoprime M Q ∧
      M * I.bottom s = I.properNum s * Q := by
  have eqn := (I.cross s h.1).mp h.2.2.2
  unfold top at eqn
  have reg : IsCoprime X (I.bottom s) := by
    simpa using (Octic.coprime_linear_of_eval (I.bottom_zero s)).symm
  have reg2 : IsCoprime (X^2) (I.bottom s) := by
    simpa only [pow_two] using reg.mul_left reg
  have dv : X^2 ∣ I.bottom s * (N - C I.d * Q) := by
    refine ⟨I.properNum s * Q, ?_⟩
    linear_combination -eqn
  obtain ⟨M,hM⟩ := reg2.dvd_of_dvd_mul_left dv
  have n : N = C I.d * Q + X^2 * M := by linear_combination hM
  refine ⟨M,n,?_,?_⟩
  · obtain ⟨u,v,e⟩ := h.2.2.1
    rw [n] at e
    exact ⟨u * X^2, u * C I.d + v, by linear_combination e⟩
  · rw [n] at eqn
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℝ)))
    linear_combination -eqn

theorem restore {k : ℕ} {M Q : ℝ[X]} (mon : Q.Monic) (deg : Q.natDegree = k)
    (red : IsCoprime M Q) (eqn : M * I.bottom s = I.properNum s * Q) :
    I.Observed s k (C I.d * Q + X^2 * M) Q := by
  have dvd := red.symm.dvd_of_dvd_mul_left
    (show Q ∣ M * I.bottom s from ⟨I.properNum s,eqn.trans (mul_comm _ _)⟩)
  have nz : Q.eval 0 ≠ 0 := by
    obtain ⟨t,ht⟩ := dvd
    intro z
    exact I.bottom_zero s (by rw [ht,eval_mul,z,zero_mul])
  have reg : IsCoprime X Q := by simpa using (Octic.coprime_linear_of_eval nz).symm
  have good : IsCoprime (X^2*M) Q := by simpa only [pow_two] using (reg.mul_left reg).mul_left red
  refine ⟨mon,deg,by simpa only [add_comm] using good.add_mul_right_left (C I.d),?_⟩
  apply (I.cross s mon).mpr
  unfold top
  linear_combination -X^2 * eqn

/-- Result 1(a), with the degree of the measured H. No distinctness
    assumption is imposed on either circuit. -/
theorem degree_nine {N Q : ℝ[X]} (h : I.Observed s 9 N Q) (eqn : I.H s = J.H s) :
    I.Equivalent J := by
  obtain ⟨M,_,cop,rep⟩ := I.strip s h
  exact (I.equivalent_iff s J).mpr
    (CoprimeCubics.identifiable_of_observed_degree (D := I.D s) rfl
      (I.first.cpe.weight_pos s).ne' (I.second.cpe.weight_pos s).ne' (I.pureCPE.weight_pos s).ne'
      cop h.1 h.2.1 rep ((I.same_iff s J).mp eqn))

def Distinct : Prop :=
  (I.A s).P ≠ (I.B s).P ∧ (I.A s).P ≠ (I.D s).P ∧ (I.B s).P ≠ (I.D s).P

theorem distinct_iff : I.Distinct s ↔ DistinctPhysical (I.A s) (I.B s) (I.D s) :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2,I.first.shift_pos s,I.second.shift_pos s,rfl,
      I.first.cpe.weight_pos s,I.second.cpe.weight_pos s,I.pureCPE.weight_pos s⟩,
    fun h => ⟨h.ab,h.ad,h.bd⟩⟩

theorem pure_unique (hi : I.Distinct s) (hj : J.Distinct s) (h : I.H s = J.H s) :
    I.d = J.d ∧ I.pureCPE = J.pureCPE := by
  obtain ⟨d,e⟩ := baseline_and_pure_unique_distinct_denominators
    ((I.distinct_iff s).mp hi) ((J.distinct_iff s).mp hj) ((I.same_iff s J).mp h)
  exact ⟨d,pure_injective s e⟩

/-- Result 3. The repeated element has identical physical parameters,
    including R and Q, after at most one exchange. -/
theorem at_most_two (T : Fin 3 → Network) (distinct : ∀ i, (T i).Distinct s)
    (agree : ∀ i, (T 0).H s = (T i).H s) :
    ∃ i j, i ≠ j ∧ (T i).Equivalent (T j) := by
  obtain ⟨i,j,ne,d,e⟩ := at_most_two_distinct_denominators
    (fun i => (T i).A s) (fun i => (T i).B s) (fun i => (T i).D s) (fun i => (T i).d)
    (fun i => ((T i).distinct_iff s).mp (distinct i))
    (fun i => ((T 0).same_iff s (T i)).mp (agree i))
  exact ⟨i,j,ne,((T i).equivalent_iff s (T j)).mpr ⟨d,e⟩⟩

theorem attained_shared {d : ℝ} (hd : 0 < d) :
    ∃ (K L : Network) (p : ℝ), K.d = d ∧ L.d = d ∧ K.Distinct s ∧ L.Distinct s ∧
      0 < p ∧ (K.A s).val p = 0 ∧ (L.A s).val p = 0 ∧ (K.D s).val p = 0 ∧
      (L.D s).val p = 0 ∧ K.H s = L.H s ∧ ¬ K.Equivalent L := by
  obtain ⟨a,b,c,u,v,p,P,R,hp,x,y,z,same,diff⟩ := two_attained_shared_positive d
  obtain ⟨K,k,ka,kb,kc⟩ := realize s hd P.ha P.hb P.hd P.wa P.wb P.wd
  obtain ⟨L,l,lu,lv,lc⟩ := realize s hd R.ha R.hb R.hd R.wa R.wb R.wd
  refine ⟨K,L,p,k,l,?_⟩
  rw [distinct_iff,distinct_iff,same_iff,equivalent_iff]
  unfold parts
  rw [k,l,ka,kb,kc,lu,lv,lc]
  exact ⟨P,R,hp,x,y,z,z,same,fun h => diff h.2⟩

end
end ChemProofs.CPERecovery.Model.Network
