module

public import ChemProofs.CPEOcticExample
public import ChemProofs.CPECoprimeCubics
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A reduced, monic degree-eight representation of the full impedance. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic
open Polynomial
open scoped Polynomial
noncomputable section

local instance : Infinite ℝ := Infinite.of_injective (fun k : ℕ => (k : ℝ)) Nat.cast_injective

private def lin (r : ℝ) : ℝ[X] := X-C r
private def five (e : CircuitPair) := lin e.p*lin e.q*lin (-e.n)*lin (-e.m)*lin (-e.t)
private def quad (e : CircuitPair) :=
  C e.A.b*lin e.q*lin (-e.m)+C e.V.b*lin e.p*lin (-e.t)

theorem coprime_linear_of_eval {F : ℝ[X]} {r : ℝ} (hr : F.eval r ≠ 0) : IsCoprime F (X-C r) := by
  have dv : X-C r ∣ F-C (F.eval r) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨w,hw⟩ := dv
  refine ⟨C (F.eval r)⁻¹,-(C (F.eval r)⁻¹*w),?_⟩
  calc
    _ = C (F.eval r)⁻¹*C (F.eval r) := by linear_combination (C (F.eval r)⁻¹)*hw
    _ = 1 := by simp [← C_mul,hr]

private theorem five_regular (e : CircuitPair) (F : ℝ[X])
    (hp : F.eval e.p ≠ 0) (hq : F.eval e.q ≠ 0)
    (hn : F.eval (-e.n) ≠ 0) (hm : F.eval (-e.m) ≠ 0) (ht : F.eval (-e.t) ≠ 0) :
    IsCoprime F (five e) :=
  ((((coprime_linear_of_eval hp).mul_right (coprime_linear_of_eval hq)).mul_right
    (coprime_linear_of_eval hn)).mul_right (coprime_linear_of_eval hm)).mul_right
      (coprime_linear_of_eval ht)

private theorem quad_regular (e : CircuitPair) : IsCoprime (quad e) (five e) := by
  obtain ⟨hq,qp,ps⟩ := e.positives
  obtain ⟨ht,tm,mn⟩ := e.negatives
  obtain ⟨ha,hv,_,_⟩ := e.weights
  have atZ (z : ℝ) : (quad e).eval z =
      e.A.b*(z-e.q)*(z+e.m)+e.V.b*(z-e.p)*(z+e.t) := by simp [quad,lin]
  apply five_regular
  · rw [atZ]; simp only [sub_self,mul_zero,zero_mul,add_zero]
    exact (mul_pos (mul_pos ha (by linarith)) (by linarith)).ne'
  · rw [atZ]; simp only [sub_self,mul_zero,zero_mul,zero_add]
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hv (by linarith)) (by linarith)).ne
  · rw [atZ]
    exact (add_pos
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha (by linarith)) (by linarith))
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hv (by linarith)) (by linarith))).ne'
  · rw [atZ]; simp only [neg_add_cancel,mul_zero,zero_add]
    exact (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hv (by linarith)) (by linarith)).ne'
  · rw [atZ]; simp only [neg_add_cancel,mul_zero,add_zero]
    exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha (by linarith)) (by linarith)).ne

private theorem pure_regular (e : CircuitPair) : IsCoprime nominalD.P (five e) := by
  obtain ⟨hq,qp,ps⟩ := e.positives
  obtain ⟨ht,tm,mn⟩ := e.negatives
  have pos {r : ℝ} (hr : 0<r) (rs : r<e.s) : nominalD.P.eval r ≠ 0 := by
    rw [Branch.eval_P]
    exact fun h => rs.ne (nominalD.positive_unique hr (hr.trans rs) h e.pureRoot)
  have neg {r : ℝ} (hr : 0<r) : nominalD.P.eval (-r) ≠ 0 := by
    rw [Branch.eval_P]
    exact (Collision.pure_negative nominalD rfl hr).ne
  exact five_regular e _ (pos (hq.trans qp) ps) (pos hq (qp.trans ps))
    (neg ((ht.trans tm).trans mn)) (neg (ht.trans tm)) (neg ht)

def FullRecord (d : ℝ) (e : CircuitPair) (N Q : ℝ[X]) : Prop :=
  Q.Monic ∧ Q.natDegree=8 ∧ IsCoprime N Q ∧
  (C d*den e.A e.V nominalD + X^2*num e.A e.V nominalD)*Q = N*den e.A e.V nominalD

theorem reduced_degree (e : CircuitPair) (d : ℝ) : ∃ N Q, FullRecord d e N Q := by
  let Q := five e*nominalD.P
  let proper := quad e*nominalD.P+five e
  refine ⟨C d*Q+X^2*proper,Q,?_,?_,?_,?_⟩
  · have linear (r : ℝ) : (lin r).Monic := monic_X_sub_C r
    exact (((((linear _).mul (linear _)).mul (linear _)).mul (linear _)).mul
      (linear _)).mul (CoprimeCubics.cubic_monic nominalD)
  · have fm : (five e).Monic := by unfold five lin; monicity!
    have fd : (five e).natDegree=5 := by unfold five lin; compute_degree!
    change (five e*nominalD.P).natDegree=8
    rw [fm.natDegree_mul (CoprimeCubics.cubic_monic nominalD),fd,CoprimeCubics.cubic_degree]
  · have dl := pure_regular e
    have nl := quad_regular e
    have cl : IsCoprime proper (five e) := by
      simpa only [proper,mul_one] using (nl.mul_left dl).add_mul_left_left 1
    have cd : IsCoprime proper nominalD.P := by
      simpa only [proper,add_comm] using dl.symm.add_mul_right_left (quad e)
    have zeroD : nominalD.P.eval 0 ≠ 0 := by
      norm_num [Branch.eval_P,Branch.val,Branch.e,Branch.v,Branch.w,nominalD]
    obtain ⟨hq,qp,_⟩ := e.positives
    obtain ⟨ht,tm,mn⟩ := e.negatives
    have nz : Q.eval 0 ≠ 0 := by
      simp only [Q,five,lin,eval_mul,eval_sub,eval_X,eval_C,zero_sub,neg_neg]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (hq.trans qp).ne') (neg_ne_zero.mpr hq.ne'))
        ((ht.trans tm).trans mn).ne') (ht.trans tm).ne') ht.ne') zeroD
    have xc : IsCoprime X Q := by simpa using (coprime_linear_of_eval nz).symm
    have good : IsCoprime (X^2*proper) Q := by
      simpa only [pow_two] using (xc.mul_left xc).mul_left (cl.mul_right cd)
    simpa only [add_comm] using good.add_mul_right_left (C d)
  · have fac (I : Branch) (u j k : ℝ) (h : ∀ z, I.val z=(z-u)*(z+j)*(z+k)) :
        I.P=lin u*lin (-j)*lin (-k) := by
      apply Polynomial.funext
      intro z
      simp [lin,Branch.eval_P,h]
    unfold den num
    rw [fac _ _ _ _ e.splitA,fac _ _ _ _ e.splitV]
    simp only [Q,proper,five,quad,show nominalD.b=1 by rfl,C_1,one_mul]
    ring

/-- Existence of two different positive circuits with the same complete degree-eight record. -/
theorem ambiguity_of_degree_eight (d : ℝ) : ∃ e : CircuitPair, ∃ N Q, FullRecord d e N Q := by
  obtain ⟨e⟩ := circuit_pair_exists
  exact ⟨e,reduced_degree e d⟩

end
end ChemProofs.CPERecovery.Octic
