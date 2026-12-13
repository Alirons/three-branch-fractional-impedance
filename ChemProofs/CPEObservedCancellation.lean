module

public import ChemProofs.CPECancellationRecovery
import Mathlib.Tactic.LinearCombination

/-! Recover the common zero, residue balance and ordering used by the
    cancellation criterion directly from an absent pole of the measured Q. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Polynomial Signal Hidden Octic.Observation Collision.DoubleCancellation
open scoped Polynomial
noncomputable section
variable (s : Step) (I : Network)

theorem missing_negative {N Q : ℝ[X]} {k : ℕ} (o : FitsTrace k N Q (I.output s pulse))
    {t : ℝ} (ht : 0<t) (za : (I.A s).val (-t)=0) (sa : (I.A s).slope (-t) ≠ 0)
    (missing : Q.eval (-t) ≠ 0) :
    (I.B s).val (-t)=0 ∧ (I.B s).slope (-t)≠0 ∧
    (I.A s).b*(I.B s).slope (-t)+(I.B s).b*(I.A s).slope (-t)=0 := by
  obtain ⟨M,_,_,eq⟩ := I.strip s ((I.trace_iff s).mp o)
  have pure : (I.D s).val (-t)≠0 := (Collision.pure_negative (I.D s) rfl ht).ne
  have wa : 0<(I.A s).b := I.first.cpe.weight_pos s
  have wb : 0<(I.B s).b := I.second.cpe.weight_pos s
  unfold bottom properNum den num at eq
  have atRoot := congrArg (fun p : ℝ[X] => p.eval (-t)) eq
  simp only [eval_mul,eval_add,eval_C,Branch.eval_P,za,zero_mul,mul_zero,add_zero] at atRoot
  have zb : (I.B s).val (-t)=0 := by
    by_contra nz
    exact mul_ne_zero (mul_ne_zero wa.ne' (mul_ne_zero nz pure)) missing atRoot.symm
  have diff := congrArg (fun p : ℝ[X] => p.derivative.eval (-t)) eq
  simp only [derivative_mul,derivative_add,derivative_C,eval_mul,eval_add,eval_C,eval_zero,
    Branch.eval_P,Branch.slope_P,za,zb,zero_mul,mul_zero,zero_add,add_zero] at diff
  have bal : (I.A s).b*(I.B s).slope (-t)+(I.B s).b*(I.A s).slope (-t)=0 := by
    apply mul_right_cancel₀ (mul_ne_zero pure missing)
    linear_combination -diff
  refine ⟨zb,?_,bal⟩
  intro bad
  rw [bad,mul_zero,zero_add] at bal
  exact mul_ne_zero wb.ne' sa bal

private theorem swap_second :
    (∃ J : Network, I.output s pulse = J.output s pulse ∧ ¬ I.Equivalent J) ↔
    (∃ J : Network, I.swap.output s pulse = J.output s pulse ∧ ¬ I.swap.Equivalent J) := by
  have same : I.swap.parts s=I.parts s := by
    simp only [parts,swap,bag,A,B,D]
    ac_rfl
  simp only [equivalent_iff s,← I.swap_response s,same,show I.swap.d=I.d from rfl]

set_option maxHeartbeats 850000 in
theorem cancellation_from_record {N Q : ℝ[X]} {k : ℕ}
    (o : FitsTrace k N Q (I.output s pulse)) (pos : Three Q)
    {t : ℝ} (ht : 0<t) (za : (I.A s).val (-t)=0) (sa : (I.A s).slope (-t)≠0)
    (missing : Q.eval (-t)≠0) :
    ∃ (K : Network) (p q n m : ℝ), (K=I ∨ K=I.swap) ∧
      0<p ∧ 0<q ∧ p≠q ∧ 0<m ∧ m<t ∧ t<n ∧
      Factors (K.A s) p n t ∧ Factors (K.B s) q m t ∧
      Balance (K.A s) (K.B s) p q n m t ∧
      ((∃ J : Network, I.output s pulse = J.output s pulse ∧ ¬ I.Equivalent J) ↔
        PhysicalPoleTest p n m ∧ PhysicalPoleTest q n m) := by
  obtain ⟨P⟩ := I.cover_three s o pos
  obtain ⟨zb,_,bal⟩ := I.missing_negative s o ht za sa missing
  obtain ⟨n,hn,na,_⟩ := TwoRate.negative_other P.hp ht P.za za
  obtain ⟨m,hm,mb,_⟩ := TwoRate.negative_other P.hq ht P.zb zb
  have fa : Factors (I.A s) P.p n t := fun z => by rw [na]; ring
  have fb : Factors (I.B s) P.q m t := fun z => by rw [mb]; ring
  rw [Hidden.slope fa,Hidden.slope fb] at bal
  have wa : 0<(I.A s).b := I.first.cpe.weight_pos s
  have wb : 0<(I.B s).b := I.second.cpe.weight_pos s
  have pa := add_pos P.hp ht
  have qb := add_pos P.hq ht
  have ne : t≠n := by intro e; apply sa; rw [Hidden.slope fa,e,sub_self,mul_zero]
  rcases lt_or_gt_of_ne ne with tn|nt
  · have mt : m<t := by
      by_contra! le
      exact (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos wa.le (mul_nonpos_of_nonneg_of_nonpos qb.le (sub_nonpos.mpr le)))
        (mul_neg_of_pos_of_neg wb (mul_neg_of_pos_of_neg pa (sub_neg.mpr tn)))).ne bal
    have b : Balance (I.A s) (I.B s) P.p P.q n m t := by
      unfold Balance; linear_combination bal
    exact ⟨I,P.p,P.q,n,m,Or.inl rfl,P.hp,P.hq,P.pq,hm,mt,tn,fa,fb,b,
      I.cancellation_iff s P.hp P.hq P.hr P.pq P.pr P.qr hm mt tn P.zd fa fb b⟩
  · have tm : t<m := by
      by_contra! le
      exact (add_pos_of_nonneg_of_pos
        (mul_nonneg wa.le (mul_nonneg qb.le (sub_nonneg.mpr le)))
        (mul_pos wb (mul_pos pa (sub_pos.mpr nt)))).ne' bal
    have b : Balance (I.B s) (I.A s) P.q P.p m n t := by
      unfold Balance; linear_combination bal
    exact ⟨I.swap,P.q,P.p,m,n,Or.inr rfl,P.hq,P.hp,P.pq.symm,hn,nt,tm,fb,fa,b,
      (I.swap_second s).trans (I.swap.cancellation_iff s P.hq P.hp P.hr P.pq.symm P.qr P.pr
        hn nt tm P.zd fb fa b)⟩

end
end ChemProofs.CPERecovery.Model.Network
