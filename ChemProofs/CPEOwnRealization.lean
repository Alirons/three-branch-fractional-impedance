module

public import ChemProofs.CPEOwnPencilProjection

/-! An accepted pair of conductances admits a pure branch with a separate
    positive pole, so no extra input is required to construct a record. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
noncomputable section

theorem pure_below {q : ℝ} (hq : 0<q) :
    ∃ (D : Branch) (l : ℝ), D.h=0 ∧ D.b=1 ∧ l ∈ Set.Ioo (0:ℝ) q ∧ D.val l=0 := by
  let K := q^2+q+1
  have kp : 0<K := by dsimp [K]; positivity
  let a := min (1/2:ℝ) (q^3/(2*K))
  have ap : 0<a := lt_min (by norm_num) (div_pos (pow_pos hq _) (mul_pos (by norm_num) kp))
  have au : a<1 := (min_le_left _ _).trans_lt (by norm_num)
  have bound : a*(2*K)≤q^3 := (le_div_iff₀ (mul_pos (by norm_num) kp)).mp (min_le_right _ _)
  let D : Branch := ⟨a,0,1,ap,au⟩
  have v : D.v≤a := by change a*(1-a)/2≤a; nlinarith only [ap,sq_nonneg a]
  have w : D.w≤a := by
    apply le_trans _ v
    exact mul_le_of_le_one_left D.coeffs.1.le (show (2-a)/3≤1 by linarith)
  have lower : D.val 0<0 := by simpa [Branch.val] using D.w_pos
  have upper : 0<D.val q := by
    change 0<q^3+(0-a)*q^2-D.v*q-D.w
    dsimp [K] at bound
    nlinarith only [bound,pow_pos hq 3,mul_le_mul_of_nonneg_right v hq.le,w]
  have cont : Continuous D.val := by unfold Branch.val; fun_prop
  obtain ⟨l,hl,zero⟩ := intermediate_value_Ioo hq.le cont.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨lower,upper⟩)
  exact ⟨D,l,rfl,rfl,hl,zero⟩

theorem realize_conductances {α β h₁ h₂ : ℝ} (h : Conductances α β h₁ h₂) (d : ℝ) :
    ∃ (D A V U B : Branch) (N Q : Polynomial ℝ),
      D.h=0 ∧ D.b=1 ∧ 0<A.h ∧ 0<V.h ∧ 0<U.h ∧ 0<B.h ∧ 0<A.b ∧ 0<V.b ∧ 0<U.b ∧ 0<B.b ∧
      Same d A V D d U B D ∧ bag A V D≠bag U B D ∧ Record d A V D N Q ∧
      ((A.a=α ∧ V.a=β ∧ A.h=h₁ ∧ V.h=h₂) ∨ (U.a=α ∧ B.a=β ∧ U.h=h₁ ∧ B.h=h₂)) := by
  obtain ⟨s,pass,rfl,rfl⟩ := h
  obtain ⟨D,l,hd,wd,⟨lp,lq⟩,root⟩ := pure_below (roots pass.lowRange pass.shared).1
  obtain ⟨A,V,U,B,N,Q,data⟩ := to_record pass D d (show (0:ℝ)<1 by norm_num) hd (by rw [wd]; norm_num) lp root
    (lq.trans pass.poleOrder).ne' lq.ne'
  exact ⟨D,A,V,U,B,N,Q,hd,wd,data⟩

end
end ChemProofs.CPERecovery.Octic.Observation.Own

#print axioms ChemProofs.CPERecovery.Octic.Observation.Own.realize_conductances
