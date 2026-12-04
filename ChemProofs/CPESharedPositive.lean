module

public import ChemProofs.CPEGlobalComplex

/-! Positive-pole measurements for branches whose positive poles may coincide. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Global
open Polynomial
noncomputable section

def realEval (z : ℝ) : ℝ[X] →+* ℝ := Polynomial.eval₂RingHom (RingHom.id ℝ) z

theorem At.mul {L : Type*} [_root_.Field L] {ev : ℝ[X] →+* L}
    {f g : Global.Field} {x y : L} (a : At ev f x) (b : At ev g y) :
    At ev (f*g) (x*y) := by
  obtain ⟨N,D,hd,rfl,rfl⟩ := a
  obtain ⟨M,E,he,rfl,rfl⟩ := b
  exact ⟨N*M,D*E,by rw [map_mul]; exact mul_ne_zero hd he,
    by simp only [map_mul,div_mul_div_comm],by simp only [map_mul,div_mul_div_comm]⟩

theorem At.realConstant (r b : ℝ) : At (realEval r) (emb (C b)) b :=
  ⟨C b,1,by simp,by simp,by simp [realEval]⟩

def Row.posMass (R : Row) (r : ℝ) : ℝ :=
  if R.root=r then R.branch.b/(r^2+R.key.1*r+R.key.2) else 0

theorem Row.posMass_at (R : Row) {r : ℝ} (hr : 0<r) :
    At (realEval r) (emb (lin r)*term R.branch) (R.posMass r) := by
  classical
  have qpos : 0<r^2+R.key.1*r+R.key.2 := by
    obtain ⟨hk,hl⟩ := R.key_pos
    positivity
  have qe : realEval r (quad R.key)=r^2+R.key.1*r+R.key.2 := by simp [realEval,quad]
  by_cases same : R.root=r
  · rw [Row.posMass,ite_eq_left same]
    refine ⟨C R.branch.b,quad R.key,qe.trans_ne qpos.ne',?_,?_⟩
    · have qnz : emb (quad R.key)≠0 := emb_nz (fun h => (qe.trans_ne qpos.ne') (h ▸ map_zero _))
      rw [term,R.factor,same,map_mul]
      apply (eq_div_iff qnz).2
      calc
        _ = (emb (C R.branch.b)/(emb (lin r)*emb (quad R.key)))*(emb (lin r)*emb (quad R.key)) := by ring
        _ = _ := div_mul_cancel₀ _ (mul_ne_zero (lin_nz r) qnz)
    · rw [qe]
      simp [realEval]
  · have reg : realEval r R.branch.P≠0 := by
      have no : R.branch.val r≠0 := fun zero => same (R.branch.positive_unique R.positive hr R.zero zero)
      simpa [realEval,Branch.eval_P] using no
    exact ⟨lin r*C R.branch.b,R.branch.P,reg,by simp [term]; ring,
      by simp [Row.posMass,same,realEval,lin]⟩

theorem Row.posMass_nonneg (R : Row) {r : ℝ} (hr : 0<r) (w : 0<R.branch.b) :
    0≤R.posMass r := by
  unfold Row.posMass
  split
  · obtain ⟨hk,hl⟩ := R.key_pos
    positivity
  · exact le_rfl

theorem positive_pole_sum (T : Rows) {r : ℝ} (hr : 0<r) :
    At (realEval r) (emb (lin r)*flow T)
      ((T 0).posMass r+(T 1).posMass r+(T 2).posMass r) := by
  simpa only [flow,response,mul_add] using
    (((T 0).posMass_at hr).add ((T 1).posMass_at hr)).add ((T 2).posMass_at hr)

/-- Every positive pole of the first pair occurs in the second, including a
    pole shared by both terms. Positive weights prevent cancellation. -/
theorem pair_positive_cover {A B U V : Row} (same : pair A.branch B.branch=pair U.branch V.branch)
    (wa : 0<A.branch.b) (wb : 0<B.branch.b) : A.root=U.root ∨ A.root=V.root := by
  by_contra! no
  have fit := ((A.posMass_at A.positive).add (B.posMass_at A.positive)).single
    ((U.posMass_at A.positive).add (V.posMass_at A.positive))
    (by simpa only [pair,mul_add] using congrArg (fun f => emb (lin A.root)*f) same)
  have zu : U.posMass A.root=0 := ite_eq_right (Ne.symm no.1)
  have zv : V.posMass A.root=0 := ite_eq_right (Ne.symm no.2)
  have pos : 0<A.posMass A.root := by
    rw [Row.posMass,ite_eq_left rfl]
    obtain ⟨hk,hl⟩ := A.key_pos
    have hr := A.positive
    positivity
  rw [zu,zv] at fit
  linarith [B.posMass_nonneg A.positive wb]

end
end ChemProofs.CPERecovery.Global

#print axioms ChemProofs.CPERecovery.Global.positive_pole_sum
#print axioms ChemProofs.CPERecovery.Global.nonreal_match_of_distinct_denominators
