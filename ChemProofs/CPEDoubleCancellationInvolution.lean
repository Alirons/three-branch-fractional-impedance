module

public import ChemProofs.CPEDoubleCancellationCurve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An involution exchanging the three pole pairs forces a common fractional-linear fit. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Collision.DoubleCancellation

noncomputable section

/-- Symmetric functions of the three translated signed inverse roots. -/
def ProjectiveData (c w k S x y : ℝ) : Prop :=
  ∃ U V W : ℝ, x=3*c+U ∧ y=-(c^3+c^2*U+c*V+W) ∧
    (S-U)*W=w^2*V ∧ w*(1+k)*(V+w^2)=(1-k)*(W+w^2*U)

theorem ProjectiveData.of_roots {c w k S a b t a' b' t' : ℝ}
    (sums : S=(a-c)+(b-c)+(t-c)+(a'-c)+(b'-c)+(t'-c))
    (pa : (a-c)*(a'-c)=w^2) (pb : (b-c)*(b'-c)=w^2)
    (pt : (t-c)*(t'-c)=w^2)
    (parity : (a-c-w)*(b-c-w)*(t-c-w)=k*((a-c+w)*(b-c+w)*(t-c+w))) :
    ProjectiveData c w k S (a+b+t) (-(a*b*t)) := by
  refine ⟨(a-c)+(b-c)+(t-c), (a-c)*(b-c)+(a-c)*(t-c)+(b-c)*(t-c),
          (a-c)*(b-c)*(t-c), by ring, by ring, ?_, ?_⟩
  · rw [sums]
    linear_combination (b-c)*(t-c)*pa+(a-c)*(t-c)*pb+(a-c)*(b-c)*pt
  · linear_combination -parity

/-- The same affine part and single pole work for every triple with these data. -/
theorem positive_asymptote {c w k S : ℝ} (hc : c<0) (hw : 0<w) (hk : 0<k)
    (small : k*(w-c)<c+w) :
    ∃ s lam m n : ℝ, 0<lam ∧ ∀ x y : ℝ, ProjectiveData c w k S x y →
      (x-s)*(y-lam*x-m)=n := by
  let θ := (1-k)/(w*(1+k))
  have ht : (w*(1+k))*θ=1-k := by
    dsimp [θ]
    field_simp [hw.ne',show (1+k)≠0 by linarith]
  have gamma : 0<c+w^2*θ := by
    have prod : (c+w^2*θ)*(1+k)=(c+w)-k*(w-c) := by
      linear_combination w*ht
    exact pos_of_mul_pos_left (prod.symm ▸ sub_pos.mpr small) (by linarith)
  let lam := -c*(c+w^2*θ)
  let s := 3*c+S-w^2*θ
  let m := -c^3+c*w^2-3*c*lam+(1+c*θ)*w^4*θ
  let K := w^4*(1-θ*(S-w^2*θ))
  refine ⟨s,lam,m,-(1+c*θ)*K,mul_pos (neg_pos.mpr hc) gamma,?_⟩
  intro x y data
  obtain ⟨U,V,W,rfl,rfl,comp,parity⟩ := data
  have vv : V=θ*(W+w^2*U)-w^2 := by
    apply mul_left_cancel₀ (mul_pos hw (show 0<1+k by linarith)).ne'
    linear_combination parity-(W+w^2*U)*ht
  rw [vv] at comp ⊢
  dsimp [s,lam,m,K]
  linear_combination (1+c*θ)*comp

end
end ChemProofs.CPERecovery.Collision.DoubleCancellation
