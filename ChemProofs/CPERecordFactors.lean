module

public import ChemProofs.CPEPolynomialDetails
public import ChemProofs.CPEOcticReduction
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-! Polynomial details of the common order comparison and the octic reduction. -/
@[expose] public section
namespace ChemProofs
open CPERecovery CPERecovery.Global Polynomial
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 800000

namespace CommonOrderCPE

/-- Even allowing an additive constant in the new variable cannot
identify the two normalized denominators for different orders. -/
theorem no_common_variable {a c : ℝ} (la : 0<a) (ha : a<1) (ac : a≠c)
    (n : ℕ) (h k : ℝ) :
    emb (base a (n+2))/emb (delay n)+emb (C h) ≠
      emb (base c (n+2))/emb (delay n)+emb (C k) := by
  intro eq
  have nz := emb_nz (delay_ne n)
  rw [div_add' _ _ _ nz,div_add' _ _ _ nz] at eq
  have same : branch a n h=branch c n k := by
    apply emb_inj
    simp only [branch,map_add,map_mul]
    exact mul_right_cancel₀ nz ((div_eq_div_iff nz nz).mp eq)
  have z := congrArg (fun p : ℝ[X] => p.eval 0) same
  have s := congrArg (fun p : ℝ[X] => p.derivative.eval 0) same
  simp only [branch_zero,neg_inj] at z
  simp [branch,derivative_mul] at s
  change ((((n+1:ℕ):ℝ)+1-a)/(((n+1:ℕ):ℝ)+2))*lag a (n+1)=((((n+1:ℕ):ℝ)+1-c)/(((n+1:ℕ):ℝ)+2))*lag c (n+1) at z; rw [s] at z
  have e := mul_right_cancel₀ (lag_pos la ha (n+1)).ne' (by rw [s]; exact z :
      (((n+1:ℕ):ℝ)+1-a)/(((n+1:ℕ):ℝ)+2)*lag a (n+1) =
      (((n+1:ℕ):ℝ)+1-c)/(((n+1:ℕ):ℝ)+2)*lag a (n+1))
  have hn : ((n+1:ℕ):ℝ)+2≠0 := by positivity
  have hh := mul_right_cancel₀ hn ((div_eq_div_iff hn hn).mp e)
  exact ac (by linarith)

end CommonOrderCPE

namespace CPERecovery

/-- Clearing any three denominators also clears the reduced record. -/
theorem reduced_divides_common {A B D : Branch} {N Q M : ℝ[X]} {d : ℝ}
    (cop : IsCoprime N Q)
    (rep : (C d*den A B D+X^2*num A B D)*Q=N*den A B D)
    (a : A.P ∣ M) (b : B.P ∣ M) (c : D.P ∣ M) : Q ∣ M := by
  obtain ⟨U,hu⟩ := a
  obtain ⟨V,hv⟩ := b
  obtain ⟨W,hw⟩ := c
  apply cop.symm.dvd_of_dvd_mul_left
  refine ⟨C d*M+X^2*(C A.b*U+C B.b*V+C D.b*W),?_⟩
  have nz : den A B D ≠ 0 := by
    unfold den
    exact mul_ne_zero (CoprimeCubics.cubic_monic A).ne_zero
      (mul_ne_zero (CoprimeCubics.cubic_monic B).ne_zero (CoprimeCubics.cubic_monic D).ne_zero)
  apply mul_right_cancel₀ nz
  unfold den num at rep; unfold den
  linear_combination -M*rep + X^2*Q*(C A.b*B.P*D.P*hu + C B.b*A.P*D.P*hv + C D.b*A.P*B.P*hw)

/-- A shared positive-degree factor supplies a common denominator below degree nine. -/
theorem smaller_common (A B D : Branch) {F : ℝ[X]} (deg : 0<F.natDegree)
    (a : F ∣ A.P) (b : F ∣ B.P) :
    ∃ M : ℝ[X], M≠0 ∧ M.natDegree<9 ∧ A.P ∣ M ∧ B.P ∣ M ∧ D.P ∣ M := by
  obtain ⟨U,hu⟩ := a
  obtain ⟨V,hv⟩ := b
  have an := (CoprimeCubics.cubic_monic A).ne_zero
  have bn := (CoprimeCubics.cubic_monic B).ne_zero
  have dn := (CoprimeCubics.cubic_monic D).ne_zero
  have vn : V≠0 := by intro z; rw [hv,z,mul_zero] at bn; exact bn rfl
  have fn : F≠0 := by intro z; rw [z,natDegree_zero] at deg; exact lt_irrefl _ deg
  have dv := CoprimeCubics.cubic_degree B
  rw [hv,natDegree_mul fn vn] at dv
  refine ⟨A.P*V*D.P,mul_ne_zero (mul_ne_zero an vn) dn,?_,⟨V*D.P,by ring⟩,
    ⟨U*D.P,by rw [hu,hv]; ring⟩,⟨A.P*V,by ring⟩⟩
  rw [natDegree_mul (mul_ne_zero an vn) dn,natDegree_mul an vn,
    CoprimeCubics.cubic_degree,CoprimeCubics.cubic_degree]
  omega

namespace Octic.Observation

theorem octic_least_common {d : ℝ} {A B D : Branch} {N Q : ℝ[X]}
    (I : Physical A B D) (o : Record d A B D N Q) :
    Q.Monic ∧ Q.natDegree=8 ∧ A.P ∣ Q ∧ B.P ∣ Q ∧ D.P ∣ Q ∧
      ∀ M : ℝ[X], A.P ∣ M → B.P ∣ M → D.P ∣ M → Q ∣ M := by
  obtain ⟨l,r⟩ := octic_to_quintic I o
  refine ⟨o.monic,o.degree,?_,?_,?_,fun _ => reduced_divides_common o.reduced o.represents⟩
  · rw [r.denominator,RealPair.as_poly _ l.left,Layout.quintic]
    exact ⟨D.P*lin I.poles.q*lin (-l.extraB),by ring⟩
  · rw [r.denominator,RealPair.as_poly _ l.right,Layout.quintic]
    exact ⟨D.P*lin I.poles.p*lin (-l.extraA),by ring⟩
  · rw [r.denominator]; exact dvd_mul_right _ _

/-- Uniqueness is among monic irreducible real quadratics. -/
theorem unique_quadratic {d : ℝ} {A B D : Branch} {N Q : ℝ[X]}
    (I : Physical A B D) (o : Record d A B D N Q) :
    let K := quad (TwoRate.key D I.poles.r)
    K.Monic ∧ K.natDegree=2 ∧ Irreducible K ∧ K ∣ Q ∧
      ∀ J : ℝ[X], J.Monic → J.natDegree=2 → Irreducible J → J ∣ Q → J=K := by
  obtain ⟨l,r⟩ := octic_to_quintic I o
  let a := (TwoRate.key D I.poles.r).1
  let b := (TwoRate.key D I.poles.r).2
  let K := quad (TwoRate.key D I.poles.r)
  have deg : K.natDegree=2 := by unfold K quad; compute_degree!
  have mon : K.Monic := by unfold K quad; monicity!
  have fac : Q=lin I.poles.r*K*l.quintic :=
    r.denominator.trans (congrArg (fun P => P*l.quintic) (TwoRate.factor_poly D I.poles.zd))
  refine ⟨mon,deg,?_,⟨lin I.poles.r*l.quintic,by rw [fac]; unfold K; ring⟩,?_⟩
  · have disc : a^2<4*b := TwoRate.pure_key D I.hd I.poles.hr I.poles.zd
    by_contra bad
    obtain ⟨u,v,prod,sum⟩ := (mon.not_irreducible_iff_exists_add_mul_eq_coeff deg).mp bad
    have h0 : K.coeff 0=b := by simp [K,quad,b,coeff_add,coeff_X_pow,coeff_C,coeff_X]
    have h1 : K.coeff 1=a := by simp [K,quad,a,coeff_add,coeff_X_pow,coeff_C]
    rw [h0] at prod
    rw [h1] at sum
    rw [prod,sum] at disc
    nlinarith only [disc,sq_nonneg (u-v)]
  · intro J mj dj irr dv
    have avoid (t : ℝ) : ¬ J ∣ lin t := by
      intro u
      have z := natDegree_le_of_dvd u (monic_X_sub_C t).ne_zero
      rw [dj,natDegree_X_sub_C] at z
      omega
    have split (X Y : ℝ[X]) : J ∣ X*Y → J ∣ X ∨ J ∣ Y := irr.prime.dvd_or_dvd
    rw [fac,Layout.quintic] at dv
    rcases split _ _ dv with v|v
    · have jk := (split _ _ v).resolve_left (avoid _)
      exact (eq_of_monic_of_dvd_of_natDegree_le mj mon jk (by rw [deg,dj])).symm
    · rcases split _ _ v with e|e
      · exact (avoid _ ((split _ _ e).resolve_left (avoid _))).elim
      · have ab := (split _ _ e).resolve_right (avoid _)
        exact (avoid _ ((split _ _ ab).resolve_left (avoid _))).elim

end Octic.Observation
end CPERecovery
end
end ChemProofs
