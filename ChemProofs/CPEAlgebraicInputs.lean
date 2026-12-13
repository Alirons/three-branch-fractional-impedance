module

public import ChemProofs.CPEOcticDecision
public import Mathlib.FieldTheory.AlgebraicClosure

/-! Algebraic data in the finite Appendix A decision. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
open Polynomial Collision
open scoped Polynomial Classical
noncomputable section

local notation "K" => algebraicClosure ℚ ℝ

/-- Lift the eliminant itself, not only its leading coefficient. -/
theorem over_algebraics {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) :
    ∃ P : (↥K)[X], P.map (algebraMap (↥K) ℝ)=eliminantPoly a b := by
  let u : K := ⟨a,ha⟩
  let t : K := ⟨b,hb⟩
  let V := t*(1-t)/2
  let W := (2-t)*V/3
  let A := C (2-u)
  let B : (↥K)[X] := 2-X
  let k := C (3*u*(1-u))
  let e : (↥K)[X] := 3*X*(1-X)
  let j := 3*(C u+X)-2-C (u^2)-C u*X-X^2
  refine ⟨C W*e*k*(A*k+B*e)-C V*A*B*j*e*k-A^2*B^2*j^3,?_⟩
  have c2 : ((2:K):ℝ) = 2 := map_ofNat (algebraMap (↥K) ℝ) 2
  have c3 : ((3:K):ℝ) = 3 := map_ofNat (algebraMap (↥K) ℝ) 3
  simp [eliminantPoly,V,W,A,B,k,e,j,u,t,w,v,c2,c3]

theorem algebraic_candidate {α β d : ℝ} (ha : α ∈ K) (hb : β ∈ K)
    (hi : α<1) (hit : d ∈ candidates α β) : d ∈ K := by
  have lo : min α β ∈ K := by rcases min_choice α β with h|h <;> rw [h] <;> assumption
  have up : max α β ∈ K := by rcases max_choice α β with h|h <;> rw [h] <;> assumption
  obtain ⟨P,hP⟩ := over_algebraics lo up
  change P.map _=octic α β at hP
  obtain ⟨deg,nz⟩ := degree (β:=β) hi
  have root := ((Isolation.correct 8 _ deg nz d).mp (Finset.mem_filter.mp hit).1).2
  have alg : IsAlgebraic (↥K) d := by
    refine ⟨P,?_,?_⟩
    · intro z; rw [z,Polynomial.map_zero] at hP; exact nz hP.symm
    · rw [aeval_def,← eval_map,hP]; exact root
  exact mem_algebraicClosure_iff'.mpr (isIntegral_trans d (isAlgebraic_iff_isIntegral.mp alg))

private theorem two_mem : (2:ℝ) ∈ K := by
  rw [show (2:ℝ)=1+1 by norm_num]
  exact add_mem (one_mem _) (one_mem _)

private theorem three_mem : (3:ℝ) ∈ K := by
  rw [show (3:ℝ)=2+1 by norm_num]
  exact add_mem two_mem (one_mem _)

private theorem four_mem : (4:ℝ) ∈ K := by
  rw [show (4:ℝ)=2+2 by norm_num]
  exact add_mem two_mem two_mem

private theorem data_closed {a s : ℝ} (ha : a ∈ K) (hs : s ∈ K) :
    shift a s ∈ K ∧ positive a s ∈ K ∧ extra a s ∈ K := by
  have v0 : v a ∈ K := div_mem (mul_mem ha (sub_mem (one_mem _) ha)) two_mem
  have w0 : w a ∈ K := div_mem (mul_mem (sub_mem two_mem ha) v0) three_mem
  have off : offset a s ∈ K := div_mem (sub_mem (div_mem w0 hs) v0) hs
  have sq : (offset a s)^2+4*(w a/s) ∈ K :=
    add_mem (pow_mem off 2) (mul_mem four_mem (div_mem w0 hs))
  have rt : Real.sqrt ((offset a s)^2+4*(w a/s)) ∈ K := by
    by_cases pos : 0≤(offset a s)^2+4*(w a/s)
    · apply mem_algebraicClosure_iff.mpr
      apply IsAlgebraic.of_pow (show 0<2 by decide)
      rw [Real.sq_sqrt pos]
      exact mem_algebraicClosure_iff.mp sq
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge pos)]
      exact zero_mem _
  exact ⟨add_mem (add_mem ha hs) off,div_mem (sub_mem rt off) two_mem,
    div_mem (add_mem rt off) two_mem⟩

theorem algebraic_parameters {α β s : ℝ} (ha : IsAlgebraic ℚ α) (hb : IsAlgebraic ℚ β)
    (hit : s ∈ accepted α β) :
    IsAlgebraic ℚ s ∧ IsAlgebraic ℚ (shift α s) ∧ IsAlgebraic ℚ (shift β s) ∧
    IsAlgebraic ℚ (positive α s) ∧ IsAlgebraic ℚ (positive β s) ∧
    IsAlgebraic ℚ (extra α s) ∧ IsAlgebraic ℚ (extra β s) := by
  have a := mem_algebraicClosure_iff.mpr ha
  have b := mem_algebraicClosure_iff.mpr hb
  have lo : min α β ∈ K := by rcases min_choice α β with h|h <;> rw [h] <;> assumption
  obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hit).1
  have u := algebraic_candidate a b (accepted_iff.mp hit).highRange.2 hd
  have j : J (min α β) d ∈ K :=
    sub_mem (sub_mem (sub_mem (sub_mem (mul_mem three_mem (add_mem lo u)) two_mem)
      (pow_mem lo 2)) (mul_mem lo u)) (pow_mem u 2)
  have hs : s ∈ K := by
    rw [← eq]
    exact div_mem (mul_mem (sub_mem two_mem lo) j)
      (mul_mem (mul_mem three_mem u) (sub_mem (one_mem _) u))
  obtain ⟨u1,p,j1⟩ := data_closed a hs
  obtain ⟨u2,q,j2⟩ := data_closed b hs
  simp only [← mem_algebraicClosure_iff]
  exact ⟨hs,u1,u2,p,q,j1,j2⟩

end
end ChemProofs.CPERecovery.Octic.Observation.Own
