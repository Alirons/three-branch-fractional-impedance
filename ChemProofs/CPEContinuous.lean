module

public import ChemProofs.CPELogSpectrum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

/-! From principal powers at every positive angular frequency to the physical
    component values, including the coincident location-scale case. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Spectrum
open Complex
open scoped Classical
noncomputable section

def key (l : Leg) : Key := ⟨l.cpe.a,Real.log (l.R*l.cpe.Q),l.cpe.lo,l.cpe.hi⟩
def entry (l : Leg) (k : Key) := if k=key l then l.R else 0
def mass (K : Network) (k : Key) := entry K.first k + entry K.second k

def background (K : Network) (z : ℂ) :=
  (K.d:ℂ) + exp (-(K.pureCPE.a:ℂ)*z) / K.pureCPE.Q

def legZ (l : Leg) (s : ℂ) := (l.R:ℂ) / (1 + (l.R:ℂ)*l.cpe.Q*s^(l.cpe.a:ℂ))
def impedance (K : Network) (s : ℂ) : ℂ :=
  (K.d:ℂ) + 1/((K.pureCPE.Q:ℂ)*s^(K.pureCPE.a:ℂ)) + legZ K.first s + legZ K.second s

def EqualSpectra (K L : Network) : Prop :=
  ∀ ω : ℝ, 0<ω → impedance K (ω*I) = impedance L (ω*I)

theorem leg_eq (l : Leg) {s : ℂ} (hs : s≠0) :
    legZ l s = (l.R:ℂ) / factor (key l) (log s) := by
  unfold legZ factor argZ
  simp only [key,cpow_def_of_ne_zero hs,exp_add,← ofReal_exp,
    Real.exp_log (mul_pos l.pos l.cpe.pos),ofReal_mul]
  rw [mul_comm (log s)]
  ring

theorem decomposition (K : Network) {s : ℂ} (hs : s≠0) (S : Finset Key)
    (a : key K.first ∈ S) (b : key K.second ∈ S) :
    impedance K s = background K (log s) + ∑ k ∈ S, (mass K k:ℂ) / factor k (log s) := by
  have single (l : Leg) (hk : key l ∈ S) :
      (∑ k ∈ S, (entry l k:ℂ) / factor k (log s)) = legZ l s := by
    rw [Finset.sum_eq_single_of_mem _ hk,leg_eq l hs]
    · simp [entry]
    · intro k _ ne
      simp [entry,ne]
  simp only [mass,ofReal_add,add_div,Finset.sum_add_distrib,single _ a,single _ b]
  unfold impedance background
  rw [cpow_def_of_ne_zero hs,neg_mul,exp_neg,mul_comm (log s)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem step_eq (K : Network) :
    (background K 1 - background K 0)*exp (-(K.pureCPE.a:ℂ)) =
      background K 2 - background K 1 := by
  simp only [background,mul_zero,exp_zero,mul_one,mul_two,exp_add]
  ring

private theorem nontrivial_step (K : Network) : background K 1 - background K 0 ≠ 0 := by
  have nz : exp (-(K.pureCPE.a:ℂ)) ≠ 1 := by
    rw [← ofReal_neg,← ofReal_exp,Ne,ofReal_eq_one,Real.exp_eq_one_iff]
    exact neg_ne_zero.mpr K.pureCPE.lo.ne'
  apply ne_of_apply_ne (fun t : ℂ => t * (K.pureCPE.Q:ℂ))
  simp only [background,mul_zero,exp_zero,mul_one,add_sub_add_left_eq_sub,sub_mul,
    div_mul_cancel₀ _ (ofReal_ne_zero.mpr K.pureCPE.pos.ne'),zero_mul]
  exact sub_ne_zero.mpr nz

theorem background_unique {K L : Network} (eq : ∀ z, background K z=background L z) :
    K.d=L.d ∧ K.pureCPE=L.pureCPE := by
  have a : exp (-(K.pureCPE.a:ℂ)) = exp (-(L.pureCPE.a:ℂ)) := by
    apply mul_left_cancel₀ (nontrivial_step K)
    rw [step_eq,eq 2,eq 1,eq 0,step_eq]
  rw [← ofReal_neg,← ofReal_neg,← ofReal_exp,← ofReal_exp,ofReal_inj,Real.exp_eq_exp,
    neg_inj] at a
  have h := congrArg₂ (· - ·) (eq 1) (eq 0)
  have nz := nontrivial_step L
  simp only [background,mul_one,mul_zero,exp_zero,a,add_sub_add_left_eq_sub,← sub_div] at h nz
  have en : exp (-(L.pureCPE.a:ℂ))-1 ≠ 0 := by
    intro z
    exact nz (by rw [z,zero_div])
  simp only [div_eq_mul_inv] at h
  have q := mul_left_cancel₀ en h
  rw [inv_inj,ofReal_inj] at q
  have c := CPE.ext a q
  have d := eq 0
  simp only [background,c,add_left_inj,ofReal_inj] at d
  exact ⟨d,c⟩

/-- The measured spectrum is equivalent to the series resistance, the pure
    branch, and *total* resistance at each distinct logistic key. -/
theorem spectrum_iff (K L : Network) : EqualSpectra K L ↔
    K.d=L.d ∧ K.pureCPE=L.pureCPE ∧ ∀ k, mass K k=mass L k := by
  let S : Finset Key := {key K.first,key K.second,key L.first,key L.second}
  have k1 : key K.first ∈ S := by simp [S]
  have k2 : key K.second ∈ S := by simp [S]
  have l1 : key L.first ∈ S := by simp [S]
  have l2 : key L.second ∈ S := by simp [S]
  constructor
  · intro e
    let g := fun z => background K z - background L z
    let w := fun k => mass K k - mass L k
    have dg : Differentiable ℂ g := by unfold g background; fun_prop
    have zero (u : ℝ) : g (line u) + ∑ k ∈ S, (w k:ℂ) / factor k (line u) = 0 := by
      have hu := Real.exp_pos u
      have hs := mul_ne_zero (ofReal_ne_zero.mpr hu.ne') I_ne_zero
      have h := e (Real.exp u) hu
      rw [decomposition K hs S k1 k2,decomposition L hs S l1 l2,log_ofReal_mul hu I_ne_zero,
        Real.log_exp,log_I] at h
      simp only [g,w,line,ofReal_sub,sub_div,Finset.sum_sub_distrib]
      linear_combination h
    obtain ⟨weight,bg⟩ := independent S w dg zero
    obtain ⟨d,c⟩ := background_unique (K:=K) (L:=L) (fun z => sub_eq_zero.mp (bg z))
    refine ⟨d,c,?_⟩
    intro k
    by_cases hk : k ∈ S
    · exact sub_eq_zero.mp (weight k hk)
    · have outside (j : Key) (hj : j ∈ S) : k≠j := fun x => hk (x.symm ▸ hj)
      simp [mass,entry,outside _ k1,outside _ k2,outside _ l1,outside _ l2]
  · rintro ⟨d,c,m⟩ ω hω
    have hs := mul_ne_zero (ofReal_ne_zero.mpr hω.ne') I_ne_zero
    rw [decomposition K hs S k1 k2,decomposition L hs S l1 l2]
    simp only [background,c,d,m]

private theorem leg_unique {l r : Leg} (h : key l=key r) (e : l.R=r.R) : l=r := by
  have b : Real.log (l.R*l.cpe.Q)=Real.log (r.R*r.cpe.Q) := congrArg Key.b h
  have q := congrArg Real.exp b
  rw [Real.exp_log (mul_pos l.pos l.cpe.pos),Real.exp_log (mul_pos r.pos r.cpe.pos),e] at q
  exact Leg.ext (CPE.ext (congrArg Key.a h) (mul_left_cancel₀ r.pos.ne' q)) e

theorem identify {K L : Network} (ne : key K.first ≠ key K.second)
    (eq : EqualSpectra K L) : K.Equivalent L := by
  obtain ⟨d,c,h⟩ := (spectrum_iff K L).mp eq
  refine ⟨d,c,?_⟩
  have m₁ := h (key K.first)
  have m₂ := h (key K.second)
  simp only [mass,entry,if_pos rfl,if_neg ne,if_neg (Ne.symm ne),add_zero,zero_add] at m₁ m₂
  have match₁ : key K.first = key L.first ∨ key K.first = key L.second := by
    by_contra! g
    exact K.first.pos.ne' (by simpa [g.1,g.2] using m₁)
  have match₂ : key K.second = key L.first ∨ key K.second = key L.second := by
    by_contra! g
    exact K.second.pos.ne' (by simpa [g.1,g.2] using m₂)
  rcases match₁ with a|a <;> rcases match₂ with b|b
  · exact (ne (a.trans b.symm)).elim
  · have x := fun e : key K.first=key L.second => ne (e.trans b.symm)
    have y := fun e : key K.second=key L.first => ne (a.trans e.symm)
    exact Or.inl ⟨leg_unique a (by simpa only [if_pos a,if_neg x,add_zero] using m₁),
      leg_unique b (by simpa only [if_neg y,if_pos b,zero_add] using m₂)⟩
  · have x := fun e : key K.first=key L.first => ne (e.trans b.symm)
    have y := fun e : key K.second=key L.second => ne (a.trans e.symm)
    exact Or.inr ⟨leg_unique a (by simpa only [if_neg x,if_pos a,zero_add] using m₁),
      leg_unique b (by simpa only [if_pos b,if_neg y,add_zero] using m₂)⟩
  · exact (ne (a.trans b.symm)).elim

end
end ChemProofs.CPERecovery.Model.Spectrum
