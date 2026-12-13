module

public import ChemProofs.CPELogistic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Section 6. Identifiability directly from the *real density* for any
    finite number of distinct logistic keys in the physical range.
    This proof is independent of the literature references. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Spectrum
open Complex Filter Topology
open scoped Classical
noncomputable section

def pdf (k : Key) (u : ℝ) :=
  k.a*Real.exp (k.a*u+k.b)/(1+Real.exp (k.a*u+k.b))^2

private theorem real_axis {f : ℂ → ℂ} (df : Differentiable ℂ f) (eq : ∀ u : ℝ, f (u:ℂ)=0) :
    ∀ z, f z=0 := by
  have lim : Tendsto (fun u : ℝ => (u:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (show Continuous (fun u : ℝ => (u:ℂ)) by fun_prop).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change u≠0 at hu
      change (u:ℂ) ≠ 0
      simpa using hu
  have often : ∃ᶠ z in 𝓝[≠] (0:ℂ), f z=(0:ℂ) := by
    intro h
    obtain ⟨u,ne⟩ := (lim.eventually h).exists
    exact ne (eq u)
  have h := (Complex.analyticOnNhd_univ_iff_differentiable.mpr df).eq_of_frequently_eq
    (g:=fun _ => (0:ℂ))
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_const _)) often
  exact fun z => congrFun h z

private def clearedDensity (S : Finset Key) (w : Key → ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ S, ((w k:ℂ)*k.a*exp (argZ k z)) * ∏ j ∈ S.erase k, (factor j z)^2

private theorem clear_density (S : Finset Key) (w : Key → ℝ)
    (h : ∀ u, ∑ k ∈ S, w k * pdf k u = 0) :
    ∀ z, clearedDensity S w z=0 := by
  apply real_axis
  · unfold clearedDensity factor argZ
    fun_prop
  intro u
  have e : (∑ k ∈ S, ((w k:ℂ)*k.a*exp (argZ k u))/(factor k u)^2) = 0 := by
    have he := congrArg (fun r : ℝ => (r:ℂ)) (h u)
    simpa only [pdf,ofReal_sum,ofReal_mul,ofReal_div,ofReal_exp,ofReal_add,ofReal_pow,
      ofReal_one,ofReal_zero,argZ,factor,← mul_div_assoc,← mul_assoc] using he
  have eq := congrArg (fun v : ℂ => v * ∏ k ∈ S, (factor k u)^2) e
  simp only [Finset.sum_mul,zero_mul] at eq
  unfold clearedDensity
  refine Eq.trans (Finset.sum_congr rfl ?_) eq
  intro k hk
  have nz : factor k u ≠ 0 := by
    have t : 0<1+Real.exp (k.a*u+k.b) := by positivity
    simpa only [factor,argZ,ofReal_add,ofReal_one,ofReal_exp,ofReal_mul] using
      (ofReal_ne_zero.mpr t.ne')
  rw [← Finset.mul_prod_erase _ _ hk,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero 2 nz)]

theorem density_independent (S : Finset Key) (w : Key → ℝ)
    (h : ∀ u, ∑ k ∈ S, w k * pdf k u = 0) : ∀ k ∈ S, w k=0 := by
  let T := S.filter (fun k => w k≠0)
  have hT : ∀ u, ∑ k ∈ T, w k * pdf k u = 0 := by
    intro u
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_) (h u)
    intro k hk hn
    have zero : w k=0 := by by_contra ne; exact hn (Finset.mem_filter.mpr ⟨hk,ne⟩)
    simp [zero]
  intro i hi
  by_contra ne
  have hn : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,ne⟩⟩
  obtain ⟨k,hk,top⟩ := Finset.exists_max_image T Key.a hn
  have eq := clear_density T w hT (pole k)
  unfold clearedDensity at eq
  rw [Finset.sum_eq_single_of_mem k hk] at eq
  · have nz : (∏ j ∈ T.erase k, (factor j (pole k))^2) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      obtain ⟨neq,mem⟩ := Finset.mem_erase.mp hj
      exact pow_ne_zero 2 (fun e => neq (unique_top (top j mem) e))
    have wk : w k ≠ 0 := (Finset.mem_filter.mp hk).2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr wk)
      (ofReal_ne_zero.mpr k.lo.ne')) (Complex.exp_ne_zero _)) nz eq
  · intro j _ neq
    have zero : (factor k (pole k))^2=0 := by rw [vanishes]; norm_num
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm neq,hk⟩) zero,mul_zero]

theorem density_identifies (S : Finset Key) (w v : Key → ℝ)
    (h : ∀ u, ∑ k ∈ S, w k * pdf k u = ∑ k ∈ S, v k * pdf k u) :
    ∀ k ∈ S, w k=v k := by
  have he : ∀ u, ∑ k ∈ S, (w k-v k) * pdf k u = 0 := by
    intro u
    simp only [sub_mul,Finset.sum_sub_distrib,h,sub_self]
  exact fun k hk => sub_eq_zero.mp (density_independent S (fun k => w k-v k) he k hk)

theorem density_weight (K : Network) (l : Leg) (u : ℝ) :
    density K l u = mixing K l * pdf (key l) u ∧
    0<mixing K l ∧ mixing K l * total K = l.R := by
  have ht := add_pos K.first.pos K.second.pos
  refine ⟨?_,div_pos l.pos ht,div_mul_cancel₀ _ ht.ne'⟩
  rw [density,pdf,(t_eq l u).1]
  simp only [key]
  ring

theorem coincident_iff {K L : Network} (same : key K.first = key K.second) :
    EqualSpectra K L ↔ K.d=L.d ∧ K.pureCPE=L.pureCPE ∧
    key L.first = key K.first ∧ key L.second = key K.first ∧ total K = total L := by
  rw [spectrum_iff]
  constructor
  · rintro ⟨d,c,e⟩
    have a : key L.first = key K.first := by
      by_contra ne
      have h := e (key L.first)
      simp [mass,entry,← same,ne] at h
      split_ifs at h <;> linarith [L.first.pos,L.second.pos]
    have b : key L.second = key K.first := by
      by_contra ne
      have h := e (key L.second)
      simp [mass,entry,← same,a,ne] at h
      linarith [L.second.pos]
    exact ⟨d,c,a,b,by simpa [mass,entry,← same,a,b,total] using e (key K.first)⟩
  · rintro ⟨d,c,a,b,tot⟩
    refine ⟨d,c,?_⟩
    intro k
    by_cases h : k=key K.first
    · simpa [mass,entry,← same,a,b,h,total] using tot
    · simp [mass,entry,← same,a,b,h]

end
end ChemProofs.CPERecovery.Model.Spectrum
