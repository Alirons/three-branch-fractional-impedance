module

public import ChemProofs.CPEComponents
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Continuous comparison, Section 6. An independent finite-mixture argument
    by complex continuation on the log-frequency plane. No statistical
    identifiability theorem is assumed. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Spectrum
open Complex Filter Topology
open scoped Classical
noncomputable section

/-- b is log(R Q), so the logistic location is -b/a and scale is 1/a. -/
@[ext] structure Key where
  a : ℝ
  b : ℝ
  lo : 0<a
  hi : a<1

def line (u : ℝ) : ℂ := (u:ℂ) + (Real.pi:ℂ)/2*I
def argZ (k : Key) (z : ℂ) := (k.a:ℂ)*z + k.b
def factor (k : Key) (z : ℂ) := 1 + exp (argZ k z)
def pole (k : Key) : ℂ := (-(k.b/k.a):ℝ) + ((Real.pi/k.a:ℝ):ℂ)*I

private theorem first_zero {w : ℂ} (lo : 0<w.im) (hi : w.im≤Real.pi)
    (h : 1+exp w=0) : w=(Real.pi:ℂ)*I := by
  have e : exp w = -1 := by linear_combination h
  have t := log_exp ((neg_lt_zero.mpr Real.pi_pos).trans lo) hi
  rw [e,log_neg_one] at t
  exact t.symm

theorem regular (k : Key) (u : ℝ) : factor k (line u) ≠ 0 := by
  have val : (argZ k (line u)).im = k.a*(Real.pi/2) := by simp [argZ,line]
  have hi := (mul_lt_mul_of_pos_right k.hi (half_pos Real.pi_pos)).trans_le
    (by linarith [Real.pi_pos] : 1*(Real.pi/2) ≤ Real.pi)
  intro h
  have bad := first_zero (w:=argZ k (line u)) (val.symm ▸ mul_pos k.lo (half_pos Real.pi_pos))
    (val.trans_le hi.le) h
  rw [bad] at val
  simp at val
  exact hi.ne val.symm

theorem vanishes (k : Key) : factor k (pole k)=0 := by
  have e : argZ k (pole k) = (Real.pi:ℂ)*I := by
    apply Complex.ext <;> simp [argZ,pole] <;> field_simp [k.lo.ne']
    ring
  rw [factor,e,exp_pi_mul_I,add_neg_cancel]

theorem unique_top {j k : Key} (le : j.a ≤ k.a) (h : factor j (pole k)=0) : j=k := by
  have val : (argZ j (pole k)).im = j.a*(Real.pi/k.a) := by simp [argZ,pole]
  have pos := div_pos Real.pi_pos k.lo
  have top : k.a*(Real.pi/k.a) = Real.pi := by field_simp [k.lo.ne']
  have hi := (mul_le_mul_of_nonneg_right le pos.le).trans_eq top
  have e := first_zero (w:=argZ j (pole k)) (val.symm ▸ mul_pos j.lo pos) (val.trans_le hi) h
  have a : j.a=k.a := by
    apply mul_right_cancel₀ pos.ne'
    rw [top,← val,e]; simp
  have b := congrArg Complex.re e
  simp [argZ,pole,a] at b
  apply Key.ext a
  field_simp [k.lo.ne'] at b
  linarith

/-- An entire identity on the full imaginary-frequency observation line
    holds everywhere in log coordinates. -/
theorem entire {f : ℂ → ℂ} (df : Differentiable ℂ f) (eq : ∀ u, f (line u)=0) :
    ∀ z, f z=0 := by
  have lim : Tendsto line (𝓝[≠] (0:ℝ)) (𝓝[≠] (line 0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (show Continuous line by unfold line; fun_prop).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change u≠0 at hu
      change line u ≠ line 0
      simpa [line] using hu
  have often : ∃ᶠ z in 𝓝[≠] (line 0), f z=(0:ℂ) := by
    intro h
    obtain ⟨u,ne⟩ := (lim.eventually h).exists
    exact ne (eq u)
  have h := (Complex.analyticOnNhd_univ_iff_differentiable.mpr df).eq_of_frequently_eq
    (g:=fun _ => (0:ℂ))
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_const _)) often
  exact fun z => congrFun h z

def cleared (S : Finset Key) (w : Key → ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  g z * (∏ k ∈ S, factor k z) +
    ∑ k ∈ S, (w k:ℂ) * ∏ j ∈ S.erase k, factor j z

theorem cleared_zero (S : Finset Key) (w : Key → ℝ) {g : ℂ → ℂ} (dg : Differentiable ℂ g)
    (h : ∀ u, g (line u) + ∑ k ∈ S, (w k:ℂ) / factor k (line u) = 0) :
    ∀ z, cleared S w g z=0 := by
  apply entire
  · unfold cleared factor argZ
    fun_prop
  intro u
  have e := congrArg (fun v : ℂ => v * ∏ k ∈ S, factor k (line u)) (h u)
  simp only [add_mul,Finset.sum_mul,zero_mul] at e
  unfold cleared
  refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_)) e
  intro k hk
  rw [← Finset.mul_prod_erase _ _ hk,← mul_assoc,div_mul_cancel₀ _ (regular k u)]

/-- Select a pole of the largest exponent among terms with nonzero weight.
    It is regular for every other factor. The cleared identity at that point
    gives a contradiction even with an arbitrary entire background. -/
theorem independent (S : Finset Key) (w : Key → ℝ) {g : ℂ → ℂ} (dg : Differentiable ℂ g)
    (h : ∀ u, g (line u) + ∑ k ∈ S, (w k:ℂ) / factor k (line u) = 0) :
    (∀ k ∈ S, w k=0) ∧ ∀ z, g z=0 := by
  let T := S.filter (fun k => w k≠0)
  have hT : ∀ u, g (line u) + ∑ k ∈ T, (w k:ℂ) / factor k (line u) = 0 := by
    intro u
    have same : (∑ k ∈ T, (w k:ℂ) / factor k (line u)) =
        ∑ k ∈ S, (w k:ℂ) / factor k (line u) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hn
      have zero : w k=0 := by by_contra ne; exact hn (Finset.mem_filter.mpr ⟨hk,ne⟩)
      simp [zero]
    rw [same,h]
  have empty : T=∅ := by
    by_contra hn
    obtain ⟨k,hk,top⟩ := Finset.exists_max_image T Key.a (Finset.nonempty_iff_ne_empty.mpr hn)
    have eq := cleared_zero T w dg hT (pole k)
    have zero : (∏ j ∈ T, factor j (pole k)) = 0 := Finset.prod_eq_zero hk (vanishes k)
    unfold cleared at eq
    rw [zero,mul_zero,zero_add,Finset.sum_eq_single_of_mem k hk] at eq
    · have nz : (∏ j ∈ T.erase k, factor j (pole k)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj e
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
        exact ne (unique_top (top j mem) e)
      have weight : w k ≠ 0 := (Finset.mem_filter.mp hk).2
      exact mul_ne_zero (ofReal_ne_zero.mpr weight) nz eq
    · intro j _ ne
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ne,hk⟩) (vanishes k),mul_zero]
  refine ⟨?_,entire dg (fun u => by simpa [empty] using hT u)⟩
  intro k hk
  by_contra ne
  have mem : k ∈ T := Finset.mem_filter.mpr ⟨hk,ne⟩
  simp [empty] at mem

end
end ChemProofs.CPERecovery.Model.Spectrum
