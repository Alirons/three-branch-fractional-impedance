module

public import ChemProofs.CPEOcticImplicit
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! A regular zero in each vertical section of a closed rectangle. The
    derivative formula controls observables on the same zero graph. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation
open scoped Topology ContDiff
noncomputable section

structure RegularSections (F : ℝ → ℝ → ℝ) (I : Set ℝ) (a b : ℝ) : Prop where
  ordered : a≤b
  edges : ∀ c ∈ I, F c a<0 ∧ 0<F c b
  analytic : ∀ c ∈ I, ∀ e ∈ Set.Icc a b,
    ContDiffAt ℝ ω (fun z : ℝ × ℝ => F z.1 z.2) (c,e)
  vertical : ∀ c ∈ I, ∀ e ∈ Set.Icc a b, 0<deriv (F c) e

namespace RegularSections
variable {F : ℝ → ℝ → ℝ} {I : Set ℝ} {a b : ℝ}

theorem unique_root (h : RegularSections F I a b) {c : ℝ} (hc : c ∈ I) :
    ∃! e, e ∈ Set.Ioo a b ∧ F c e=0 := by
  have cont : ContinuousOn (F c) (Set.Icc a b) := fun e he =>
    (differentiableAt_of_deriv_ne_zero (h.vertical c hc e he).ne').continuousAt.continuousWithinAt
  have mono := strictMonoOn_of_deriv_pos (convex_Icc a b) cont (fun e he => h.vertical c hc e (interior_subset he))
  obtain ⟨left,right⟩ := h.edges c hc
  obtain ⟨e,he,zero⟩ := intermediate_value_Icc h.ordered cont
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨left.le,right.le⟩)
  have el := lt_of_le_of_ne he.1 (fun eqn => left.ne ((congrArg (F c) eqn).trans zero))
  have er := lt_of_le_of_ne he.2 (fun eqn => right.ne' ((congrArg (F c) eqn).symm.trans zero))
  exact ⟨e,⟨⟨el,er⟩,zero⟩,fun v hv => mono.injOn ⟨hv.1.1.le,hv.1.2.le⟩ he (hv.2.trans zero.symm)⟩

def root (h : RegularSections F I a b) (c : ℝ) : ℝ := by
  classical
  exact if hc : c ∈ I then (h.unique_root hc).choose else 0

theorem root_spec (h : RegularSections F I a b) {c : ℝ} (hc : c ∈ I) :
    h.root c ∈ Set.Ioo a b ∧ F c (h.root c)=0 := by
  simp only [root,dif_pos hc]
  exact (h.unique_root hc).choose_spec.1

theorem eq_root (h : RegularSections F I a b) {c e : ℝ} (hc : c ∈ I)
    (he : e ∈ Set.Icc a b) (zero : F c e=0) : e=h.root c := by
  obtain ⟨left,right⟩ := h.edges c hc
  have el := lt_of_le_of_ne he.1 (fun eqn => left.ne ((congrArg (F c) eqn).trans zero))
  have er := lt_of_le_of_ne he.2 (fun eqn => right.ne' ((congrArg (F c) eqn).symm.trans zero))
  exact (h.unique_root hc).unique ⟨⟨el,er⟩,zero⟩ (h.root_spec hc)

theorem analytic_extension (h : RegularSections F I a b) {c : ℝ} (hc : c ∈ I) :
    ∃ ψ : ℝ → ℝ, ψ c=h.root c ∧ AnalyticAt ℝ ψ c ∧
      (∀ᶠ u in 𝓝 c, F u (ψ u)=0) ∧ h.root =ᶠ[𝓝[I] c] ψ := by
  obtain ⟨inside,zero⟩ := h.root_spec hc
  have closed : h.root c ∈ Set.Icc a b := ⟨inside.1.le,inside.2.le⟩
  obtain ⟨ψ,value,analytic,near⟩ := analytic_zero (h.analytic c hc _ closed) zero (h.vertical c hc _ closed).ne'
  have openSet : Set.Ioo a b ∈ 𝓝 (ψ c) := isOpen_Ioo.mem_nhds (value ▸ inside)
  have stays : ∀ᶠ u in 𝓝 c, ψ u ∈ Set.Ioo a b := analytic.continuousAt openSet
  refine ⟨ψ,value,analytic,near,?_⟩
  filter_upwards [self_mem_nhdsWithin, (stays.and near).filter_mono (nhdsWithin_le_nhds : 𝓝[I] c ≤ 𝓝 c)]
    with u hu bounds
  exact (h.eq_root hu ⟨bounds.1.1.le,bounds.1.2.le⟩ bounds.2).symm

theorem continuous_root (h : RegularSections F I a b) : ContinuousOn h.root I := by
  intro c hc
  obtain ⟨_,_,smooth,_,agree⟩ := h.analytic_extension hc
  exact smooth.continuousAt.continuousWithinAt.congr_of_eventuallyEq_of_mem agree hc

def horizontal (H : ℝ → ℝ → ℝ) (c e : ℝ) := deriv (fun t => H t e) c
def verticalDeriv (H : ℝ → ℝ → ℝ) (c e : ℝ) := deriv (H c) e
def determinant (H F : ℝ → ℝ → ℝ) (c e : ℝ) :=
  horizontal H c e * verticalDeriv F c e - verticalDeriv H c e * horizontal F c e

private theorem along {H : ℝ → ℝ → ℝ} {c : ℝ} {ψ : ℝ → ℝ} {d : ℝ}
    (smooth : ContDiffAt ℝ ω (fun z : ℝ × ℝ => H z.1 z.2) (c,ψ c)) (slope : HasDerivAt ψ d c) :
    HasDerivAt (fun u => H u (ψ u)) (horizontal H c (ψ c)+d*verticalDeriv H c (ψ c)) c := by
  let L := fderiv ℝ (fun z : ℝ × ℝ => H z.1 z.2) (c,ψ c)
  have df : HasFDerivAt (fun z : ℝ × ℝ => H z.1 z.2) L (c,ψ c) :=
    (smooth.differentiableAt (by simp)).hasFDerivAt
  have cx : HasDerivAt (fun u : ℝ => (u,ψ c)) (1,0) c :=
    HasDerivAt.prodMk (hasDerivAt_id c) (hasDerivAt_const c (ψ c))
  have ey : HasDerivAt (fun e : ℝ => (c,e)) (0,1) (ψ c) :=
    HasDerivAt.prodMk (hasDerivAt_const (ψ c) c) (hasDerivAt_id (ψ c))
  have xy : HasDerivAt (fun u : ℝ => (u,ψ u)) (1,d) c := HasDerivAt.prodMk (hasDerivAt_id c) slope
  have xder : horizontal H c (ψ c)=L (1,0) := (df.comp_hasDerivAt_of_eq c cx rfl).deriv
  have yder : verticalDeriv H c (ψ c)=L (0,1) := (df.comp_hasDerivAt_of_eq (ψ c) ey rfl).deriv
  have split : L (1,d)=L (1,0)+d*L (0,1) := by
    calc
      L (1,d)=L ((1,0)+d • (0,1)) := by congr 1; ext <;> simp
      _ = _ := by rw [map_add,map_smul]; rfl
  rw [xder,yder,← split]
  exact df.comp_hasDerivAt_of_eq c xy rfl

theorem observable_continuous (h : RegularSections F I a b) {H : ℝ → ℝ → ℝ}
    (smooth : ∀ c ∈ I, ContDiffAt ℝ ω (fun z : ℝ × ℝ => H z.1 z.2) (c,h.root c)) :
    ContinuousOn (fun c => H c (h.root c)) I := by
  intro c hc
  have pair : ContinuousWithinAt (fun u : ℝ => (u,h.root u)) I c :=
    continuousWithinAt_id.prodMk (h.continuous_root c hc)
  exact (smooth c hc).continuousAt.comp_continuousWithinAt_of_eq pair rfl

theorem observable_slope (h : RegularSections F I a b) {H : ℝ → ℝ → ℝ} {c : ℝ}
    (hc : c ∈ interior I) (hg : ContDiffAt ℝ ω (fun z : ℝ × ℝ => H z.1 z.2) (c,h.root c)) :
    deriv (fun t => H t (h.root t)) c * verticalDeriv F c (h.root c) = determinant H F c (h.root c) := by
  have hi : c ∈ I := interior_subset hc
  obtain ⟨inside,_⟩ := h.root_spec hi
  obtain ⟨ψ,value,smooth,near,agree⟩ := h.analytic_extension hi
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hc)] at agree
  have derivψ := smooth.differentiableAt.hasDerivAt
  have fSmooth := h.analytic c hi _ (show h.root c ∈ Set.Icc a b from ⟨inside.1.le,inside.2.le⟩)
  rw [← value] at fSmooth hg ⊢
  have df := along fSmooth derivψ
  have dg := along hg derivψ
  have z : (fun t => F t (ψ t)) =ᶠ[𝓝 c] (fun _ => 0) := near
  have eqF : HasDerivAt (fun _ : ℝ => (0:ℝ)) (horizontal F c (ψ c)+deriv ψ c*verticalDeriv F c (ψ c)) c :=
    df.congr_of_eventuallyEq z.symm
  have eqG : HasDerivAt (fun t => H t (h.root t)) (horizontal H c (ψ c)+deriv ψ c*verticalDeriv H c (ψ c)) c :=
    dg.congr_of_eventuallyEq (agree.mono (fun t ht => congrArg (H t) ht))
  have cancel := eqF.unique (hasDerivAt_const c (0:ℝ))
  rw [eqG.deriv]
  unfold determinant
  linear_combination (verticalDeriv H c (ψ c))*cancel

end RegularSections
end
end ChemProofs.CPERecovery.Octic.Observation
