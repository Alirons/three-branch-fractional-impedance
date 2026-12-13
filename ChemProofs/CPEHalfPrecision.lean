module

public import ChemProofs.CPEWeightChange
public import ChemProofs.CPEOcticDistribution
public import ChemProofs.CPEOcticSections

/-! Enclose the exact Table 2 witness by refining its residual zero.
    All endpoints are integers on the existing 10⁻¹⁶ grid. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Calibration
open Cert Collision
noncomputable section

def xs : Span := ⟨4596853504255000,4596853504259000⟩
def fine := atJet (fixedJet half) (constantJet xs)

theorem half_val : coord half=1/2 := by norm_num [coord,half,scale,grid]
theorem admissible : (1/2:ℝ) ∈ parameterInterval := by
  norm_num [parameterInterval,wideC,coord,scale,grid]

theorem offset {x : ℝ} (h : x ∈ Set.Icc Octic.left Octic.right) :
    x-wideGuide (1/2) ∈ offsetInterval := by
  norm_num [Octic.left,Octic.right] at h
  norm_num [wideGuide,guideBase,guideSlope,offsetInterval,wideE,coord,scale,grid]
  constructor <;> linarith [h.1,h.2]

theorem agree {x : ℝ} (h : x ∈ Set.Icc Octic.left Octic.right) :
    Matches (1/2) x (atReal (1/2) x) := by
  apply certifiedEnclosure.graph_matches admissible (offset h)
  norm_num [Octic.left,Octic.right] at h
  linarith [h.2]

theorem at_point (j : ℤ) :
    (atJet (fixedJet half) (fixedJet j) .residual).Bounds
      (fun _ => atReal (1/2) (coord j) .residual) 0 := by
  rw [← half_val]
  exact analytic_enclosure (fixed_bound half 0) (fixed_bound j 0) .residual

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem locate {x : ℝ} (h : x ∈ Set.Icc Octic.left Octic.right) (hz : Octic.residual x=0) :
    xs.Holds x := by
  have low : atReal (1/2) (coord xs.lo) .residual < 0 :=
    negative (at_point xs.lo (by decide +kernel)).1 (by decide +kernel)
  have high : 0 < atReal (1/2) (coord xs.hi) .residual :=
    positive_jet (f:=fun _ => atReal (1/2) (coord xs.hi) .residual) (t:=0) (at_point xs.hi) (by decide +kernel)
  let F := continuation .residual (1/2)
  have vert (u) (hu : u ∈ offsetInterval) : 0 < deriv F u :=
    certifiedEnclosure.graph.vertical _ admissible u hu
  have cont : ContinuousOn F (Set.Icc (coord wideE.lo) (coord wideE.hi)) := fun u hu =>
    (differentiableAt_of_deriv_ne_zero (vert u hu).ne').continuousAt.continuousWithinAt
  have mono := strictMonoOn_of_deriv_pos (convex_Icc _ _) cont
    (fun u hu => vert u (interior_subset hu))
  have ev (u : ℝ) : F (u-wideGuide (1/2)) = atReal (1/2) u .residual := by
    unfold F continuation
    rw [show wideGuide (1/2)+(u-wideGuide (1/2))=u by ring]
  have eq : atReal (1/2) x .residual=0 := (agree h).residual.symm.trans hz
  have ll : coord xs.lo ∈ Set.Icc Octic.left Octic.right := by
    norm_num [Octic.left,Octic.right,xs,coord,scale,grid]
  have rr : coord xs.hi ∈ Set.Icc Octic.left Octic.right := by
    norm_num [Octic.left,Octic.right,xs,coord,scale,grid]
  apply inSegment.mpr
  constructor
  · by_contra! bad
    have v := mono (offset h) (offset ll) (sub_lt_sub_right bad _)
    rw [ev,ev,eq] at v
    exact low.not_ge v.le
  · by_contra! bad
    have v := mono (offset rr) (offset h) (sub_lt_sub_right bad _)
    rw [ev,ev,eq] at v
    exact high.not_ge v.le

theorem widen {a b : Span} {x : ℝ} (h : a.Holds x) (l : b.lo≤a.lo) (r : a.hi≤b.hi) :
    b.Holds x :=
  ⟨le_trans (by exact_mod_cast l : (b.lo:ℝ)≤a.lo) h.1,
   le_trans h.2 (by exact_mod_cast r : (a.hi:ℝ)≤b.hi)⟩

structure Box (e : Octic.CircuitPair) : Prop where
  x : xs.Holds e.U.a
  p : (Span.mk 3567713540000000 3567713544000000).Holds e.p
  q : (Span.mk 3356670741000000 3356670746000000).Holds e.q
  n : (Span.mk 4631208091000000 4631208096000000).Holds e.n
  m : (Span.mk 3859058207000000 3859058212000000).Holds e.m
  t : (Span.mk 3782646392000000 3782646398000000).Holds e.t
  g : (Span.mk 3064503600000000 3064503650000000).Holds e.V.a
  y : (Span.mk 6701038680000000 6701038740000000).Holds e.B.a

variable {e : Octic.CircuitPair}

theorem enclose (h : Octic.Calibrated e) : Box e := by
  have hx := locate h.band h.zero
  have m := agree h.band
  have enc (reg : Quantity) : (fine reg).Bounds (fun _ => atReal (1/2) e.U.a reg) 0 := by
    rw [← half_val]
    exact analytic_enclosure (fixed_bound half 0) (constant_bound hx 0) reg
  refine ⟨hx,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.cp]
    exact widen (m.p.symm ▸ (enc .p (by decide +kernel)).1 : (fine .p).val.Holds (Pencil.p (1/2) e.U.a))
      (by decide +kernel) (by decide +kernel)
  · rw [h.cq]
    exact widen (m.q.symm ▸ (enc .q (by decide +kernel)).1 : (fine .q).val.Holds (Pencil.q (1/2) e.U.a))
      (by decide +kernel) (by decide +kernel)
  · rw [h.cn]
    exact widen (m.n.symm ▸ (enc .n (by decide +kernel)).1 : (fine .n).val.Holds (Pencil.n (1/2) e.U.a))
      (by decide +kernel) (by decide +kernel)
  · rw [h.cm]
    exact widen (m.m.symm ▸ (enc .m (by decide +kernel)).1 : (fine .m).val.Holds (Pencil.m (1/2) e.U.a))
      (by decide +kernel) (by decide +kernel)
  · rw [h.ct]
    exact widen (m.t.symm ▸ (enc .t (by decide +kernel)).1 : (fine .t).val.Holds (Pencil.t (1/2) e.U.a))
      (by decide +kernel) (by decide +kernel)
  · rw [h.cg]
    exact widen (m.g.symm ▸ (enc .g (by decide +kernel)).1 : (fine .g).val.Holds (Pencil.g (1/2) e.U.a))
      (by decide +kernel) (by decide +kernel)
  · rw [h.cy]
    exact widen (m.y.symm ▸ (enc .y (by decide +kernel)).1 : (fine .y).val.Holds (Pencil.y (1/2) e.U.a))
      (by decide +kernel) (by decide +kernel)

end
end ChemProofs.CPERecovery.Calibration
