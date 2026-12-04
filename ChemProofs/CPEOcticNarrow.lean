module

public import ChemProofs.CPEOcticStable
public import ChemProofs.CPEIntervalTransport

/-! A verified cell controls every real section through it. The extra unit in
    the vertical enclosure supplies a neighbourhood at either edge, so that
    the derivative statement applies to the original pencil on the closed band. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision
open scoped Topology
noncomputable section

def window (w : ℤ) (c : ℝ) := Set.Icc (predictor c-coord w) (predictor c+coord w)

theorem predictor_formula (c : ℝ) : predictor c =
    45968535/100000000-(90974/100000)*(c-1/2)+(118/1000)*(c-1/2)^2 := by
  norm_num [predictor,coord,scale,grid,intercept,slope,curvature,half] <;> ring

theorem mem_narrow_window {c x : ℝ} : x ∈ window width c ↔ |x-predictor c|≤6/1000000 := by
  change _ ≤ x ∧ x ≤ _ ↔ _
  rw [abs_le,show coord width=(6:ℝ)/1000000 by norm_num [coord,width,scale,grid]]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem predict_bound {j : Jet} {f : ℝ → ℝ} {t : ℝ} (h : j.Bounds f t) :
    (predictJet j).Bounds (fun z => predictor (f z)) t := by
  have d := Jet.boundSub h (fixed_bound half t)
  exact Jet.boundAdd (Jet.boundAdd (fixed_bound intercept t) (Jet.boundMul (fixed_bound slope t) d))
    (Jet.boundMul (Jet.boundMul (fixed_bound curvature t) d) d)

@[simp] theorem coord_neg (k : ℤ) : coord (-k) = -coord k := by unfold coord; rw [Int.cast_neg]; ring

private theorem x_mem {s : Span} {c x : ℝ} (hc : s.Holds c) (hx : x ∈ window pad c) :
    (xInterval s).Holds x := by
  have guide := (predict_bound (constant_bound hc x) rfl).1
  have off : (⟨-pad,pad⟩ : Span).Holds (x-predictor c) := by
    apply inSegment.mpr
    change coord (-pad)≤x-predictor c ∧ x-predictor c≤coord pad
    rw [coord_neg]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  unfold xInterval
  rw [show x=predictor c+(x-predictor c) by ring]
  exact Span.contains_add guide off

theorem vertical_bound {s : Span} {c x : ℝ} (hc : s.Holds c) (hx : x ∈ window pad c)
    (q : Quantity) : (vertical s q).Bounds (fun z => atReal c z q) x :=
  analytic_enclosure (constant_bound hc x) (variable_bound (x_mem hc hx)) q

def edgeFn (off : ℤ) (c : ℝ) := atReal c (predictor c+coord off) .residual

private theorem edge_bound {s : Span} {c : ℝ} {off : ℤ} (hc : s.Holds c)
    (ho : -width≤off ∧ off≤width) : (alongGuide s).Bounds (edgeFn off) c :=
  analytic_enclosure (variable_bound hc) (Jet.boundAdd (predict_bound (variable_bound hc))
    (constant_bound (scaled_mem ho : (⟨-width,width⟩ : Span).Holds (coord off)) c)) .residual

private theorem anchor_bound (m off : ℤ) :
    (anchorJet m off).Bounds (fun _ => edgeFn off (coord m)) (coord m) :=
  analytic_enclosure (fixed_bound m _) (Jet.boundAdd (predict_bound (fixed_bound m _))
    (fixed_bound off _)) .residual

private theorem edge_mem {i : ℕ} {c : ℝ} {off : ℤ} (hc : (cellInterval i).Holds c)
    (ho : -width≤off ∧ off≤width) (along : (alongGuide (cellInterval i)).good=true)
    (anchor : (anchorJet (cellMiddle i) off).good=true) :
    (edgeValue (cellInterval i) (cellMiddle i) off).Holds (edgeFn off c) := by
  refine transport_sound hc (x₀ := coord (cellMiddle i)) ?_ (exact_mem _) ((anchor_bound _ _ anchor).1) ?_
  · apply scaled_mem
    simp [cellInterval,cellMiddle,cellStart] <;> omega
  · intro z hz
    exact (regular_bounds (edge_bound hz ho) along).2

structure NarrowFacts (i : ℕ) : Prop where
  guards : ∀ q ∈ narrowGuards, positiveJet (vertical (cellInterval i) q)=true
  verticalGood : (vertical (cellInterval i) .residual).good=true
  floor : slopeFloor < (vertical (cellInterval i) .residual).slope.lo
  along : (alongGuide (cellInterval i)).good=true
  leftGood : (anchorJet (cellMiddle i) (-width)).good=true
  rightGood : (anchorJet (cellMiddle i) width).good=true
  leftSign : (edgeValue (cellInterval i) (cellMiddle i) (-width)).hi<0
  rightSign : 0<(edgeValue (cellInterval i) (cellMiddle i) width).lo

theorem facts_of_check {i : ℕ} (h : narrowCheck i=true) : NarrowFacts i := by
  simp only [narrowCheck,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,k⟩ := h
  exact ⟨a,b,c,d,e,f,g,k⟩

private theorem padded {i : ℕ} {c x : ℝ} (h : NarrowFacts i) (hc : (cellInterval i).Holds c)
    (hx : x ∈ window pad c) :
    Octic.Observation.PencilDomain c x ∧ Pencil.residual c x=atReal c x .residual := by
  apply physical_of_guards (equations c x)
  exact fun q hq => positive_jet (vertical_bound hc hx q) (h.guards q hq)

private theorem padding : coord width < coord pad := by norm_num [coord,width,pad,scale,grid]
private theorem width_pos : 0<coord width := by norm_num [coord,width,scale,grid]

theorem cell_derivative {i : ℕ} {c x : ℝ} (h : NarrowFacts i) (hc : (cellInterval i).Holds c)
    (hx : x ∈ window width c) :
    Octic.Observation.PencilDomain c x ∧ (13:ℝ)/5 < deriv (Pencil.residual c) x := by
  have l : predictor c-coord pad<x := by linarith [hx.1,padding]
  have u : x<predictor c+coord pad := by linarith [hx.2,padding]
  have inside : x ∈ window pad c := ⟨l.le,u.le⟩
  have eqv : Pencil.residual c =ᶠ[𝓝 x] (fun z => atReal c z .residual) :=
    Filter.mem_of_superset (Ioo_mem_nhds l u) fun z hz => (padded h hc ⟨hz.1.le,hz.2.le⟩).2
  refine ⟨(padded h hc inside).1,?_⟩
  rw [eqv.deriv_eq]
  have interval := (regular_bounds (vertical_bound hc inside .residual) h.verticalGood).2.2
  have bound : coord slopeFloor<coord (vertical (cellInterval i) .residual).slope.lo := by
    apply div_lt_div_of_pos_right _ scale_pos
    exact_mod_cast h.floor
  have num : coord slopeFloor=(13:ℝ)/5 := by norm_num [coord,slopeFloor,scale,grid]
  rw [← num]
  exact bound.trans_le (inSegment.mp interval).1

theorem cell_positive_pole {i : ℕ} {c x : ℝ} (h : NarrowFacts i) (hc : (cellInterval i).Holds c)
    (hx : x ∈ window width c) : Pencil.p c x<1/2 := by
  have inside : x ∈ window pad c := ⟨by linarith [hx.1,padding],by linarith [hx.2,padding]⟩
  have guards (q : Quantity) (hq : q ∈ narrowGuards) := positive_jet (vertical_bound hc inside q) (h.guards q hq)
  have f := equations c x
  have m := (matches_of_guards f guards).2
  have gap := guards .pureGap (by decide)
  rw [f.pureE,← m.p] at gap
  exact sub_pos.mp gap

theorem cell_signs {i : ℕ} {c : ℝ} (h : NarrowFacts i) (hc : (cellInterval i).Holds c) :
    Pencil.residual c (predictor c-coord width)<0 ∧ 0<Pencil.residual c (predictor c+coord width) := by
  let a := predictor c-coord width
  let b := predictor c+coord width
  have pa : a ∈ window pad c := ⟨by dsimp [a]; linarith [padding],by dsimp [a]; linarith [width_pos,padding]⟩
  have pb : b ∈ window pad c := ⟨by dsimp [b]; linarith [width_pos,padding],by dsimp [b]; linarith [padding]⟩
  have lo : Pencil.residual c a<0 := by
    rw [(padded h hc pa).2]
    have v := negative (edge_mem hc (off := -width) (by decide) h.along h.leftGood) h.leftSign
    simpa only [edgeFn,coord_neg,sub_eq_add_neg,a] using v
  have hi : 0<Pencil.residual c b := by
    rw [(padded h hc pb).2]
    exact Span.positive (edge_mem hc (off := width) (by decide) h.along h.rightGood) h.rightSign
  exact ⟨lo,hi⟩

theorem cell_unique {i : ℕ} {c : ℝ} (h : NarrowFacts i) (hc : (cellInterval i).Holds c) :
    ∃! x, x ∈ window width c ∧ Pencil.residual c x=0 := by
  let a := predictor c-coord width
  let b := predictor c+coord width
  have ab : a≤b := by dsimp [a,b]; linarith [width_pos]
  obtain ⟨lo,hi⟩ := cell_signs h hc
  have pos (z : ℝ) (hz : z ∈ Set.Icc a b) : 0<deriv (Pencil.residual c) z :=
    lt_trans (by norm_num : (0:ℝ)<13/5) (cell_derivative h hc hz).2
  have cont : ContinuousOn (Pencil.residual c) (Set.Icc a b) := fun z hz =>
    (differentiableAt_of_deriv_ne_zero (pos z hz).ne').continuousAt.continuousWithinAt
  have mono := strictMonoOn_of_deriv_pos (convex_Icc a b) cont (fun z hz => pos z (interior_subset hz))
  obtain ⟨z,hz,zero⟩ := intermediate_value_Icc ab cont (show (0:ℝ) ∈ Set.Icc _ _ from ⟨lo.le,hi.le⟩)
  exact ⟨z,⟨hz,zero⟩,fun u hu => mono.injOn hu.1 hz (hu.2.trans zero.symm)⟩

private theorem cover (n : ℕ) (c : ℝ) (l : coord (cellStart 0)≤c)
    (u : c≤coord (cellStart (n+1))) : ∃ i ≤ n, (cellInterval i).Holds c := by
  induction n with
  | zero => exact ⟨0,le_rfl,inSegment.mpr ⟨l,u⟩⟩
  | succ n ih =>
    by_cases h : c≤coord (cellStart (n+1))
    · obtain ⟨i,hi,hm⟩ := ih h
      exact ⟨i,Nat.le_succ_of_le hi,hm⟩
    · exact ⟨n+1,le_rfl,inSegment.mpr ⟨(lt_of_not_ge h).le,u⟩⟩

theorem narrow_of_checks (cert : ∀ i < 625, narrowCheck i=true) {c : ℝ}
    (hc : c ∈ Set.Icc ((49:ℝ)/100) (51/100)) :
    (∀ x ∈ window width c, Octic.Observation.PencilDomain c x ∧ Pencil.p c x<1/2 ∧
      13/5<deriv (Pencil.residual c) x) ∧
    (Pencil.residual c (predictor c-coord width)<0 ∧ 0<Pencil.residual c (predictor c+coord width)) ∧
    ∃! x, x ∈ window width c ∧ Pencil.residual c x=0 := by
  obtain ⟨i,hi,hm⟩ := cover 624 c (by convert hc.1 using 1 <;> norm_num [coord,scale,grid,cellStart])
    (by convert hc.2 using 1 <;> norm_num [coord,scale,grid,cellStart])
  have h := facts_of_check (cert i (by omega))
  exact ⟨fun _ hx => ⟨(cell_derivative h hm hx).1,cell_positive_pole h hm hx,(cell_derivative h hm hx).2⟩,
    cell_signs h hm,cell_unique h hm⟩

end
end ChemProofs.CPERecovery.Cert
