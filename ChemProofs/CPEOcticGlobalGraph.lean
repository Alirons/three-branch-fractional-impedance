module

public import ChemProofs.CPEOcticCoverAssembly
public import ChemProofs.CPEImplicitCurve
public import ChemProofs.CPEOcticSectionChecks
public import ChemProofs.CPEOwnRightBoundary

/-! From the interval facts to the actual branch, with both strict endpoints. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision Octic.Observation
open scoped Topology ContDiff
noncomputable section

def parameterInterval : Set ℝ := Set.Icc (coord wideC.lo) (coord wideC.hi)
def offsetInterval : Set ℝ := Set.Icc (coord wideE.lo) (coord wideE.hi)

structure GlobalEnclosure : Prop where
  outer : ∀ {c x}, PencilDomain c x → Pencil.residual c x=0 → WideStrip c x
  facts : ∀ {c e}, c ∈ parameterInterval → e ∈ offsetInterval → StripFacts c e
  edges : ∀ c ∈ parameterInterval,
    continuation .residual c (coord wideE.lo)<0 ∧ 0<continuation .residual c (coord wideE.hi)

namespace GlobalEnclosure

def graph (b : GlobalEnclosure) :
    RegularSections (continuation .residual) parameterInterval (coord wideE.lo) (coord wideE.hi) where
  ordered := by norm_num [coord,wideE,scale,grid]
  edges := b.edges
  analytic c hc e he := (b.facts hc he).smooth .residual (by decide)
  vertical c hc e he := (b.facts hc he).transverse

def observed (b : GlobalEnclosure) (q : Quantity) (c : ℝ) := continuation q c (b.graph.root c)
def X (b : GlobalEnclosure) (c : ℝ) := wideGuide c+b.graph.root c

theorem observed_x (b : GlobalEnclosure) (c : ℝ) : b.observed .x c=b.X c :=
  (equations c (b.X c)).xv

theorem at_root (b : GlobalEnclosure) {c : ℝ} (hc : c ∈ parameterInterval) : StripFacts c (b.graph.root c) :=
  b.facts hc ⟨(b.graph.root_spec hc).1.1.le,(b.graph.root_spec hc).1.2.le⟩

theorem observe_continuous (b : GlobalEnclosure) {q : Quantity} (k : q ∈ shapeKeys) :
    ContinuousOn (b.observed q) parameterInterval :=
  b.graph.observable_continuous (fun _ hc => (b.at_root hc).smooth q k)

theorem observe_direction (b : GlobalEnclosure) {q : Quantity} {sign : Bool}
    (k : q ∈ shapeKeys) (test : (q,sign) ∈ stripDirections) :
    if sign then StrictMonoOn (b.observed q) parameterInterval else StrictAntiOn (b.observed q) parameterInterval := by
  have slope (c : ℝ) (hc : c ∈ interior parameterInterval) :
      deriv (b.observed q) c * RegularSections.verticalDeriv (continuation .residual) c (b.graph.root c) =
        tangent q c (b.graph.root c) :=
    b.graph.observable_slope hc ((b.at_root (interior_subset hc)).smooth q k)
  cases sign with
  | false =>
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (b.observe_continuous k)
    intro c hc
    have f := b.at_root (interior_subset hc)
    have neg : tangent q c (b.graph.root c)<0 := f.tangents q false test
    rw [← slope c hc] at neg
    exact neg_of_mul_neg_left neg f.transverse.le
  | true =>
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (b.observe_continuous k)
    intro c hc
    have f := b.at_root (interior_subset hc)
    have pos : 0<tangent q c (b.graph.root c) := f.tangents q true test
    rw [← slope c hc] at pos
    exact pos_of_mul_pos_left pos f.transverse.le

theorem x_decreases (b : GlobalEnclosure) : StrictAntiOn b.X parameterInterval := by
  have h : StrictAntiOn (b.observed .x) parameterInterval := b.observe_direction (sign := false) (by decide) (by decide)
  intro c hc t ht ct
  simpa only [b.observed_x] using h hc ht ct

theorem physical_on_graph (b : GlobalEnclosure) {c x : ℝ} (d : PencilDomain c x) (zero : Pencil.residual c x=0) :
    c ∈ parameterInterval ∧ x=b.X c := by
  obtain ⟨cs,xs⟩ := b.outer d zero
  have bounds := physical_values d zero
  have ext : continuation .residual c (x-wideGuide c)=0 := by
    unfold continuation; rw [show wideGuide c+(x-wideGuide c)=x by ring]; exact bounds.zero
  have eqn := b.graph.eq_root (inSegment.mp cs) (inSegment.mp xs) ext
  exact ⟨inSegment.mp cs,by unfold X; linarith only [eqn]⟩

theorem graph_matches (b : GlobalEnclosure) {c x : ℝ} (hc : c ∈ parameterInterval)
    (he : x-wideGuide c ∈ offsetInterval) (ne : x≠c) : Matches c x (atReal c x) := by
  have f := equations c x
  have pos (q : Quantity) (hq : q ∈ stripPositive) : 0<atReal c x q := by
    have p := (b.facts hc he).positive q hq
    simpa only [continuation,show wideGuide c+(x-wideGuide c)=x by ring] using p
  have cc : 0<c ∧ c<1 := ⟨f.cv ▸ pos .c (by decide),by have h := pos .cBar (by decide); rw [f.cb] at h; linarith⟩
  have xx : 0<x ∧ x<1 := ⟨f.xv ▸ pos .x (by decide),by have h := pos .xBar (by decide); rw [f.xb] at h; linarith⟩
  exact pencil_matches f cc xx ne (pos .j (by decide)) (pos .mass (by decide)) (pos .n (by decide))
    (pos .total (by decide)) (fun _ _ => ⟨pos .disc (by decide),pos .ellR (by decide)⟩)

theorem physical_segment (b : GlobalEnclosure) {c : ℝ} (hc : c ∈ parameterInterval) (xc : b.X c<c)
    (mn : 0<b.observed .mn c) (pq : 0<b.observed .pq c) : PencilDomain c (b.X c) ∧ Pencil.residual c (b.X c)=0 := by
  let x := b.X c
  let z := atReal c x
  have E : x-wideGuide c ∈ offsetInterval := by
    have v := (b.graph.root_spec hc).1
    change wideGuide c+b.graph.root c-wideGuide c ∈ offsetInterval
    rw [add_sub_cancel_left]
    exact ⟨v.1.le,v.2.le⟩
  have h := b.graph_matches hc E xc.ne
  have f := equations c x
  have pos (q : Quantity) (m : q ∈ stripPositive) : 0<z q := (b.at_root hc).positive q m
  have cc : 0<c ∧ c<1 := ⟨f.cv ▸ pos .c (by decide),by have v := pos .cBar (by decide); change 0<atReal c x .cBar at v; rw [f.cb] at v; linarith⟩
  have xx : 0<x ∧ x<1 := ⟨f.xv ▸ pos .x (by decide),by have v := pos .xBar (by decide); change 0<atReal c x .xBar at v; rw [f.xb] at v; linarith⟩
  have dn : Pencil.delta c x<0 := by rw [divided_difference f]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr xc) (pos .j (by decide))) (by norm_num)
  have kp : 0<Pencil.K c x := h.mass.symm ▸ pos .mass (by decide)
  refine ⟨⟨cc,xx,dn,kp,h.disc.symm ▸ pos .disc (by decide),h.coeff.symm ▸ pos .coeff (by decide),h.t.symm ▸ pos .t (by decide),
    ?_,?_,?_,?_,?_,?_⟩,h.residual.trans (b.graph.root_spec hc).2⟩
  · exact div_lt_div_of_pos_right (sub_neg.mp dn) kp
  · rw [h.m,h.n,← sub_pos,← f.mnE]; exact mn
  · rw [h.q,h.p]; exact ⟨pos .q (by decide),sub_pos.mp (f.pqE ▸ pq)⟩
  · rw [h.g]; exact ⟨pos .g (by decide),sub_pos.mp (f.gBarE ▸ pos .gBar (by decide))⟩
  · rw [h.y]; exact ⟨pos .y (by decide),sub_pos.mp (f.yBarE ▸ pos .yBar (by decide))⟩
  · rw [h.n,h.m,h.p,h.q,h.t,h.g,h.y,← f.aE,← f.vE,← f.uE,← f.bE]
    exact ⟨pos .shiftA (by decide),pos .shiftV (by decide),pos .shiftU (by decide),pos .shiftB (by decide)⟩

end GlobalEnclosure
end
end ChemProofs.CPERecovery.Cert
