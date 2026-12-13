module

public import ChemProofs.CPEOcticGlobalGraph
public import ChemProofs.CPEOwnPencilProjection

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
open Collision Octic.Observation
open scoped Topology ContDiff
noncomputable section

attribute [local irreducible] evaluate

private theorem translate_offset (q : Quantity) (c x : ℝ) :
    continuation q c (x-wideGuide c)=atReal c x q :=
  congrArg (fun t => atReal c t q) (show wideGuide c+(x-wideGuide c)=x by ring)

def LeftLocation (l : ℝ) := l ∈ Set.Ioo (coord leftSpan.lo) (coord leftSpan.hi)

private theorem left_box {l : ℝ} (hl : LeftLocation l) :
    l ∈ parameterInterval ∧ l-wideGuide l ∈ offsetInterval := by
  obtain ⟨lo,hi⟩ := hl
  norm_num [coord,leftSpan,scale,grid] at lo hi
  constructor <;> constructor <;> norm_num [coord,wideGuide,wideC,wideE,guideBase,guideSlope,scale,grid] <;> linarith

private theorem right_box {r x : ℝ} (hr : r ∈ Set.Ioo Own.endCLo Own.endCHi) (hx : x ∈ Set.Ioo Own.endXLo Own.endXHi) :
    r ∈ parameterInterval ∧ x-wideGuide r ∈ offsetInterval ∧ x<r := by
  obtain ⟨a,b⟩ := hr
  obtain ⟨u,v⟩ := hx
  norm_num [Own.endCLo,Own.endCHi,Own.endXLo,Own.endXHi] at a b u v
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> norm_num [coord,wideGuide,wideC,wideE,guideBase,guideSlope,scale,grid] <;> linarith

structure Endpoints (b : GlobalEnclosure) (l r xr : ℝ) : Prop where
  left : LeftLocation l
  right : r ∈ Set.Ioo Own.endCLo Own.endCHi
  lastX : xr ∈ Set.Ioo Own.endXLo Own.endXHi
  start : b.X l=l
  finish : b.X r=xr
  diagonal : onDiagonal l=0
  leftCollision : atReal l l .m=atReal l l .t
  gLeft : b.observed .g l ∈ Set.Ioo (29036/100000:ℝ) (29038/100000)
  yLeft : b.observed .y l ∈ Set.Ioo (68785/100000:ℝ) (68787/100000)
  cubic : Own.endCubic xr=0
  level : Own.S xr r=Own.endM xr
  gaps : b.observed .mn r=0 ∧ b.observed .pq r=0
  exponents : b.observed .g r=xr ∧ b.observed .y r=r

namespace GlobalEnclosure
private theorem parameters_ordered {b : GlobalEnclosure} {l r xr : ℝ} (ends : Endpoints b l r xr) :
    l<r := by
  have high := ends.left.2
  have low := ends.right.1
  norm_num [leftSpan,coord,scale,grid,Own.endCLo] at high low
  linarith

private theorem parameters_inside {b : GlobalEnclosure} {l r xr c : ℝ} (ends : Endpoints b l r xr)
    (hc : c ∈ Set.Icc l r) : c ∈ parameterInterval :=
  ⟨(left_box ends.left).1.1.trans hc.1,hc.2.trans (right_box ends.right ends.lastX).1.2⟩

private theorem image_inside {b : GlobalEnclosure} {l r xr c : ℝ} (ends : Endpoints b l r xr)
    (hc : c ∈ Set.Ioo l r) : b.X c ∈ Set.Ioo xr l := by
  have cin := parameters_inside ends ⟨hc.1.le,hc.2.le⟩
  have lt := b.x_decreases (left_box ends.left).1 cin hc.1
  have rt := b.x_decreases cin (right_box ends.right ends.lastX).1 hc.2
  exact ⟨ends.finish ▸ rt,ends.start ▸ lt⟩

private theorem parameter_interior {b : GlobalEnclosure} {l r xr c : ℝ} (ends : Endpoints b l r xr)
    (hc : c ∈ Set.Ioo l r) : c ∈ interior parameterInterval := by
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.mem_of_superset (isOpen_Ioo.mem_nhds hc)
    (fun v hv => parameters_inside ends ⟨hv.1.le,hv.2.le⟩)

private theorem root_analytic {b : GlobalEnclosure} {l r xr c : ℝ} (ends : Endpoints b l r xr)
    (hc : c ∈ Set.Ioo l r) : AnalyticAt ℝ b.graph.root c := by
  have hi := parameter_interior ends hc
  obtain ⟨ψ,_,analytic,_,agree⟩ := b.graph.analytic_extension (interior_subset hi)
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hi)] at agree
  exact analytic.congr agree.symm

theorem graph_analytic {b : GlobalEnclosure} {l r xr c : ℝ} (ends : Endpoints b l r xr)
    (hc : c ∈ Set.Ioo l r) : AnalyticAt ℝ b.X c := by
  have guide : AnalyticAt ℝ wideGuide c := by
    apply ContDiffAt.analyticAt
    unfold wideGuide; fun_prop
  exact guide.add (root_analytic ends hc)

/-- Both lower-pole exponents are analytic along the certified open branch. -/
theorem observed_exponents_analytic {b : GlobalEnclosure} {l r xr c : ℝ}
    (ends : Endpoints b l r xr) (hc : c ∈ Set.Ioo l r) :
    AnalyticAt ℝ (b.observed .g) c ∧ AnalyticAt ℝ (b.observed .y) c := by
  have pair : ContDiffAt ℝ ω (fun t : ℝ => (t,b.graph.root t)) c :=
    contDiffAt_id.prodMk (root_analytic ends hc).contDiffAt
  have facts := b.at_root (interior_subset (parameter_interior ends hc))
  have observedAt (key : Quantity) (hk : key ∈ shapeKeys) : AnalyticAt ℝ (b.observed key) c := by
    let observable : ℝ × ℝ → ℝ := fun z => continuation key z.1 z.2
    let coords : ℝ → ℝ × ℝ := fun t => (t,b.graph.root t)
    have outer : ContDiffAt ℝ ω observable (coords c) := facts.smooth key hk
    change AnalyticAt ℝ (observable ∘ coords) c
    exact (ContDiffAt.comp (g := observable) (f := coords) c outer pair).analyticAt
  exact ⟨observedAt .g (by decide), observedAt .y (by decide)⟩

/-- The value off the image is immaterial; on the image this is the unique physical preimage. -/
def inverseX (b : GlobalEnclosure) (l r α : ℝ) : ℝ := by
  classical
  exact if h : ∃ t ∈ Set.Ioo l r, b.X t = α then h.choose else l

theorem inverseX_apply {b : GlobalEnclosure} {l r xr c : ℝ} (ends : Endpoints b l r xr)
    (hc : c ∈ Set.Ioo l r) : b.inverseX l r (b.X c) = c := by
  classical
  have h : ∃ t ∈ Set.Ioo l r, b.X t = b.X c := ⟨c,hc,rfl⟩
  rw [inverseX, dite_eq_left h]
  exact b.x_decreases.injOn (interior_subset (parameter_interior ends h.choose_spec.1))
    (interior_subset (parameter_interior ends hc)) h.choose_spec.2

/-- At every point of the second projected arc, both the inverse coordinate and
    the lower-pole exponent expressed in that coordinate are real analytic. -/
theorem inverse_projection_analytic {b : GlobalEnclosure} {l r xr c : ℝ}
    (ends : Endpoints b l r xr) (hc : c ∈ Set.Ioo l r) :
    AnalyticAt ℝ (b.inverseX l r) (b.X c) ∧
    AnalyticAt ℝ (fun α => b.observed .y (b.inverseX l r α)) (b.X c) := by
  have hi := parameter_interior ends hc
  have facts := b.at_root (interior_subset hi)
  have slope : deriv (b.observed .x) c *
      RegularSections.verticalDeriv (continuation .residual) c (b.graph.root c) =
      tangent .x c (b.graph.root c) :=
    b.graph.observable_slope hi (facts.smooth .x (by decide))
  have neg : tangent .x c (b.graph.root c) < 0 := facts.tangents .x false (by decide)
  rw [← slope] at neg
  have de : deriv (b.observed .x) c < 0 := neg_of_mul_neg_left neg facts.transverse.le
  rw [show b.observed .x = b.X from funext b.observed_x] at de
  have ax := graph_analytic ends hc
  have second : ContDiffAt ℝ ω (b.X ∘ (Prod.snd : ℝ × ℝ → ℝ)) (b.X c,c) :=
    ContDiffAt.comp (g := b.X) (f := Prod.snd) _ ax.contDiffAt contDiffAt_snd
  have smooth : ContDiffAt ℝ ω (fun z : ℝ × ℝ => b.X z.2 - z.1) (b.X c,c) :=
    second.sub contDiffAt_fst
  have regular : deriv (fun t => b.X t - b.X c) c ≠ 0 := by
    simpa only [deriv_sub_const] using de.ne
  obtain ⟨ψ,hψ,analytic,zero⟩ := analytic_zero
    (f := fun z : ℝ × ℝ => b.X z.2 - z.1) (c := b.X c) (x := c) smooth (sub_self _) regular
  have center : ψ (b.X c) ∈ Set.Ioo l r := by
    simpa only [hψ] using hc
  have stays : ∀ᶠ α in 𝓝 (b.X c), ψ α ∈ Set.Ioo l r :=
    analytic.continuousAt (isOpen_Ioo.mem_nhds center)
  have agree : ψ =ᶠ[𝓝 (b.X c)] b.inverseX l r := by
    filter_upwards [stays,zero] with α inside eqn
    have hx : b.X (ψ α) = α := sub_eq_zero.mp eqn
    exact (inverseX_apply ends inside).symm.trans (congrArg (b.inverseX l r) hx)
  have inv := analytic.congr agree
  refine ⟨inv,?_⟩
  have along : AnalyticAt ℝ (b.observed .y) (b.inverseX l r (b.X c)) := by
    rw [inverseX_apply ends hc]
    exact (observed_exponents_analytic ends hc).2
  exact AnalyticAt.comp (g := b.observed .y) (f := b.inverseX l r) along inv

theorem endpoints (b : GlobalEnclosure) : ∃ l r xr, Endpoints b l r xr := by
  obtain ⟨l,⟨hl,dia⟩,_⟩ := left_section.1
  have lb := left_box hl
  have lc : continuation .residual l (l-wideGuide l)=0 :=
    (translate_offset .residual l l).trans (show atReal l l .residual=0 from dia)
  have leq := b.graph.eq_root lb.1 lb.2 lc
  have start : b.X l=l := by unfold X; linarith only [leq]
  obtain ⟨xr,hxr,cub,_,r,hr,level,_⟩ := Own.isolated_right_pair
  have rb := right_box hr hxr
  obtain ⟨nm,pq,gx,yc,zero⟩ := Own.right_degeneracy hxr hr cub level
  have m := b.graph_matches rb.1 rb.2.1 rb.2.2.ne
  have rc : continuation .residual r (xr-wideGuide r)=0 :=
    (translate_offset .residual r xr).trans (m.residual.symm.trans zero)
  have req := b.graph.eq_root rb.1 rb.2.1 rc
  have finish : b.X r=xr := by unfold X; linarith only [req]
  have atLeft (q : Quantity) : b.observed q l=atReal l l q := by
    change atReal l (b.X l) q=_; rw [start]
  have atRight (q : Quantity) : b.observed q r=atReal r xr q := by
    change atReal r (b.X r) q=_; rw [finish]
  have gt := left_section.2 l ⟨hl.1.le,hl.2.le⟩
  have f := equations r xr
  refine ⟨l,r,xr,⟨hl,hr,hxr,start,finish,dia,?_,(atLeft .g).symm ▸ gt.1,(atLeft .y).symm ▸ gt.2,cub,level,?_,?_⟩⟩
  · rw [(equations l l).mE,(equations l l).tE]
  · rw [atRight,atRight,f.mnE,f.pqE,← m.n,← m.m,← m.p,← m.q,nm,pq]
    exact ⟨sub_self _,sub_self _⟩
  · exact ⟨(atRight .g).trans (m.g.symm.trans gx),(atRight .y).trans (m.y.symm.trans yc)⟩

theorem physical_iff {b : GlobalEnclosure} {l r xr : ℝ} (ends : Endpoints b l r xr) (c x : ℝ) :
    (PencilDomain c x ∧ Pencil.residual c x=0) ↔ c ∈ Set.Ioo l r ∧ x=b.X c := by
  have lmem := (left_box ends.left).1
  have rmem := (right_box ends.right ends.lastX).1
  have mdec : StrictAntiOn (b.observed .mn) parameterInterval :=
    b.observe_direction (sign := false) (by decide) (by decide)
  have pdec : StrictAntiOn (b.observed .pq) parameterInterval :=
    b.observe_direction (sign := false) (by decide) (by decide)
  constructor
  · rintro ⟨d,zero⟩
    obtain ⟨hc,xe⟩ := b.physical_on_graph d zero
    have xc := (Own.physical_box d zero).order
    have ltc : l<c := by
      by_contra! cl
      have v := b.x_decreases.antitoneOn hc lmem cl
      rw [ends.start] at v
      linarith only [xc,xe,cl,v]
    have ctr : c<r := by
      by_contra! rc
      have v := mdec.antitoneOn rmem hc rc
      have pos := (physical_values d zero).guards .mn (by decide)
      rw [xe] at pos
      change 0<b.observed .mn c at pos
      linarith only [v,pos,ends.gaps.1]
    exact ⟨⟨ltc,ctr⟩,xe⟩
  · rintro ⟨⟨lc,cr⟩,rfl⟩
    have hc : c ∈ parameterInterval := ⟨lmem.1.trans lc.le,cr.le.trans rmem.2⟩
    have xc := b.x_decreases lmem hc lc
    rw [ends.start] at xc
    exact b.physical_segment hc (xc.trans lc)
      (ends.gaps.1 ▸ mdec hc rmem cr) (ends.gaps.2 ▸ pdec hc rmem cr)

theorem own_arcs {b : GlobalEnclosure} {l r xr : ℝ} (ends : Endpoints b l r xr) (α β : ℝ) :
    (∃ h₁ h₂, Own.Conductances α β h₁ h₂) ↔
      ∃ c ∈ Set.Ioo l r, (α=c ∧ β=b.observed .g c) ∨ (α=b.X c ∧ β=b.observed .y c) := by
  rw [Own.exponents_iff_pencil]
  constructor
  · rintro ⟨c,x,d,z,which⟩
    obtain ⟨interval,rfl⟩ := (physical_iff ends c x).mp ⟨d,z⟩
    have mbox := b.outer d z
    have m := b.graph_matches (inSegment.mp mbox.1) (inSegment.mp mbox.2) (Own.physical_box d z).order.ne
    exact ⟨c,interval,which.imp (fun h => ⟨h.1,h.2.trans m.g⟩) (fun h => ⟨h.1,h.2.trans m.y⟩)⟩
  · rintro ⟨c,interval,which⟩
    obtain ⟨d,z⟩ := (physical_iff ends c (b.X c)).mpr ⟨interval,rfl⟩
    have box := b.outer d z
    have m := b.graph_matches (inSegment.mp box.1) (inSegment.mp box.2) (Own.physical_box d z).order.ne
    exact ⟨c,b.X c,d,z,which.imp (fun h => ⟨h.1,h.2.trans m.g.symm⟩) (fun h => ⟨h.1,h.2.trans m.y.symm⟩)⟩

theorem alpha_range {b : GlobalEnclosure} {l r xr : ℝ} (ends : Endpoints b l r xr) (α : ℝ) :
    (∃ β h₁ h₂, Own.Conductances α β h₁ h₂) ↔ α ∈ Set.Ioo xr l ∨ α ∈ Set.Ioo l r := by
  constructor
  · rintro ⟨β,h⟩
    obtain ⟨c,hc,first|second⟩ := (own_arcs ends α β).mp h
    · exact Or.inr (first.1.symm ▸ hc)
    · exact Or.inl (second.1.symm ▸ image_inside ends hc)
  · rintro (small|large)
    · have cx : ContinuousOn b.X parameterInterval := by
        have eqn : b.observed .x=b.X := funext b.observed_x
        rw [← eqn]; exact b.observe_continuous (by decide)
      have img := intermediate_value_Ioo' (parameters_ordered ends).le (cx.mono (fun _ h => parameters_inside ends h))
      obtain ⟨c,hc,eqn⟩ := img (show α ∈ Set.Ioo (b.X r) (b.X l) by rwa [ends.start,ends.finish])
      exact ⟨_,(own_arcs ends α _).mpr ⟨c,hc,Or.inr ⟨eqn.symm,rfl⟩⟩⟩
    · exact ⟨_,(own_arcs ends α _).mpr ⟨α,large,Or.inl ⟨rfl,rfl⟩⟩⟩

theorem beta_unique {b : GlobalEnclosure} {l r xr α β γ : ℝ} (ends : Endpoints b l r xr)
    (h : ∃ u v, Own.Conductances α β u v) (k : ∃ u v, Own.Conductances α γ u v) : β=γ := by
  obtain ⟨c,hc,A|A⟩ := (own_arcs ends α β).mp h <;> obtain ⟨t,ht,B|B⟩ := (own_arcs ends α γ).mp k
  · exact A.2.trans ((congrArg (b.observed .g) (A.1.symm.trans B.1)).trans B.2.symm)
  · exact False.elim (by linarith only [hc.1,(image_inside ends ht).2,A.1,B.1])
  · exact False.elim (by linarith only [ht.1,(image_inside ends hc).2,A.1,B.1])
  · have ct := b.x_decreases.injOn (parameters_inside ends ⟨hc.1.le,hc.2.le⟩)
        (parameters_inside ends ⟨ht.1.le,ht.2.le⟩) (A.1.symm.trans B.1)
    exact A.2.trans ((congrArg (b.observed .y) ct).trans B.2.symm)

theorem unique_components {b : GlobalEnclosure} {l r xr : ℝ} (ends : Endpoints b l r xr) (α : ℝ) :
    (∃! p : ℝ × ℝ × ℝ, Own.Conductances α p.1 p.2.1 p.2.2) ↔ α ∈ Set.Ioo xr l ∨ α ∈ Set.Ioo l r := by
  constructor
  · rintro ⟨p,h,_⟩; exact (alpha_range ends α).mp ⟨_,_,_,h⟩
  · intro range
    obtain ⟨β,u,v,h⟩ := (alpha_range ends α).mpr range
    refine ⟨(β,u,v),h,?_⟩
    rintro ⟨γ,a,d⟩ k
    change Own.Conductances α γ a d at k
    have eqn := beta_unique ends ⟨a,d,k⟩ ⟨u,v,h⟩
    subst γ
    obtain ⟨aa,dd⟩ := Own.conductances_unique k h
    simp only [aa,dd]

theorem exponents_increase {b : GlobalEnclosure} {l r xr α β α' β' : ℝ} (ends : Endpoints b l r xr)
    (h : ∃ a d, Own.Conductances α β a d) (k : ∃ a d, Own.Conductances α' β' a d)
    (order : α<α') (sameArc : (l<α ∧ l<α') ∨ (α<l ∧ α'<l)) : β<β' := by
  have rise : StrictMonoOn (b.observed .g) parameterInterval :=
    b.observe_direction (sign := true) (by decide) (by decide)
  have fall : StrictAntiOn (b.observed .y) parameterInterval :=
    b.observe_direction (sign := false) (by decide) (by decide)
  obtain ⟨c,hc,A|A⟩ := (own_arcs ends α β).mp h <;> obtain ⟨t,ht,B|B⟩ := (own_arcs ends α' β').mp k
  · rw [A.2,B.2]
    exact rise (parameters_inside ends ⟨hc.1.le,hc.2.le⟩) (parameters_inside ends ⟨ht.1.le,ht.2.le⟩)
      (by linarith only [order,A.1,B.1])
  · rcases sameArc with both|both <;> linarith only [A.1,B.1,hc.1,(image_inside ends ht).2,both.1,both.2]
  · rcases sameArc with both|both <;> linarith only [A.1,B.1,(image_inside ends hc).2,ht.1,both.1,both.2]
  · have cin := parameters_inside ends ⟨hc.1.le,hc.2.le⟩
    have tin := parameters_inside ends ⟨ht.1.le,ht.2.le⟩
    have tc : t<c := by
      by_contra! ct
      linarith only [b.x_decreases.antitoneOn cin tin ct,A.1,B.1,order]
    rw [A.2,B.2]; exact fall tin cin tc

/-- Separate tests on the full strip graph. Each strict inequality fails
at its own endpoint, even before all physical tests are combined. -/
theorem endpoint_sign_tests {b : GlobalEnclosure} {l r xr c : ℝ}
    (h : Endpoints b l r xr) (hc : c ∈ parameterInterval) :
    (b.X c<c ↔ l<c) ∧ (0<b.observed .mn c ↔ c<r) ∧
    (0<b.observed .pq c ↔ c<r) := by
  have hl := (left_box h.left).1
  have hr := (right_box h.right h.lastX).1
  have criterion {f : ℝ → ℝ} (dec : StrictAntiOn f parameterInterval) (zero : f r=0) :
      0<f c ↔ c<r := by
    constructor
    · intro pos
      by_contra! le
      have v := dec.antitoneOn hr hc le
      rw [zero] at v
      exact (not_lt_of_ge v) pos
    · intro lt
      have v := dec hc hr lt
      rwa [zero] at v
  have mn : StrictAntiOn (b.observed .mn) parameterInterval :=
    b.observe_direction (sign := false) (by decide) (by decide)
  have pq : StrictAntiOn (b.observed .pq) parameterInterval :=
    b.observe_direction (sign := false) (by decide) (by decide)
  refine ⟨?_,criterion mn h.gaps.1,criterion pq h.gaps.2⟩
  constructor
  · intro test
    by_contra! cl
    have v := b.x_decreases.antitoneOn hc hl cl
    rw [h.start] at v
    exact (not_lt_of_ge (cl.trans v)) test
  · intro lt
    have v := b.x_decreases hl hc lt
    rw [h.start] at v
    exact v.trans lt

end GlobalEnclosure
end
end ChemProofs.CPERecovery.Cert
