module

public import ChemProofs.CPEMeasuredPoles
public import ChemProofs.CPEOcticDistribution
import Mathlib.Tactic.LinearCombination

/-! Result 2 is about existence of *physical* ambiguous realizations at specified
    exponents and normalized conductances. Neither a factorization nor a second
    ordering is an input to the feasibility predicate below. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Signal Octic.Observation Collision Cert
noncomputable section
variable (s : Step)

def Admits (d α β h₁ h₂ : ℝ) : Prop :=
  ∃ (I J : Network) (N Q : Polynomial ℝ),
    I.d = d ∧ I.first.cpe.a = α ∧ I.second.cpe.a = β ∧
    (I.A s).h = h₁ ∧ (I.B s).h = h₂ ∧ I.Labelled s ∧
    FitsTrace 8 N Q (I.output s pulse) ∧
    I.output s pulse = J.output s pulse ∧ ¬ I.Equivalent J

private theorem pole_of_shift {a t : ℝ} {A : Branch} (ha : 0<a ∧ a<1)
    (ht : 0<t) (e : A.a = a) (k : A.h = Own.shift a t) :
    A.val (Own.positive a t) = 0 := by
  have g := (Own.roots ha ht).2.2.1
  have idA : A = mkBranch a (Own.positive a t) t (Own.extra a t) A.b ha.1 ha.2 := by
    refine Branch.ext e ?_ rfl
    change A.h = a+t+Own.extra a t-Own.positive a t
    rw [k,Own.shift,← g]; ring
  rw [idA,mk_val ha.1 ha.2 (Own.coefficients ha ht)]
  ring

theorem necessary {d α β u v : ℝ} (a : Admits s d α β u v) : Own.Conductances α β u v := by
  obtain ⟨I,J,N,Q,_,rfl,rfl,rfl,rfl,ord,o,same,diff⟩ := a
  have pos := I.visible_three s o ord
  obtain ⟨P,hp⟩ := ord
  have jo : FitsTrace 8 N Q (J.output s pulse) := same ▸ o
  obtain ⟨K,⟨T,ht⟩,eq,partsK,_⟩ := J.sort s jo pos
  have ne := (I.diff_iff s J same).mp diff
  have neq : I.parts s ≠ K.parts s := fun h => ne (h.trans partsK)
  exact Own.from_record (I.physical s P) (K.physical s T) hp ht ((I.record_iff s).mp o)
    ((I.same_iff s K).mp ((I.impulse_iff s K).mp (same.trans eq.symm))) neq

/-- Every accepted test gives physical (R,Q,a) components at every positive
    sampling interval and baseline. Either orientation may carry the input. -/
theorem sufficient {d α β u v : ℝ} (hd : 0 < d) (c : Own.Conductances α β u v) :
    Admits s d α β u v := by
  obtain ⟨t,h,rfl,rfl⟩ := c
  have hq := (Own.roots h.lowRange h.shared).1
  have hp := hq.trans h.poleOrder
  obtain ⟨D,l,dp,db,⟨hl,lq⟩,dl⟩ := Own.pure_below hq
  have wd : 0 < D.b := by rw [db]; norm_num
  obtain ⟨A,V,U,B,N,Q,ha,hv,hu,hb,wa,wv,wu,wb,same,diff,o,which⟩ :=
    Own.to_record h D d (show (0:ℝ)<1 by norm_num) dp wd hl dl
      (lq.trans h.poleOrder).ne' lq.ne'
  obtain ⟨I,di,ia,iv,idp⟩ := realize s hd ha hv dp wa wv wd
  obtain ⟨J,dj,ju,jb,jdp⟩ := realize s hd hu hb dp wu wb wd
  have obs : FitsTrace 8 N Q (I.output s pulse) := by
    rw [record_iff,di,ia,iv,idp]
    exact o
  have eq : I.output s pulse = J.output s pulse := by
    rw [impulse_iff,same_iff,di,dj,ia,iv,idp,ju,jb,jdp]
    exact same
  have ne : I.parts s ≠ J.parts s := by
    unfold parts
    rw [ia,iv,idp,ju,jb,jdp]
    exact diff
  have ordered (K : Network) (kd : K.D s = D)
      (a : (K.A s).a = α) (b : (K.B s).a = β)
      (u : (K.A s).h = Own.shift α t) (v : (K.B s).h = Own.shift β t) : K.Labelled s :=
    ⟨⟨_,_,l,hp,hq,hl,h.poleOrder.ne',(lq.trans h.poleOrder).ne',lq.ne',
      pole_of_shift h.highRange h.shared a u, pole_of_shift h.lowRange h.shared b v,
      by rw [kd]; exact dl⟩,h.poleOrder⟩
  rcases which with left | right
  · have params : (I.A s).a = α ∧ (I.B s).a = β ∧ (I.A s).h = Own.shift α t ∧
        (I.B s).h = Own.shift β t := by rw [ia,iv]; exact left
    obtain ⟨a,b,u,v⟩ := params
    exact ⟨I,J,N,Q,di,a,b,u,v,ordered I idp a b u v,obs,eq,(I.diff_iff s J eq).mpr ne⟩
  · have params : (J.A s).a = α ∧ (J.B s).a = β ∧ (J.A s).h = Own.shift α t ∧
        (J.B s).h = Own.shift β t := by rw [ju,jb]; exact right
    obtain ⟨a,b,u,v⟩ := params
    exact ⟨J,I,N,Q,dj,a,b,u,v,ordered J jdp a b u v,eq ▸ obs,eq.symm,
      (J.diff_iff s I eq.symm).mpr (Ne.symm ne)⟩

theorem admits_iff {d : ℝ} (hd : 0 < d) (α β u v : ℝ) :
    Admits s d α β u v ↔ Own.Conductances α β u v :=
  ⟨necessary s,sufficient s hd⟩

theorem fixed_exponents {d : ℝ} (hd : 0 < d) (α β : ℝ) :
    (∃ u v, Admits s d α β u v) ↔ ∃! t, Own.Pass α β t := by
  constructor
  · rintro ⟨u,v,c⟩
    obtain ⟨t,pass,_,_⟩ := necessary s c
    exact ⟨t,pass,fun _ e => Own.pass_unique e pass⟩
  · rintro ⟨t,pass,_⟩
    exact ⟨_,_,sufficient s hd ⟨t,pass,rfl,rfl⟩⟩

theorem unique_shifts {d α β u v u' v' : ℝ}
    (a : Admits s d α β u v) (b : Admits s d α β u' v') : u = u' ∧ v = v' :=
  Own.conductances_unique (necessary s a) (necessary s b)

/-- Both directions of the physical locus, the excluded endpoints, and the
    uniqueness of the full triple use the actual closed interval certificates. -/
theorem physical_arcs {d : ℝ} (hd : 0 < d) :
    ∃ l r xr, Endpoints certifiedEnclosure l r xr ∧
      (∀ α β : ℝ, (∃ u v, Admits s d α β u v) ↔ ∃ c ∈ Set.Ioo l r,
        (α=c ∧ β=certifiedEnclosure.observed .g c) ∨
        (α=certifiedEnclosure.X c ∧ β=certifiedEnclosure.observed .y c)) ∧
      (∀ α : ℝ, (∃! p : ℝ × ℝ × ℝ, Admits s d α p.1 p.2.1 p.2.2) ↔
        α ∈ Set.Ioo xr l ∨ α ∈ Set.Ioo l r) ∧
      (∀ α : ℝ, (∃ β u v, Admits s d α β u v) ↔ α ∈ Set.Ioo xr l ∨ α ∈ Set.Ioo l r) := by
  obtain ⟨l,r,xr,e,_,_,arcs,unique,proj⟩ := physical_distribution
  refine ⟨l,r,xr,e,?_⟩
  simp only [admits_iff s hd]
  exact ⟨arcs,unique,proj⟩

theorem half_order_attained {d : ℝ} (hd : 0 < d) :
    ∃ β u v, Admits s d (1/2) β u v := by
  obtain ⟨_,_,_,β,_,u,v,_,_,h,_⟩ := half_order_unique
  exact ⟨β,u,v,sufficient s hd h⟩

end
end ChemProofs.CPERecovery.Model.Network
