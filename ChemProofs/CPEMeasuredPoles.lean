module

public import ChemProofs.CPETraceRecovery
public import ChemProofs.CPEOwnRealization
import Mathlib.Tactic.Ring

/-! The three *observed* positive poles, without a proposed assignment to
    branches. Sorting the two resistive components loses no realizations. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Polynomial Signal Octic.Observation
open scoped Polynomial
noncomputable section
variable (s : Step) (I J : Network)

def Three (Q : ℝ[X]) : Prop :=
  ∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    Q.eval p = 0 ∧ Q.eval q = 0 ∧ Q.eval r = 0

def Labelled : Prop :=
  ∃ P : TwoRate.PositivePoles (I.A s) (I.B s) (I.D s), P.q < P.p

def physical (P : TwoRate.PositivePoles (I.A s) (I.B s) (I.D s)) :
    Global.Physical (I.A s) (I.B s) (I.D s) :=
  ⟨P,I.first.shift_pos s,I.second.shift_pos s,rfl,I.first.cpe.weight_pos s,
    I.second.cpe.weight_pos s,I.pureCPE.weight_pos s⟩

theorem record_iff {N Q : ℝ[X]} :
    FitsTrace 8 N Q (I.output s pulse) ↔ Record I.d (I.A s) (I.B s) (I.D s) N Q := by
  rw [trace_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,(I.cross s h.1).mp h.2.2.2⟩,
    fun h => ⟨h.monic,h.degree,h.reduced,(I.cross s h.monic).mpr h.represents⟩⟩

theorem visible_three {N Q : ℝ[X]} (o : FitsTrace 8 N Q (I.output s pulse))
    (ord : I.Labelled s) : Three Q := by
  obtain ⟨P,_⟩ := ord
  obtain ⟨l,h⟩ := octic_to_quintic (I.physical s P) ((I.record_iff s).mp o)
  refine ⟨P.p,P.q,P.r,P.hp,P.hq,P.hr,P.pq,P.pr,P.qr,?_⟩
  rw [h.denominator]
  change _ ∧ _ ∧ ((I.D s).P * l.quintic).eval P.r = 0
  simp [Layout.quintic,Global.lin,physical,Branch.eval_P,P.zd]

/-- A reduced fraction divides the product presentation. Three different
    positive roots force three different branch roots, regardless of degree. -/
theorem cover_three {N Q : ℝ[X]} {k : ℕ} (o : FitsTrace k N Q (I.output s pulse))
    (pos : Three Q) : Nonempty (TwoRate.PositivePoles (I.A s) (I.B s) (I.D s)) := by
  have h := (I.trace_iff s).mp o
  have rep := (I.cross s h.1).mp h.2.2.2
  obtain ⟨m,hm⟩ := h.2.2.1.symm.dvd_of_dvd_mul_left
    (show Q ∣ N * I.bottom s from ⟨I.top s,rep.symm.trans (mul_comm _ _)⟩)
  obtain ⟨a,ha,za⟩ := TwoRate.positive_root (I.A s) (I.first.shift_pos s).le
  obtain ⟨b,hb,zb⟩ := TwoRate.positive_root (I.B s) (I.second.shift_pos s).le
  obtain ⟨c,hc,zc⟩ := TwoRate.positive_root (I.D s) (le_refl 0)
  have covers (x : ℝ) (hx : 0 < x) (z : Q.eval x = 0) : x=a ∨ x=b ∨ x=c := by
    have e : (I.bottom s).eval x = 0 := by rw [hm,eval_mul,z,zero_mul]
    simp only [bottom,den,eval_mul,Branch.eval_P,mul_eq_zero] at e
    exact e.imp ((I.A s).positive_unique hx ha · za)
      (Or.imp ((I.B s).positive_unique hx hb · zb) ((I.D s).positive_unique hx hc · zc))
  obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr,zp,zq,zr⟩ := pos
  have pa := covers p hp zp
  have qa := covers q hq zq
  have ra := covers r hr zr
  have ne : a ≠ b ∧ a ≠ c ∧ b ≠ c := by grind
  exact ⟨⟨a,b,c,ha,hb,hc,ne.1,ne.2.1,ne.2.2,za,zb,zc⟩⟩

theorem distinct_of_three {N Q : ℝ[X]} {k : ℕ} (o : FitsTrace k N Q (I.output s pulse))
    (pos : Three Q) : I.Distinct s := by
  obtain ⟨P⟩ := I.cover_three s o pos
  exact (I.distinct_iff s).mpr (I.physical s P).distinct

def swap : Network := ⟨I.d,I.pos,I.second,I.first,I.pureCPE⟩

theorem swap_response : I.output s pulse = I.swap.output s pulse := by
  apply (I.impulse_iff s I.swap).mpr
  rw [transfer,transfer]
  simp only [Global.response,swap,A,B,D]
  rw [add_comm (Global.term (I.first.normal s)) (Global.term (I.second.normal s))]

theorem sort {N Q : ℝ[X]} {k : ℕ} (o : FitsTrace k N Q (I.output s pulse)) (pos : Three Q) :
    ∃ K : Network, K.Labelled s ∧ K.output s pulse = I.output s pulse ∧
      K.parts s = I.parts s ∧ K.d = I.d := by
  obtain ⟨P⟩ := I.cover_three s o pos
  rcases lt_or_gt_of_ne P.pq with low | high
  · refine ⟨I.swap,⟨⟨P.q,P.p,P.r,P.hq,P.hp,P.hr,Ne.symm P.pq,P.qr,P.pr,P.zb,P.za,P.zd⟩,low⟩,
      (I.swap_response s).symm,?_,rfl⟩
    simp only [parts,swap,bag,A,B,D]
    ac_rfl
  · exact ⟨I,⟨P,high⟩,rfl,rfl,rfl⟩

theorem diff_iff (same : I.output s pulse = J.output s pulse) :
    ¬ I.Equivalent J ↔ I.parts s ≠ J.parts s := by
  have de := (baseline ((I.same_iff s J).mp ((I.impulse_iff s J).mp same))).1
  rw [equivalent_iff s I J, and_iff_right de]

/-- Result 1(b), including the positive weight ray, in either orientation.
    The only labelling convention is decreasing resistive positive pole. -/
theorem exchange_iff {N Q : ℝ[X]} (o : FitsTrace 8 N Q (I.output s pulse))
    (P : TwoRate.PositivePoles (I.A s) (I.B s) (I.D s)) (hp : P.q < P.p)
    (K : TwoRate.PositivePoles (J.A s) (J.B s) (J.D s)) (hk : K.q < K.p) :
    (I.output s pulse = J.output s pulse ∧ ¬ I.Equivalent J) ↔
    I.d = J.d ∧ I.pureCPE = J.pureCPE ∧
    (Generated (I.A s) (I.B s) (J.A s) (J.B s) P.p P.q ∨
     Generated (J.A s) (J.B s) (I.A s) (I.B s) P.p P.q) := by
  have a := ambiguity_iff (I.physical s P) (J.physical s K) hp hk ((I.record_iff s).mp o)
  constructor
  · rintro ⟨e,n⟩
    obtain ⟨d,p,g⟩ := a.mp ⟨(I.same_iff s J).mp ((I.impulse_iff s J).mp e),
      (I.diff_iff s J e).mp n⟩
    exact ⟨d,pure_injective s p,g⟩
  · rintro ⟨d,p,g⟩
    obtain ⟨e,n⟩ := a.mpr ⟨d,congrArg (CPE.normal s) p,g⟩
    have eq := (I.impulse_iff s J).mpr ((I.same_iff s J).mpr e)
    exact ⟨eq,(I.diff_iff s J eq).mpr n⟩

end
end ChemProofs.CPERecovery.Model.Network
