module

public import ChemProofs.CPEHiddenRoot
import Mathlib.Tactic.LinearCombination

/-! A test for a second physical realization from a cancelling first pair.
    The competitor is quantified over all positive networks. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Signal Global Hidden Octic.Observation Collision.DoubleCancellation
noncomputable section
variable (s : Step) (I J : Network)

/-- Three separate positive roots are all compulsory in any representation.
    No minimality or pole assignment of the competitor is assumed. -/
theorem match_positive (P : TwoRate.PositivePoles (I.A s) (I.B s) (I.D s))
    (eq : I.output s pulse = J.output s pulse) :
    J.Distinct s ∧ I.d = J.d ∧ I.D s = J.D s ∧
    (((J.A s).val P.p=0 ∧ (J.B s).val P.q=0) ∨
     ((J.B s).val P.p=0 ∧ (J.A s).val P.q=0)) := by
  have h := (I.impulse_iff s J).mp eq
  have fit := (baseline ((I.same_iff s J).mp h)).2
  have second : Fits (I.B s) (I.A s) (I.D s) (J.A s) (J.B s) (J.D s) := by
    unfold Fits den num at fit ⊢
    linear_combination fit
  have third : Fits (I.D s) (I.A s) (I.B s) (J.A s) (J.B s) (J.D s) := by
    unfold Fits den num at fit ⊢
    linear_combination fit
  have dp : (I.D s).val P.p≠0 := fun z => P.pr ((I.D s).positive_unique P.hp P.hr z P.zd)
  have dq : (I.D s).val P.q≠0 := fun z => P.qr ((I.D s).positive_unique P.hq P.hr z P.zd)
  have cp := cover fit (I.first.cpe.weight_pos s).ne' P.za
    (fun z => P.pq ((I.B s).positive_unique P.hp P.hq z P.zb)) dp
  have cq := cover second (I.second.cpe.weight_pos s).ne' P.zb
    (fun z => P.pq ((I.A s).positive_unique P.hp P.hq P.za z)) dq
  have cr := cover third (I.pureCPE.weight_pos s).ne' P.zd
    (fun z => P.pr ((I.A s).positive_unique P.hp P.hr P.za z))
    (fun z => P.qr ((I.B s).positive_unique P.hq P.hr P.zb z))
  have distinctJ : J.Distinct s := by
    obtain ⟨a,ha,za⟩ := TwoRate.positive_root (J.A s) (J.first.shift_pos s).le
    obtain ⟨b,hb,zb⟩ := TwoRate.positive_root (J.B s) (J.second.shift_pos s).le
    obtain ⟨c,hc,zc⟩ := TwoRate.positive_root (J.D s) (le_refl 0)
    have loc {z : ℝ} (hz : 0<z)
        (k : (J.A s).val z=0 ∨ (J.B s).val z=0 ∨ (J.D s).val z=0) :
        z=a ∨ z=b ∨ z=c :=
      k.imp ((J.A s).positive_unique hz ha · za)
        (Or.imp ((J.B s).positive_unique hz hb · zb) ((J.D s).positive_unique hz hc · zc))
    have pa := loc P.hp cp
    have qa := loc P.hq cq
    have ra := loc P.hr cr
    have pq := P.pq
    have pr := P.pr
    have qr := P.qr
    have ne : a≠b ∧ a≠c ∧ b≠c := by grind only
    let K : TwoRate.PositivePoles (J.A s) (J.B s) (J.D s) :=
      ⟨a,b,c,ha,hb,hc,ne.1,ne.2.1,ne.2.2,za,zb,zc⟩
    exact (J.distinct_iff s).mpr (J.physical s K).distinct
  obtain ⟨d,e⟩ := I.pure_unique s J ((I.distinct_iff s).mpr (I.physical s P).distinct) distinctJ h
  have de : I.D s = J.D s := congrArg (CPE.normal s) e
  refine ⟨distinctJ,d,de,?_⟩
  rw [← de] at cp cq
  rcases cp with a|b|k <;> rcases cq with x|y|l
  · exact (P.pq ((J.A s).positive_unique P.hp P.hq a x)).elim
  · exact Or.inl ⟨a,y⟩
  · exact (dq l).elim
  · exact Or.inr ⟨b,x⟩
  · exact (P.pq ((J.B s).positive_unique P.hp P.hq b y)).elim
  · exact (dq l).elim
  all_goals exact (dp k).elim

/-- Section 6. The two cubic tests are necessary and sufficient. The labels
    p and q refer to the branches retaining -n and -m, respectively. -/
theorem cancellation_iff {p q r n m t : ℝ}
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (hm : 0<m) (mt : m<t) (tn : t<n) (dr : (I.D s).val r=0)
    (fa : Factors (I.A s) p n t) (fb : Factors (I.B s) q m t)
    (bal : Balance (I.A s) (I.B s) p q n m t) :
    (∃ J : Network, I.output s pulse = J.output s pulse ∧ ¬ I.Equivalent J) ↔
      PhysicalPoleTest p n m ∧ PhysicalPoleTest q n m := by
  have dp : (I.D s).val p≠0 := fun z => pr ((I.D s).positive_unique hp hr z dr)
  have dq : (I.D s).val q≠0 := fun z => qr ((I.D s).positive_unique hq hr z dr)
  let P : TwoRate.PositivePoles (I.A s) (I.B s) (I.D s) :=
    ⟨p,q,r,hp,hq,hr,pq,pr,qr,by rw [fa]; ring,by rw [fb]; ring,dr⟩
  constructor
  · rintro ⟨K,eq,ne⟩
    obtain ⟨_,d,pure,al⟩ := I.match_positive s K P eq
    have h := (I.same_iff s K).mp ((I.impulse_iff s K).mp eq)
    have diff := (I.diff_iff s K eq).mp ne
    unfold parts at diff
    rw [← d,← pure] at h
    rw [← pure] at diff
    have go {U V : Branch} (hu : 0<U.h) (hv : 0<V.h) (wu : 0<U.b) (wv : 0<V.b)
        (up : U.val p=0) (vq : V.val q=0)
        (same : Same I.d (I.A s) (I.B s) (I.D s) I.d U V (I.D s))
        (neq : bag (I.A s) (I.B s) (I.D s) ≠ bag U V (I.D s)) :
        PhysicalPoleTest p n m ∧ PhysicalPoleTest q n m := by
      obtain ⟨fu,fv⟩ := forced_shared hp hq pq hm mt tn (I.first.cpe.weight_pos s)
        (I.second.cpe.weight_pos s) wu wv rfl dp dq fa fb bal up vq same neq
      exact ⟨(physical_pole_test_iff _ _ _ U.b).mpr ⟨U,hu,rfl,fu⟩,
        (physical_pole_test_iff _ _ _ V.b).mpr ⟨V,hv,rfl,fv⟩⟩
    rcases al with ⟨up,vq⟩|⟨up,vq⟩
    · exact go (U:=K.A s) (V:=K.B s) (K.first.shift_pos s) (K.second.shift_pos s)
        (K.first.cpe.weight_pos s) (K.second.cpe.weight_pos s) up vq h diff
    · refine go (U:=K.B s) (V:=K.A s) (K.second.shift_pos s) (K.first.shift_pos s)
        (K.second.cpe.weight_pos s) (K.first.cpe.weight_pos s) up vq ?_ ?_
      · unfold Same den num at h ⊢
        linear_combination h
      · intro he
        apply diff
        rw [he]
        unfold bag
        ac_rfl
  · rintro ⟨pu,pv⟩
    obtain ⟨U,V,hu,hv,wu,wv,fu,fv,same⟩ := shared_exists (D:=I.D s) I.d
      hp hq hm mt tn (I.first.cpe.weight_pos s) fa fb bal pu pv
    obtain ⟨K,k,a,b,c⟩ := realize s I.pos hu hv (c:=I.D s) rfl wu wv (I.pureCPE.weight_pos s)
    have eq : I.output s pulse = K.output s pulse := by
      rw [impulse_iff,same_iff,k,a,b,c]; exact same
    refine ⟨K,eq,?_⟩
    rintro ⟨_,_,⟨x,_⟩|⟨x,_⟩⟩
    · have e : I.A s = U := (congrArg (Leg.normal s) x).trans a
      have z : U.val (-t)=0 := by rw [← e,fa]; ring
      rw [fu] at z
      exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith) z
    · have e : I.A s = V := (congrArg (Leg.normal s) x).trans b
      have z : V.val (-t)=0 := by rw [← e,fa]; ring
      rw [fv] at z
      exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith) z

end
end ChemProofs.CPERecovery.Model.Network
