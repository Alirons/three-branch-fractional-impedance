module

public import ChemProofs.CPEPhysicalArcs
import Mathlib.Tactic.LinearCombination

/-! Existence and sharpness statements in the same physical space as the
    recovery results. In particular all witnesses use the user-specified Δ. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Model.Network
open Signal Global
noncomputable section
variable (s : Step)

/-- The half-order certificate supplies an actual ambiguity at degree eight
    and three observed positive poles for every d > 0 and Δ > 0. -/
theorem octic_attained {d : ℝ} (hd : 0 < d) :
    ∃ (I J : Network) (N Q : Polynomial ℝ),
      I.d = d ∧ I.first.cpe.a = 1/2 ∧ Three Q ∧ FitsTrace 8 N Q (I.output s pulse) ∧
      I.output s pulse = J.output s pulse ∧ ¬ I.Equivalent J := by
  obtain ⟨_,_,_,I,J,N,Q,di,a,_,_,_,ord,o,same,ne⟩ := half_order_attained s hd
  exact ⟨I,J,N,Q,di,a,I.visible_three s o ord,o,same,ne⟩

theorem trace_sharp {d : ℝ} (hd : 0 < d) :
    ∃ (I J : Network) (p : ℝ), I.d=d ∧ J.d=d ∧ I.Distinct s ∧ J.Distinct s ∧
      0<p ∧ (I.A s).val p=0 ∧ (I.D s).val p=0 ∧ (J.A s).val p=0 ∧ (J.D s).val p=0 ∧
      (∀ i, Causal i → I.output s i = J.output s i) ∧ ¬ I.Equivalent J := by
  obtain ⟨I,J,p,di,dj,hi,hj,h,a,b,c,e,same,diff⟩ := attained_shared s hd
  exact ⟨I,J,p,di,dj,hi,hj,h,a,c,b,e,(I.all_inputs_iff s J).mpr same,diff⟩

/-- Removing denominator distinctness gives an interval of inequivalent
    realizations even after quotienting by the two labels. -/
theorem continuum {d a h b : ℝ} (hd : 0<d) (ha : 0<a) (hu : a<1) (hh : 0<h) (hb : 0<b)
    (c : CPE) :
    ∃ F : Set.Ioo (0:ℝ) (b/2) → Network,
      (∀ u, (F u).d=d ∧ (F u).pureCPE=c ∧ ((F u).A s).P=((F u).B s).P ∧
        ((F u).A s).b=u.val ∧ ((F u).B s).b=b-u.val) ∧
      (∀ u v, (F u).output s pulse = (F v).output s pulse) ∧
      (∀ u v, (F u).Equivalent (F v) → u=v) := by
  let branch (x : ℝ) : Branch := ⟨a,h,x,ha,hu⟩
  have existsLeg (u : Set.Ioo (0:ℝ) (b/2)) :
      ∃ l m : Leg, l.normal s = branch u.val ∧ m.normal s = branch (b-u.val) := by
    obtain ⟨l,el⟩ := realize_leg s (branch u.val) hh u.property.1
    obtain ⟨m,em⟩ := realize_leg s (branch (b-u.val)) hh
      (show 0 < b-u.val by linarith [u.property.2])
    exact ⟨l,m,el,em⟩
  choose l m el em using existsLeg
  let F (u : Set.Ioo (0:ℝ) (b/2)) : Network := ⟨d,hd,l u,m u,c⟩
  have firstEq (u) : (F u).A s = branch u.val := el u
  have secondEq (u) : (F u).B s = branch (b-u.val) := em u
  refine ⟨F,fun u => ⟨rfl,rfl,?_⟩,?_,?_⟩
  · rw [firstEq,secondEq]
    exact ⟨rfl,rfl,rfl⟩
  · intro u v
    rw [impulse_iff,transfer,transfer,firstEq,secondEq,firstEq,secondEq]
    have mass (x : ℝ) : term (branch x)+term (branch (b-x)) = term (branch b) := by
      change emb (Polynomial.C x) / emb (branch b).P +
        emb (Polynomial.C (b-x)) / emb (branch b).P = emb (Polynomial.C b) / emb (branch b).P
      rw [← add_div,← map_add,← map_add,show x+(b-x)=b by ring]
    unfold response
    rw [mass,mass] <;> rfl
  · rintro u v ⟨_,_,⟨left,_⟩|⟨right,_⟩⟩
    · change l u = l v at left
      have x := congrArg (Leg.normal s) left
      rw [el,el] at x
      exact Subtype.ext (congrArg Branch.b x)
    · change l u = m v at right
      have x := congrArg (Leg.normal s) right
      rw [el,em] at x
      have y : u.val=b-v.val := congrArg Branch.b x
      linarith [u.property.2,v.property.2]

/-- In the exact cancellation example no windows, pole labels, or poles of
    the comparison network are inputs. The rational sign certificate is used. -/
theorem cancelled_unique {d : ℝ} (hd : 0 < d) :
    ∃ I : Network, I.d=d ∧ I.A s=nominalA ∧ I.B s=nominalB ∧ I.D s=nominalD ∧
      (I.A s).val (-(1/3))=0 ∧ (I.B s).val (-(1/3))=0 ∧
      ∀ J : Network, I.output s pulse = J.output s pulse → I.Equivalent J := by
  obtain ⟨I,di,a,b,c⟩ := realize s (a:=nominalA) (b:=nominalB) (c:=nominalD) hd
    (by norm_num [nominalA]) (by norm_num [nominalB]) rfl (by norm_num [nominalA])
    (by norm_num [nominalB]) (by norm_num [nominalD])
  refine ⟨I,di,a,b,c,?_,?_,?_⟩
  · rw [a]; norm_num [nominalA,Branch.val,Branch.e,Branch.v,Branch.w]
  · rw [b]; norm_num [nominalB,Branch.val,Branch.e,Branch.v,Branch.w]
  · intro J h
    have same := (I.same_iff s J).mp ((I.impulse_iff s J).mp h)
    rw [a,b,c] at same
    rw [equivalent_iff s I J]
    unfold parts
    rw [a,b,c]
    exact nominal_identifiable same

end
end ChemProofs.CPERecovery.Model.Network
