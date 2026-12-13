module

public import ChemProofs.CPERootIsolation
public import ChemProofs.CPEPhysicalArcs
public import ChemProofs.CPEOwnEliminantBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Appendix A. A finite test whose output is exactly the ordered set of
    physical conductance pairs at the given two exponents. -/
@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation.Own
open Collision Model Polynomial
open Collision.DoubleCancellation (PhysicalPoleTest physical_pole_test_iff)
open scoped Classical
noncomputable section

def octic (α β : ℝ) := eliminantPoly (min α β) (max α β)
def candidates (α β : ℝ) := (Isolation.solve 8 (octic α β)).filter fun d =>
  let a := min α β
  a<d ∧ 0<Z a d ∧ Z a d<S a d ∧ Z a d<2/3

def accepted (α β : ℝ) :=
  ((candidates α β).image (S (min α β))).filter fun s => Pass α β s

def answers (α β : ℝ) :=
  (accepted α β).image fun s => (shift α s,shift β s)

variable {α β s t d : ℝ}

theorem degree (ha : α<1) : (octic α β).natDegree=8 ∧ octic α β≠0 := by
  have h := (eliminant_degree (min α β) (max α β) ((min_le_left _ _).trans_lt ha)).1
  refine ⟨h,?_⟩
  intro eq
  change (octic α β).natDegree=8 at h
  rw [eq,natDegree_zero] at h
  contradiction

theorem candidate_iff (ha : 0<α ∧ α<1) (hb : 0<β ∧ β<1) :
    d ∈ candidates α β ↔ Candidate (min α β) (max α β) d := by
  have lo : 0<min α β ∧ min α β<1 := ⟨lt_min ha.1 hb.1,(min_le_left _ _).trans_lt ha.2⟩
  obtain ⟨deg,nz⟩ := degree (β:=β) ha.2
  rw [candidates,Finset.mem_filter,Isolation.correct 8 _ deg nz, octic,eval_eliminant]
  constructor
  · rintro ⟨⟨hd,eq⟩,after,pos,order,short⟩
    exact ⟨after,hd.2,pos,order,short,(eliminant_iff lo hd (pos.trans order) pos).mp eq⟩
  · intro c
    have hd : 0<d ∧ d<1 := ⟨lo.1.trans c.after,c.upper⟩
    exact ⟨⟨hd,(eliminant_iff lo hd (c.pos.trans c.order) c.pos).mpr c.equation⟩,
      c.after,c.pos,c.order,c.short⟩

theorem unique_candidate (ha : 0<α ∧ α<1) (hb : 0<β ∧ β<1) :
    (candidates α β).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact candidate_unique ⟨lt_min ha.1 hb.1,(min_le_left _ _).trans_lt ha.2⟩
    ⟨ha.1.trans_le (le_max_left _ _),max_lt ha.2 hb.2⟩
    ((candidate_iff ha hb).mp hx) ((candidate_iff ha hb).mp hy)

theorem isolated_candidate (ha : α<1) (hit : d ∈ candidates α β) :
    ∃ l r : ℚ, 0<(l:ℝ) ∧ (l:ℝ)<d ∧ d<(r:ℝ) ∧ (r:ℝ)<1 ∧
      ∀ y ∈ Set.Icc (l:ℝ) (r:ℝ), (octic α β).eval y=0 ↔ y=d :=
  Isolation.isolate 8 _ (degree ha).1 (degree ha).2 (Finset.mem_filter.mp hit).1

private theorem reconstruct {a b : ℝ} (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) (hs : 0<s)
    (zs : extra b s<s) (test : PhysicalPoleTest (positive a s) (extra a s) (extra b s)) :
    ∃ d, Candidate a b d ∧ S a d=s := by
  obtain ⟨D,_,_,f⟩ := (physical_pole_test_iff _ _ _ 1).mp test
  have c := coefficients ha hs
  have rev : Compatible a (positive a s) (extra a s) s :=
    ⟨by rw [c.1]; ring,by rw [c.2]; ring⟩
  exact ⟨D.a,candidate_of_factors ha hb ⟨D.ha,D.ha'⟩ (roots ha hs).1 (roots ha hs).2.1
    (roots hb hs).2.1 zs rev (compatible_of_factor D f) (coefficients hb hs)⟩

theorem accepted_iff : s ∈ accepted α β ↔ Pass α β s := by
  rw [accepted,Finset.mem_filter,Finset.mem_image]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  simp only [candidate_iff h.highRange h.lowRange]
  rcases h.alternatives with ⟨ba,jk,ks,_,test⟩ | ⟨ab,ks,_,test,_⟩
  · rw [min_eq_right ba.le,max_eq_left ba.le]
    exact reconstruct h.lowRange h.highRange h.shared (jk.trans ks) test
  · rw [min_eq_left ab.le,max_eq_right ab.le]
    exact reconstruct h.highRange h.lowRange h.shared ks test

theorem solution_iff {u v : ℝ} : (u,v) ∈ answers α β ↔ Conductances α β u v := by
  rw [answers,Finset.mem_image]
  simp only [accepted_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨x,h,rfl,rfl⟩; exact ⟨x,h,rfl,rfl⟩
  · rintro ⟨x,h,rfl,rfl⟩; exact ⟨x,h,rfl,rfl⟩

theorem physical_decision (step : Step) (hd : 0<d) (α β : ℝ) :
    (answers α β).card≤1 ∧
    (∀ u v, (u,v) ∈ answers α β ↔ Network.Admits step d α β u v) ∧
    ((answers α β).Nonempty ↔ ∃ u v, Network.Admits step d α β u v) := by
  have iff' (u v : ℝ) : (u,v) ∈ answers α β ↔ Network.Admits step d α β u v :=
    solution_iff.trans (Network.admits_iff step hd α β u v).symm
  refine ⟨Finset.card_le_one.mpr ?_,iff',?_⟩
  · rintro ⟨u,v⟩ h ⟨w,x⟩ k
    exact Prod.ext_iff.mpr (conductances_unique (solution_iff.mp h) (solution_iff.mp k))
  · constructor
    · rintro ⟨⟨u,v⟩,h⟩; exact ⟨u,v,(iff' u v).mp h⟩
    · rintro ⟨u,v,h⟩; exact ⟨(u,v),(iff' u v).mpr h⟩

end
end ChemProofs.CPERecovery.Octic.Observation.Own
