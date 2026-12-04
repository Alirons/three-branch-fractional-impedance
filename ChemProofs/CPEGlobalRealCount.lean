module

public import ChemProofs.CPEGlobalEndpoints
import Mathlib.Data.Finset.Max

/-! Three distinct decompositions would force a forbidden physical pole triple. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Global
noncomputable section

private theorem two_indices {P : Fin 3 → Prop} (h : ∀ i j, i≠j → P i ∨ P j) :
    ∃ i j, i≠j ∧ P i ∧ P j := by
  by_cases a : P 0
  · rcases h 1 2 (by decide) with b|c
    · exact ⟨0,1,by decide,a,b⟩
    · exact ⟨0,2,by decide,a,c⟩
  · exact ⟨1,2,by decide,(h 0 1 (by decide)).resolve_left a,(h 0 2 (by decide)).resolve_left a⟩

/-- Every three physical real-pole decompositions of the same two-branch response
    contain a repeated ordered pair. Repeated or hidden negative poles are included. -/
theorem real_pairs_repeat {p q : ℝ} (hq : 0<q) (qp : q<p) (T : Fin 3 → RealPair p q)
    (agree : ∀ i j, (T i).obs=(T j).obs) : ∃ i j, i≠j ∧ (T i).Equiv (T j) := by
  classical
  by_contra! bad
  let roots : Finset ℝ := Finset.univ.biUnion fun i : Fin 3 =>
    {(T i).A.x,(T i).A.y,(T i).B.x,(T i).B.y}
  have mem (r : ℝ) : r∈roots ↔ ∃ i, (T i).A.Has r ∨ (T i).B.Has r := by
    simp [roots,Split.Has,or_assoc]
  have nonempty : roots.Nonempty := ⟨(T 0).A.x,(mem _).2 ⟨0,Or.inl (Or.inl rfl)⟩⟩
  let m := roots.min' nonempty
  let n := roots.max' nonempty
  have hm : m∈roots := Finset.min'_mem roots nonempty
  have hn : n∈roots := Finset.max'_mem roots nonempty
  have low (r) (h : r∈roots) : m≤r := Finset.min'_le _ _ h
  have high (r) (h : r∈roots) : r≤n := Finset.le_max' _ _ h
  have positive {r : ℝ} (h : r∈roots) : 0<r := by
    obtain ⟨i,a|b⟩ := (mem _).mp h
    · exact (T i).A.positive_at a
    · exact (T i).B.positive_at b
  have hp := hq.trans qp
  have both (r : ℝ) (hr : r=m ∨ r=n) (i : Fin 3) : (T i).A.Has r ∨ (T i).B.Has r := by
    have hmem : r∈roots := hr.elim (fun e => e ▸ hm) (fun e => e ▸ hn)
    obtain ⟨j,hit⟩ := (mem r).mp hmem
    apply RealPair.cover_extreme hp hq (agree j i) (positive hmem) hit
    rcases hr with rfl|rfl
    · exact Or.inl fun s h => low _ ((mem s).2 ⟨j,h⟩)
    · exact Or.inr fun s h => high _ ((mem s).2 ⟨j,h⟩)
  have coverA (r) (hr : r=m ∨ r=n) (i j) (ne : i≠j) : (T i).A.Has r ∨ (T j).A.Has r := by
    by_contra! h
    have alt := ((T i).flip_obs).trans ((agree i j).trans (T j).flip_obs.symm)
    have eqn := RealPair.exclusive_first (I:=(T i).flip) (J:=(T j).flip) hq hp qp.ne alt
      (positive (hr.elim (fun e => e ▸ hm) (fun e => e ▸ hn)))
      ((both r hr i).resolve_left h.1) ((both r hr j).resolve_left h.2) h.1 h.2
    exact bad i j ne ⟨eqn.2,eqn.1⟩
  have coverB (r) (hr : r=m ∨ r=n) (i j) (ne : i≠j) : (T i).B.Has r ∨ (T j).B.Has r := by
    by_contra! h
    exact bad i j ne (RealPair.exclusive_first hp hq qp.ne' (agree i j)
      (positive (hr.elim (fun e => e ▸ hm) (fun e => e ▸ hn)))
      ((both r hr i).resolve_right h.1) ((both r hr j).resolve_right h.2) h.1 h.2)
  rcases lt_or_eq_of_le (low n hn) with mn|eqn
  · obtain ⟨i,j,ij,ai,aj⟩ := two_indices (coverA n (Or.inr rfl))
    have pa : ∃ a, (T a).A.Has n ∧ (T a).A.Has m :=
      (coverA m (Or.inl rfl) i j ij).elim (fun h => ⟨i,ai,h⟩) (fun h => ⟨j,aj,h⟩)
    obtain ⟨a,an,am⟩ := pa
    obtain ⟨u,v,uv,bu,bv⟩ := two_indices (coverB n (Or.inr rfl))
    have mixed : ∃ b c, ((T b).B.Has n ∧ (T b).B.Has m) ∧ ((T c).B.Has n ∧ ¬(T c).B.Has m) := by
      rcases coverB m (Or.inl rfl) u v uv with mu|mv
      · refine ⟨u,v,⟨bu,mu⟩,bv,?_⟩
        intro mv
        have h := RealPair.broad_first (I:=(T u).flip) (J:=(T v).flip) hq hp qp.ne
          ((T u).flip_obs.trans ((agree u v).trans (T v).flip_obs.symm)) (positive hm) mn bu mu bv mv
        exact bad u v uv ⟨h.2,h.1⟩
      · refine ⟨v,u,⟨bv,mv⟩,bu,?_⟩
        intro mu
        have h := RealPair.broad_first (I:=(T u).flip) (J:=(T v).flip) hq hp qp.ne
          ((T u).flip_obs.trans ((agree u v).trans (T v).flip_obs.symm)) (positive hm) mn bu mu bv mv
        exact bad u v uv ⟨h.2,h.1⟩
    obtain ⟨b,c,⟨bn,bm⟩,cn,cm⟩ := mixed
    obtain ⟨k,hk,fac⟩ := (T c).B.select cn
    have mk : m<k := lt_of_le_of_ne (low _ ((mem k).2 ⟨c,Or.inr hk⟩)) (fun e => cm (e ▸ hk))
    exact Collision.excludes_crossed_factors _ _ _ hq qp (positive hn) (positive hm) mk
      ((T a).A.from_two mn.ne' an am) ((T b).B.from_two mn.ne' bn bm) fac
  · have fixed (i : Fin 3) (r : ℝ) (h : (T i).A.Has r) : r=n := by
      have a := (mem r).2 ⟨i,Or.inl h⟩
      exact le_antisymm (high r a) (eqn ▸ low r a)
    have factor (i : Fin 3) (z : ℝ) : (T i).A.branch.val z=(z-p)*(z+n)*(z+n) := by
      rw [(T i).A.factor,fixed i _ (Or.inl rfl),fixed i _ (Or.inr rfl)]
    exact bad 0 1 (by decide) (RealPair.same_first_shape hp hq qp.ne' (agree 0 1)
      (positive hn) (positive hn) (factor 0) (factor 1))

end
end ChemProofs.CPERecovery.Global
