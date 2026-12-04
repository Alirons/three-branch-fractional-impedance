module

public import ChemProofs.CPESharpCancellationCount

/-! Counting admissible allocations after recovery of the pure branch. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic
noncomputable section

/-- The two evaluations and the leading coefficient of the common quadratic. -/
theorem observable_weights {p q i j u v : ℝ} {N : ℝ → ℝ} (pq : p ≠ q)
    (pi : 0 < p+i) (qj : 0 < q+j)
    (record : ∀ z, N z = u*(z-q)*(z+i)+v*(z-p)*(z+j)) :
    N p/(p-q)/(p+i)=u ∧ N q/(q-p)/(q+j)=v ∧
    (N 1+N (-1)-2*N 0)/2=u+v := by
  refine ⟨?_,?_,?_⟩
  · rw [record]; field_simp [sub_ne_zero.mpr pq,pi.ne'] <;> ring
  · rw [record]; field_simp [sub_ne_zero.mpr pq.symm,qj.ne'] <;> ring
  · rw [record,record,record]; ring

abbrev Slot := Fin 3 × Fin 3

/-- The coordinates identify the omitted negative magnitudes for the p and q cubics. -/
def FitsSlot (s : Fin 3 → ℝ) (p q a b total : ℝ) (k : Slot) : Prop :=
  k.1 ≠ k.2 ∧ a/(p+s k.1)+b/(q+s k.2)=total

private theorem finite_obstruction : ∀ i j k : Slot,
    i.1 ≠ i.2 → j.1 ≠ j.2 → k.1 ≠ k.2 →
    ¬ (i.1 ≤ j.1 ∧ i.2 ≤ j.2) → ¬ (j.1 ≤ i.1 ∧ j.2 ≤ i.2) →
    ¬ (i.1 ≤ k.1 ∧ i.2 ≤ k.2) → ¬ (k.1 ≤ i.1 ∧ k.2 ≤ i.2) →
    ¬ (j.1 ≤ k.1 ∧ j.2 ≤ k.2) → ¬ (k.1 ≤ j.1 ∧ k.2 ≤ j.2) → False := by
  decide +kernel

private theorem incomparable {s : Fin 3 → ℝ} (strict : StrictMono s) (pos : ∀ k, 0<s k)
    {p q a b total : ℝ} (hp : 0<p) (hq : 0<q) (ha : 0<a) (hb : 0<b)
    {u v : Slot} (fu : FitsSlot s p q a b total u) (fv : FitsSlot s p q a b total v)
    (uv : u ≠ v) : ¬ (u.1 ≤ v.1 ∧ u.2 ≤ v.2) := by
  rintro ⟨row,col⟩
  have r₀ := add_pos hp (pos u.1)
  have c₀ := add_pos hq (pos u.2)
  have dr : p+s u.1 ≤ p+s v.1 := by linarith only [strict.monotone row]
  have dc : q+s u.2 ≤ q+s v.2 := by linarith only [strict.monotone col]
  rcases lt_or_eq_of_le row with r|r
  · have h₁ := div_lt_div_of_pos_left ha r₀ (show p+s u.1 < p+s v.1 by linarith only [strict r])
    have h₂ := div_le_div_of_nonneg_left hb.le c₀ dc
    linarith only [fu.2,fv.2,h₁,h₂]
  · have c : u.2 < v.2 := lt_of_le_of_ne col (fun e => uv (Prod.ext r e))
    have h₁ := div_le_div_of_nonneg_left ha.le r₀ dr
    have h₂ := div_lt_div_of_pos_left hb c₀ (show q+s u.2 < q+s v.2 by linarith only [strict c])
    linarith only [fu.2,fv.2,h₁,h₂]

/-- With three distinct visible negative poles, every three fitting allocations contain a repeat. -/
theorem at_most_two {s : Fin 3 → ℝ} (strict : StrictMono s) (pos : ∀ k, 0 < s k)
    {p q a b total : ℝ} (hp : 0<p) (hq : 0<q) (ha : 0<a) (hb : 0<b)
    {i j k : Slot} (fi : FitsSlot s p q a b total i)
    (fj : FitsSlot s p q a b total j) (fk : FitsSlot s p q a b total k) :
    i=j ∨ i=k ∨ j=k := by
  by_cases ij : i=j
  · exact Or.inl ij
  by_cases ik : i=k
  · exact Or.inr (Or.inl ik)
  by_cases jk : j=k
  · exact Or.inr (Or.inr jk)
  exact (finite_obstruction i j k fi.1 fj.1 fk.1
    (incomparable strict pos hp hq ha hb fi fj ij) (incomparable strict pos hp hq ha hb fj fi (Ne.symm ij))
    (incomparable strict pos hp hq ha hb fi fk ik) (incomparable strict pos hp hq ha hb fk fi (Ne.symm ik))
    (incomparable strict pos hp hq ha hb fj fk jk) (incomparable strict pos hp hq ha hb fk fj (Ne.symm jk))).elim

/-- The two allocations of a double negative pole cannot both be GL compatible.
    The strict-convexity obstruction also applies when two factors within a cubic coincide. -/
theorem repeated_unique {p q r s : ℝ} (hq : 0<q) (qp : q<p) (hr : 0<r)
    (hs : 0<s) (rs : r ≠ s)
    (first : Collision.admissiblePoles p r r ∧ Collision.admissiblePoles q r s) :
    ¬ (Collision.admissiblePoles p r s ∧ Collision.admissiblePoles q r r) := by
  intro second
  rcases lt_or_gt_of_ne rs with less|greater
  · exact Collision.excludes_crossed_with_common_pair hq qp hr hr less first.1 second.2 first.2
  · exact Collision.excludes_crossed_with_common_pair hq qp hr hs greater second.1 first.2 second.2

/-- Negative pair retained by a cubic after omitting one of the three magnitudes. -/
def physicalOmission (s : Fin 3 → ℝ) (p : ℝ) (i : Fin 3) : Prop :=
  if i=0 then Collision.admissiblePoles p (s 1) (s 2)
  else if i=1 then Collision.admissiblePoles p (s 0) (s 2)
  else Collision.admissiblePoles p (s 0) (s 1)

private theorem other_omission {s : Fin 3 → ℝ} (strict : StrictMono s) (pos : ∀ k, 0<s k)
    {p q : ℝ} (hq : 0<q) (qp : q<p) {i j : Fin 3}
    (large : physicalOmission s p i) (small : physicalOmission s q i)
    (other : physicalOmission s q j) : i ≤ j := by
  by_contra! h
  have cases₃ : ∀ u v : Fin 3, v<u →
      (u=1 ∧ v=0) ∨ (u=2 ∧ v=0) ∨ (u=2 ∧ v=1) := by decide +kernel
  rcases cases₃ i j h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change Collision.admissiblePoles p (s 0) (s 2) at large
    change Collision.admissiblePoles q (s 0) (s 2) at small
    change Collision.admissiblePoles q (s 1) (s 2) at other
    exact Collision.excludes_crossed_with_common_pair hq qp (pos 2) (pos 0)
      (strict (by decide : (0 : Fin 3)<1)) (Collision.swap_negative large)
      (Collision.swap_negative small) (Collision.swap_negative other)
  · change Collision.admissiblePoles p (s 0) (s 1) at large
    change Collision.admissiblePoles q (s 0) (s 1) at small
    change Collision.admissiblePoles q (s 1) (s 2) at other
    exact Collision.excludes_crossed_with_common_pair hq qp (pos 1) (pos 0)
      (strict (by decide : (0 : Fin 3)<2)) (Collision.swap_negative large)
      (Collision.swap_negative small) other
  · change Collision.admissiblePoles p (s 0) (s 1) at large
    change Collision.admissiblePoles q (s 0) (s 1) at small
    change Collision.admissiblePoles q (s 0) (s 2) at other
    exact Collision.excludes_crossed_with_common_pair hq qp (pos 0) (pos 1)
      (strict (by decide : (1 : Fin 3)<2)) large small other

/-- Two unordered pairs of allocations survive the GL and weight exclusions.
    Index 0 denotes the smallest negative magnitude. -/
def paired (i j : Slot) : Prop :=
  (i=(0,1) ∧ j=(2,0)) ∨ (j=(0,1) ∧ i=(2,0)) ∨
  (i=(0,2) ∧ j=(1,0)) ∨ (j=(0,2) ∧ i=(1,0))

private theorem enumerate_pairs : ∀ i j : Slot, i.1 ≠ i.2 → j.1 ≠ j.2 →
    ¬ (i.1 ≤ j.1 ∧ i.2 ≤ j.2) → ¬ (j.1 ≤ i.1 ∧ j.2 ≤ i.2) →
    (i.1=j.2 → j.2 ≤ i.2) → (j.1=i.2 → i.2 ≤ j.2) → paired i j := by
  unfold paired
  decide +kernel

theorem possible_pairs {s : Fin 3 → ℝ} (strict : StrictMono s) (pos : ∀ k, 0<s k)
    {p q a b total : ℝ} (hq : 0<q) (qp : q<p) (ha : 0<a) (hb : 0<b)
    {i j : Slot} (ne : i ≠ j) (fi : FitsSlot s p q a b total i) (fj : FitsSlot s p q a b total j)
    (pi : physicalOmission s p i.1) (qi : physicalOmission s q i.2)
    (pj : physicalOmission s p j.1) (qj : physicalOmission s q j.2) : paired i j := by
  apply enumerate_pairs i j fi.1 fj.1
    (incomparable strict pos (hq.trans qp) hq ha hb fi fj ne)
    (incomparable strict pos (hq.trans qp) hq ha hb fj fi (Ne.symm ne))
  · intro h
    exact other_omission strict pos hq qp (h ▸ pi) qj qi
  · intro h
    exact other_omission strict pos hq qp (h ▸ pj) qi qj

end
end ChemProofs.CPERecovery.Octic
