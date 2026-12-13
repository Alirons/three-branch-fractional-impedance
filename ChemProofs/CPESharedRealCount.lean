module

public import ChemProofs.CPESharedPoleMoment
public import ChemProofs.CPEGlobalRealCount
public import ChemProofs.CPETransferObservables
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination

/-! At most two decompositions when two resistive branches share a positive pole. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Global
open Polynomial
noncomputable section

def RealPair.parts {p q : ℝ} (I : RealPair p q) : Multiset Branch := {I.A.branch}+{I.B.branch}

namespace SharedPole

private theorem shape_cap {p m : ℝ} (hp : 0<p) (hm : 0<m) (A B U : Split p)
    (a : A.Has m) (b : B.Has m) (u : U.Has m) :
    A.branch.P=B.branch.P ∨ A.branch.P=U.branch.P ∨ B.branch.P=U.branch.P := by
  have equal (I J : Split p) (e : I.branch.a=J.branch.a) : I.branch.P=J.branch.P := by
    have h := (I.branch.shift_iff hp.ne').mp I.posRoot
    have k := (J.branch.shift_iff hp.ne').mp J.posRoot
    have hh : I.branch.h=J.branch.h := by rw [h,k,e]
    simp only [Branch.P,e,hh]
  rcases Branch.pair_at_most_two hp hm ⟨A.posRoot,A.negRoot a⟩
      ⟨B.posRoot,B.negRoot b⟩ ⟨U.posRoot,U.negRoot u⟩ with h|h|h
  · exact Or.inl (equal _ _ h)
  · exact Or.inr (Or.inl (equal _ _ h))
  · exact Or.inr (Or.inr (equal _ _ h))

private theorem same_shapes {p : ℝ} {I J : RealPair p p} (h : I.obs=J.obs)
    (ne : I.A.branch.P≠I.B.branch.P) (a : I.A.branch.P=J.A.branch.P)
    (b : I.B.branch.P=J.B.branch.P) : I.Equiv J := by
  have cross := pair_cross h
  have mass := TwoRate.mass_eq cross
  unfold pairNum at cross
  rw [← a,← b] at cross
  have num := mul_right_cancel₀
    (mul_ne_zero (CoprimeCubics.cubic_monic I.A.branch).ne_zero (CoprimeCubics.cubic_monic I.B.branch).ne_zero) cross
  have sw := congrArg (C : ℝ →+* ℝ[X]) mass
  simp only [map_add] at sw
  have prod : C (I.A.branch.b-J.A.branch.b)*(I.B.branch.P-I.A.branch.P)=0 := by
    rw [map_sub]
    linear_combination num-I.A.branch.P*sw
  have zero := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr (Ne.symm ne))
  have bw : I.A.branch.b=J.A.branch.b := sub_eq_zero.mp (by
    simpa using congrArg (fun t : ℝ[X] => t.eval 0) zero)
  exact RealPair.of_first h (Branch.eq_of_weighted_denominator I.A.weight.ne' (by rw [bw,a]))

private def reading {p : ℝ} (f : ℝ[X] → ℝ) (I : RealPair p p) :=
  I.A.branch.b*f I.A.branch.P+I.B.branch.b*f I.B.branch.P

/-- With the smaller positive unit coefficient first, the threshold B*u
distinguishes a zero companion from a second positive contribution. -/
theorem selected_bounds {a b u v B R : ℝ} (hb : 0<b) (hu : 0<u)
    (mass : B=a+b) (reading : R=a*u+b*v) :
    (v=0 → a=R/u ∧ R<B*u) ∧ (u≤v → B*u≤R) := by
  rw [mass,reading]
  constructor
  · intro zero
    rw [zero,mul_zero,add_zero]
    exact ⟨(eq_div_iff hu.ne').mpr rfl,by nlinarith only [mul_pos hb hu]⟩
  · intro ge
    nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr ge)]

private theorem gap {a b c d u v : ℝ} (hb : 0<b) (hd : 0<d) (hu : 0<u)
    (uv : u≤v) (mass : a+b=c+d) (fit : a*u=c*u+d*v) : False := by
  have lt := ((selected_bounds (a:=a) (v:=0) hb hu rfl
    (show a*u=a*u+b*0 by ring)).1 rfl).2
  exact (not_lt_of_ge ((selected_bounds hd hu mass fit).2 uv)) lt

private theorem oriented_equal {p m : ℝ} (hp : 0<p) (hm : 0<m) (f : ℝ[X] → ℝ)
    (I J : RealPair p p) (obs : I.obs=J.obs) (mom : reading f I=reading f J)
    (di : I.A.branch.P≠I.B.branch.P) (dj : J.A.branch.P≠J.B.branch.P)
    (hit : ∀ S : Split p, 0<f S.branch.P → S.Has m)
    (ea : I.A.branch.P=J.A.branch.P) (positive : 0<f I.A.branch.P)
    (oi : f I.B.branch.P=0 ∨ f I.A.branch.P≤f I.B.branch.P)
    (oj : f J.B.branch.P=0 ∨ f J.A.branch.P≤f J.B.branch.P) : I.Equiv J := by
  have mass := TwoRate.mass_eq (pair_cross obs)
  unfold reading at mom
  rw [← ea] at mom oj
  rcases oi with zi|gei <;> rcases oj with zj|gej
  · simp only [zi,zj,mul_zero,add_zero] at mom
    have w := mul_right_cancel₀ positive.ne' mom
    exact RealPair.of_first obs (Branch.eq_of_weighted_denominator I.A.weight.ne' (by rw [ea,w]))
  · have fit := mom
    rw [zi,mul_zero,add_zero] at fit
    exact (gap I.B.weight J.B.weight positive gej mass fit).elim
  · have fit := mom.symm
    rw [zj,mul_zero,add_zero] at fit
    exact (gap J.B.weight I.B.weight positive gei mass.symm fit).elim
  · have cap := shape_cap hp hm I.A I.B J.B (hit _ positive)
      (hit _ (positive.trans_le gei)) (hit _ (positive.trans_le gej))
    exact same_shapes obs di ea ((cap.resolve_left di).resolve_left (fun e => dj (ea.symm.trans e)))

private theorem orient {p : ℝ} (f : ℝ[X] → ℝ) (I : RealPair p p)
    (na : 0≤f I.A.branch.P) (nb : 0≤f I.B.branch.P) (h : 0<reading f I) : ∃ J : RealPair p p, (J=I ∨ J=I.flip) ∧
    0<f J.A.branch.P ∧ (f J.B.branch.P=0 ∨ f J.A.branch.P≤f J.B.branch.P) := by
  by_cases a : 0<f I.A.branch.P
  · by_cases b : 0<f I.B.branch.P
    · rcases le_total (f I.A.branch.P) (f I.B.branch.P) with ab|ba
      · exact ⟨I,Or.inl rfl,a,Or.inr ab⟩
      · exact ⟨I.flip,Or.inr rfl,b,Or.inr ba⟩
    · exact ⟨I,Or.inl rfl,a,Or.inl (le_antisymm (le_of_not_gt b) nb)⟩
  · have b : 0<f I.B.branch.P := by
      by_contra! le
      exact (not_lt_of_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos I.A.weight.le (le_of_not_gt a))
        (mul_nonpos_of_nonneg_of_nonpos I.B.weight.le le))) h
    exact ⟨I.flip,Or.inr rfl,b,Or.inl (le_antisymm (le_of_not_gt a) na)⟩

private theorem count_from_reading {p m : ℝ} (hp : 0<p) (hm : 0<m) (f : ℝ[X] → ℝ)
    (T : Fin 3 → RealPair p p) (obs : ∀ i j, (T i).obs=(T j).obs)
    (di : ∀ i, (T i).A.branch.P≠(T i).B.branch.P)
    (hit : ∀ S : Split p, 0<f S.branch.P → S.Has m)
    (nn : ∀ i, 0≤f (T i).A.branch.P ∧ 0≤f (T i).B.branch.P)
    (pos : ∀ i, 0<reading f (T i)) (mom : ∀ i j, reading f (T i)=reading f (T j)) :
    ∃ i j, i≠j ∧ (T i).parts=(T j).parts := by
  classical
  choose U perm positive order using fun i => orient f (T i) (nn i).1 (nn i).2 (pos i)
  have o (i) : (U i).obs=(T i).obs := by
    rcases perm i with h|h
    · rw [h]
    · rw [h,RealPair.flip_obs]
  have r (i) : reading f (U i)=reading f (T i) := by
    rcases perm i with h|h
    · rw [h]
    · rw [h]; exact add_comm _ _
  have b (i) : (U i).parts=(T i).parts := by
    rcases perm i with h|h
    · rw [h]
    · rw [h]; exact add_comm _ _
  have distinct (i) : (U i).A.branch.P≠(U i).B.branch.P := by
    rcases perm i with h|h
    · rw [h]; exact di i
    · rw [h]; exact Ne.symm (di i)
  have cap := shape_cap hp hm (U 0).A (U 1).A (U 2).A
    (hit _ (positive 0)) (hit _ (positive 1)) (hit _ (positive 2))
  have found : ∃ i j : Fin 3, i≠j ∧ (U i).A.branch.P=(U j).A.branch.P := by
    rcases cap with e|e|e
    · exact ⟨0,1,by decide,e⟩
    · exact ⟨0,2,by decide,e⟩
    · exact ⟨1,2,by decide,e⟩
  obtain ⟨i,j,ne,eqn⟩ := found
  have eqv := oriented_equal hp hm f (U i) (U j) ((o i).trans ((obs i j).trans (o j).symm))
    ((r i).trans ((mom i j).trans (r j).symm)) (distinct i) (distinct j) hit eqn
    (positive i) (order i) (order j)
  refine ⟨i,j,ne,(b i).symm.trans (Eq.trans ?_ (b j))⟩
  unfold RealPair.parts
  rw [eqv.1,eqv.2]

/-- Two positive-weight real branches at a common positive pole allow at most two
    unordered decompositions when their cubic denominators differ. -/
theorem real_pairs_repeat {p : ℝ} (hp : 0<p) (T : Fin 3 → RealPair p p)
    (same : ∀ i j, (T i).obs=(T j).obs) (di : ∀ i, (T i).A.branch.P≠(T i).B.branch.P) :
    ∃ i j, i≠j ∧ (T i).parts=(T j).parts := by
  classical
  let used (S : Split p) := ∃ i : Fin 3, S=(T i).A ∨ S=(T i).B
  have ua (i) : used (T i).A := ⟨i,Or.inl rfl⟩
  have ub (i) : used (T i).B := ⟨i,Or.inr rfl⟩
  let roots : Finset ℝ := Finset.univ.biUnion fun i : Fin 3 =>
    {(T i).A.x,(T i).A.y,(T i).B.x,(T i).B.y}
  have mem (r : ℝ) : r∈roots ↔ ∃ i, (T i).A.Has r ∨ (T i).B.Has r := by
    simp [roots,Split.Has,or_assoc]
  have nonempty : roots.Nonempty := ⟨(T 0).A.x,(mem _).2 ⟨0,Or.inl (Or.inl rfl)⟩⟩
  let m := roots.min' nonempty
  have atMin : m∈roots := Finset.min'_mem roots nonempty
  have low (r : ℝ) (h : r∈roots) : m≤r := Finset.min'_le _ _ h
  have minHit : ∃ S : Split p, used S ∧ S.Has m := by
    obtain ⟨i,h|h⟩ := (mem m).1 atMin
    · exact ⟨_,ua i,h⟩
    · exact ⟨_,ub i,h⟩
  have hm : 0<m := by obtain ⟨S,_,a⟩ := minHit; exact S.positive_at a
  have lowAt (S : Split p) (u : used S) : m≤S.x ∧ m≤S.y := by
    obtain ⟨i,e|e⟩ := u
    · subst S; exact ⟨low _ ((mem _).2 ⟨i,Or.inl (Or.inl rfl)⟩),
        low _ ((mem _).2 ⟨i,Or.inl (Or.inr rfl)⟩)⟩
    · subst S; exact ⟨low _ ((mem _).2 ⟨i,Or.inr (Or.inl rfl)⟩),
        low _ ((mem _).2 ⟨i,Or.inr (Or.inr rfl)⟩)⟩
  let loop : Prop := ∃ S : Split p, used S ∧ S.x=m ∧ S.y=m
  let d := decide loop
  let f := score p m d
  have valid (S : Split p) (u : used S) : d=false → ¬(S.x=m ∧ S.y=m) := by
    intro h v
    have l : loop := ⟨S,u,v⟩
    simp [d,l] at h
  have coeff (S : Split p) (u : used S) : f S.branch.P=mark m d S.x S.y := score_spec S d (valid S u)
  have nn (S : Split p) (u : used S) : 0≤f S.branch.P := by
    rw [coeff S u]; exact mark_nonneg d (lowAt S u).1 (lowAt S u).2
  have hit (S : Split p) (v : 0<f S.branch.P) : S.Has m := by
    by_contra no
    have reg : d=false → ¬(S.x=m ∧ S.y=m) := fun _ e => no (Or.inl e.1.symm)
    exact no (mark_has S d ((score_spec S d reg) ▸ v))
  have anyPos : ∃ S : Split p, used S ∧ 0<f S.branch.P := by
    by_cases l : loop
    · obtain ⟨S,u,x,y⟩ := l
      exact ⟨S,u,by rw [coeff S u]; simp [mark,x,y]⟩
    · obtain ⟨S,u,h⟩ := minHit
      refine ⟨S,u,?_⟩
      rw [coeff S u,show d=false by simp [d,l]]
      exact mark_simple_pos S (lowAt S u).1 (lowAt S u).2 h
  have momentSame (i j) : reading f (T i)=reading f (T j) :=
    moment_eq d (same i j) (valid _ (ua i)) (valid _ (ub i)) (valid _ (ua j)) (valid _ (ub j))
  have pos (i) : 0<reading f (T i) := by
    obtain ⟨S,⟨j,e|e⟩,h⟩ := anyPos
    · subst S; rw [momentSame i j]
      exact add_pos_of_pos_of_nonneg (mul_pos (T j).A.weight h) (mul_nonneg (T j).B.weight.le (nn _ (ub j)))
    · subst S; rw [momentSame i j]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (T j).A.weight.le (nn _ (ua j))) (mul_pos (T j).B.weight h)
  exact count_from_reading hp hm f T same di hit (fun i => ⟨nn _ (ua i),nn _ (ub i)⟩) pos momentSame

/-- The selection is unchanged up to swapping the two summands. -/
theorem select_positive {p : ℝ} (f : ℝ[X] → ℝ) (I : RealPair p p)
    (na : 0≤f I.A.branch.P) (nb : 0≤f I.B.branch.P)
    (positive : 0<I.A.branch.b*f I.A.branch.P+I.B.branch.b*f I.B.branch.P) :
    ∃ J : RealPair p p, (J=I ∨ J=I.flip) ∧ 0<f J.A.branch.P ∧
      (f J.B.branch.P=0 ∨ f J.A.branch.P≤f J.B.branch.P) :=
  orient f I na nb positive

/-- Fixing the two distinct monic denominators fixes each weight in that order. -/
theorem fixed_pair_weights {p : ℝ} {I J : RealPair p p} (obs : I.obs=J.obs)
    (ne : I.A.branch.P≠I.B.branch.P) (a : I.A.branch.P=J.A.branch.P)
    (b : I.B.branch.P=J.B.branch.P) :
    I.A.branch.b=J.A.branch.b ∧ I.B.branch.b=J.B.branch.b := by
  have e := same_shapes obs ne a b
  exact ⟨congrArg Branch.b e.1,congrArg Branch.b e.2⟩

end SharedPole

theorem real_pairs_repeat_weak {p q : ℝ} (hq : 0<q) (qp : q≤p) (T : Fin 3 → RealPair p q)
    (same : ∀ i j, (T i).obs=(T j).obs) (di : ∀ i, (T i).A.branch.P≠(T i).B.branch.P) :
    ∃ i j, i≠j ∧ (T i).parts=(T j).parts := by
  rcases lt_or_eq_of_le qp with lt|eqn
  · obtain ⟨i,j,ne,a,b⟩ := real_pairs_repeat hq lt T same
    exact ⟨i,j,ne,by unfold RealPair.parts; rw [a,b]⟩
  · subst q; exact SharedPole.real_pairs_repeat hq T same di

end
end ChemProofs.CPERecovery.Global

#print axioms ChemProofs.CPERecovery.Global.SharedPole.real_pairs_repeat
