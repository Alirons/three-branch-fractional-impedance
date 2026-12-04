module

public import ChemProofs.CPEOcticReduction
public import ChemProofs.CPEOcticOnlyPair
public import ChemProofs.CPEOcticParameters
public import ChemProofs.CPEDoubleCancellationImpedance
import Mathlib.Tactic.LinearCombination

/-! A necessary and sufficient test for two physical realizations of a full octic record. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic.Observation
open Polynomial
open scoped Polynomial
open Collision
noncomputable section

abbrev Factors (A : Branch) (p j k : ℝ) : Prop :=
  ∀ z, A.val z=(z-p)*(z+j)*(z+k)

private theorem swap_factors {A : Branch} {p j k : ℝ} (h : Factors A p j k) :
    Factors A p k j := fun z => by rw [h]; ring

def Ray (A V U B : Branch) (p q n m t : ℝ) : Prop :=
  ∃ k : ℝ, 0<k ∧ A.b=k*((p+t)*(n-t)) ∧ V.b=k*((q+n)*(m-t)) ∧
    U.b=k*((p+m)*(n-t)) ∧ B.b=k*((q+t)*(m-t))

/-- A test on the component parameters. The exponents on the two high-pole branches
    determine every pole in the test, with no freely chosen negative pole. -/
def Generated (A V U B : Branch) (p q : ℝ) : Prop :=
  let c := A.a
  let x := U.a
  let n := Pencil.n c x
  let m := Pencil.m c x
  let t := Pencil.t c x
  Pencil.delta c x<0 ∧ 0<Pencil.K c x ∧ 0<Pencil.disc c x ∧ 0<Pencil.V c x ∧
    Pencil.p c x=p ∧ Pencil.q c x=q ∧ Pencil.g c x=V.a ∧ Pencil.y c x=B.a ∧
    Pencil.residual c x=0 ∧ 0<t ∧ t<m ∧ m<n ∧
    Factors A p n t ∧ Factors V q n m ∧ Factors U p n m ∧ Factors B q m t ∧
    Ray A V U B p q n m t

private theorem same_record {A B D U V W : Branch} {d e : ℝ} {N Q : ℝ[X]}
    (o : Record d A B D N Q) (h : Same d A B D e U V W) : Record e U V W N Q := by
  refine ⟨o.monic,o.degree,o.reduced,?_⟩
  apply mul_right_cancel₀ (show den A B D ≠ 0 from
    ((CoprimeCubics.cubic_monic A).mul ((CoprimeCubics.cubic_monic B).mul
      (CoprimeCubics.cubic_monic D))).ne_zero)
  unfold Same at h
  linear_combination den U V W * o.represents - Q * h

private theorem same_quintic {A B U V D : Branch} {d p q : ℝ} {N Q : ℝ[X]}
    {l : Layout A B p q} {j : Layout U V p q} (a : Reduced l d D N Q) (b : Reduced j d D N Q) :
    Global.lin (-l.shared)*Global.lin (-l.extraA)*Global.lin (-l.extraB) =
      Global.lin (-j.shared)*Global.lin (-j.extraA)*Global.lin (-j.extraB) ∧
      l.quadratic=j.quadratic := by
  have de := mul_left_cancel₀ (CoprimeCubics.cubic_monic D).ne_zero
    (a.denominator.symm.trans b.denominator)
  have nu := add_left_cancel (a.numerator.symm.trans b.numerator)
  have eqn := mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R:=ℝ))) nu
  rw [de] at eqn
  exact ⟨mul_left_cancel₀ (mul_ne_zero (monic_X_sub_C p).ne_zero (monic_X_sub_C q).ne_zero) de,
    mul_right_cancel₀ (CoprimeCubics.cubic_monic D).ne_zero (add_right_cancel eqn)⟩

private theorem two_roots {a b u v : ℝ}
    (eqn : Global.lin (-a)*Global.lin (-b)=Global.lin (-u)*Global.lin (-v)) :
    (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
  have values (z : ℝ) : (z+a)*(z+b)=(z+u)*(z+v) := by
    simpa [Global.lin] using congrArg (fun f : ℝ[X] => f.eval z) eqn
  have sum : a+b=u+v := by linear_combination values 1-values 0
  have root : (u-a)*(v-a)=0 := by linear_combination -(values (-a))
  rcases mul_eq_zero.mp root with h|h
  · exact Or.inl ⟨by linarith,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

private theorem tails {r a b u v : ℝ}
    (eqn : Global.lin (-r)*Global.lin (-a)*Global.lin (-b) =
      Global.lin (-r)*Global.lin (-u)*Global.lin (-v)) :
    (a=u ∧ b=v) ∨ (a=v ∧ b=u) :=
  two_roots (mul_left_cancel₀ (monic_X_sub_C (-r)).ne_zero
    (show Global.lin (-r)*(Global.lin (-a)*Global.lin (-b)) =
      Global.lin (-r)*(Global.lin (-u)*Global.lin (-v)) by simpa only [mul_assoc] using eqn))

private theorem three_roots {r a b s u v : ℝ}
    (h : Global.lin (-r)*Global.lin (-a)*Global.lin (-b) =
      Global.lin (-s)*Global.lin (-u)*Global.lin (-v)) :
    (s=r ∧ ((a=u ∧ b=v) ∨ (a=v ∧ b=u))) ∨
    (s=a ∧ ((r=u ∧ b=v) ∨ (r=v ∧ b=u))) ∨
    (s=b ∧ ((r=u ∧ a=v) ∨ (r=v ∧ a=u))) := by
  have eqn := congrArg (fun f : ℝ[X] => f.eval (-s)) h
  have root : (-s+r)*(-s+a)*(-s+b)=0 := by simpa [Global.lin] using eqn
  rcases mul_eq_zero.mp root with h₁|h₃
  · rcases mul_eq_zero.mp h₁ with h₁|h₂
    · have sr : s=r := by linarith
      subst s
      exact Or.inl ⟨rfl,tails h⟩
    · have sa : s=a := by linarith
      subst s
      exact Or.inr (Or.inl ⟨rfl,tails (r:=a) (by simpa only [mul_assoc,mul_left_comm,mul_comm] using h)⟩)
  · have sb : s=b := by linarith
    subst s
    exact Or.inr (Or.inr ⟨rfl,tails (r:=b) (by simpa only [mul_assoc,mul_left_comm,mul_comm] using h)⟩)

private def Layout.asPair {A B : Branch} {p q : ℝ} (l : Layout A B p q)
    (wa : 0<A.b) (wb : 0<B.b) : Global.RealPair p q :=
  ⟨⟨A,l.shared,l.extraA,l.hs,l.ha,wa,l.left⟩,⟨B,l.shared,l.extraB,l.hs,l.hb,wb,l.right⟩⟩

private theorem incompatible_swap {A B U V : Branch} {p q r a b : ℝ}
    (hq : 0<q) (qp : q<p) (hr : 0<r) (ha : 0<a) (hb : 0<b) (ne : a≠b)
    (left : Factors A p r a) (right : Factors B q r b)
    (left' : Factors U p r b) (right' : Factors V q r a) : False := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact excludes_crossed_with_common_pair hq qp hr ha h (admissiblePoles_of_factor _ left)
      (admissiblePoles_of_factor _ right') (admissiblePoles_of_factor _ right)
  · exact excludes_crossed_with_common_pair hq qp hr hb h (admissiblePoles_of_factor _ left')
      (admissiblePoles_of_factor _ right) (admissiblePoles_of_factor _ right')

private theorem generate_cycle {A V U B D : Branch} {d p q n m t : ℝ}
    (hq : 0<q) (qp : q<p) (hn : 0<n) (hm : 0<m) (ht : 0<t) (nt : n≠t)
    (wa : 0<A.b) (wv : 0<V.b)
    (fa : Factors A p n t) (fv : Factors V q n m) (fu : Factors U p n m) (fb : Factors B q m t)
    (same : Same d A V D d U B D)
    (quadEq : ∀ z : ℝ, A.b*(z-q)*(z+m)+V.b*(z-p)*(z+t) =
      U.b*(z-q)*(z+t)+B.b*(z-p)*(z+n)) : Generated A V U B p q := by
  have u := admissiblePoles_of_factor _ fu
  have v := admissiblePoles_of_factor _ fv
  have a := admissiblePoles_of_factor _ fa
  have b := admissiblePoles_of_factor _ fb
  have tn : t<n := lt_of_not_ge (fun bad =>
    excludes_crossed_with_common_pair hq qp hm hn (lt_of_le_of_ne bad nt)
      (swap_negative u) (swap_negative v) b)
  have pe : A.b*(p+m)=U.b*(p+t) := by
    apply mul_left_cancel₀ (sub_pos.mpr qp).ne'
    linear_combination quadEq p
  have qe : V.b*(q+t)=B.b*(q+n) := by
    apply mul_left_cancel₀ (sub_neg.mpr qp).ne
    linear_combination quadEq q
  have sum : A.b+V.b=U.b+B.b := by linear_combination (quadEq 1+quadEq (-1)-2*quadEq 0)/2
  have bw : B.b<V.b := by
    by_contra! bad
    nlinarith only [qe,mul_pos wv (sub_pos.mpr tn),
      mul_nonneg (sub_nonneg.mpr bad) (add_pos hq hn).le]
  have aw : A.b<U.b := by linarith only [sum,bw]
  have tm : t<m := by
    by_contra! bad
    nlinarith only [pe,mul_pos (sub_pos.mpr aw) (add_pos (hq.trans qp) ht),
      mul_nonneg wa.le (sub_nonneg.mpr bad)]
  have mn : m<n := by
    rcases lt_trichotomy m n with yes|eqn|no
    · exact yes
    · subst m
      exact False.elim (incompatible_swap hq qp hn ht hn tn.ne fa fv fu fb)
    · exact False.elim (no_other_layout hq qp ht tn no u v a b)
  have compatA := compatible_of_factor _ fa
  have compatU := compatible_of_factor _ fu
  have compatV := compatible_of_factor _ fv
  have compatB := compatible_of_factor _ fb
  have yPos : 0<Collision.v B.a := B.coeffs.1
  obtain ⟨dd,hk,disc,hV,hp,hn',ht',hm',hg,hq',hy,zero⟩ :=
    Pencil.inverse U.ha U.ha' V.ha' hq qp ht tm mn compatA compatU compatV compatB yPos
  unfold Generated
  dsimp only
  rw [hn',hm',ht']
  exact ⟨dd,hk,disc,hV,hp,hq',hg,hy,zero,ht,tm,mn,fa,fv,fu,fb,
    (full_exchange_iff d hq qp ht tm mn wa fa fv fu fb).mp same⟩

private theorem classify {A V U B D : Branch} {d p q : ℝ} {N Q : ℝ[X]}
    (hq : 0<q) (qp : q<p) (wa : 0<A.b) (wv : 0<V.b) (wu : 0<U.b) (wb : 0<B.b)
    (l : Layout A V p q) (j : Layout U B p q) (ol : Reduced l d D N Q) (oj : Reduced j d D N Q)
    (same : Same d A V D d U B D) (ne : bag A V D≠bag U B D) :
    Generated A V U B p q ∨ Generated U B A V p q := by
  let I := l.asPair wa wv
  let J := j.asPair wu wb
  have resp := (Global.same_response same).2
  change Global.pair A V+Global.term D=Global.pair U B+Global.term D at resp
  have agree : I.obs=J.obs := add_right_cancel resp
  have diff (h : I.Equiv J) : False := by
    obtain ⟨ea,eb⟩ := h
    change A=U at ea
    change V=B at eb
    exact ne (by rw [ea,eb])
  have leftSame {k t : ℝ} (hk : 0<k) (ht : 0<t) (a : Factors A p k t) (u : Factors U p k t) :
      False := diff (Global.RealPair.same_first_shape (I:=I) (J:=J) (hq.trans qp) hq qp.ne' agree hk ht a u)
  have rightSame {k t : ℝ} (hk : 0<k) (ht : 0<t) (v : Factors V q k t) (b : Factors B q k t) :
      False := by
    have e := Global.RealPair.same_first_shape (I:=I.flip) (J:=J.flip) hq (hq.trans qp) qp.ne
      (I.flip_obs.trans (agree.trans J.flip_obs.symm)) hk ht v b
    exact diff ⟨e.2,e.1⟩
  have distinctI := l.distinct_extras ol.coprime
  have distinctJ := j.distinct_extras oj.coprime
  obtain ⟨negatives,numerators⟩ := same_quintic ol oj
  have mass (z : ℝ) := congrArg (fun f : ℝ[X] => f.eval z) numerators
  simp only [Layout.eval_quadratic] at mass
  rcases three_roots negatives with ⟨sr,⟨au,bv⟩|⟨av,bu⟩⟩|⟨sa,⟨ru,bv⟩|⟨rv,bu⟩⟩|⟨sb,⟨ru,av⟩|⟨rv,au⟩⟩
  · exact (leftSame l.hs l.ha l.left (by simpa only [sr,← au] using j.left)).elim
  · exact (incompatible_swap hq qp l.hs l.ha l.hb distinctI l.left l.right
      (by simpa only [sr,← bu] using j.left) (by simpa only [sr,← av] using j.right)).elim
  · exact (leftSame l.hs l.ha l.left (by simpa only [sa,← ru] using swap_factors j.left)).elim
  · exact Or.inr (generate_cycle hq qp l.ha l.hs l.hb distinctI wu wb
      (by simpa only [sa,← bu] using j.left) (by simpa only [sa,← rv] using j.right)
      (swap_factors l.left) l.right (Eq.symm same)
      (fun z => by simpa only [← bu,← rv] using (mass z).symm))
  · exact Or.inl (generate_cycle hq qp l.hs l.hb l.ha (by simpa only [ru,av] using distinctJ)
      wa wv l.left l.right (by simpa only [sb,← ru] using swap_factors j.left)
      (by simpa only [sb,← av] using j.right) same
      (fun z => by simpa only [← ru,← av] using mass z))
  · exact (rightSame l.hs l.hb l.right (by simpa only [sb,← rv] using swap_factors j.right)).elim

theorem different_of_factors {A V U B D : Branch} {p q n m t : ℝ}
    (hq : 0<q) (qp : q<p) (ht : 0<t) (tm : t<m) (mn : m<n) (ha : 0<A.h) (hd : D.h=0)
    (fa : Factors A p n t) (fu : Factors U p n m) (fb : Factors B q m t) :
    bag A V D ≠ bag U B D := by
  intro h
  have mem := h ▸ (show A ∈ bag A V D by simp [bag])
  have choices : A=U ∨ A=B ∨ A=D := by simpa [bag,or_assoc] using mem
  rcases choices with eqn|eqn|eqn
  · have z : A.val (-t)=0 := by rw [fa]; ring
    rw [eqn,fu] at z
    exact (mul_ne_zero (mul_ne_zero (by linarith : -t-p≠0) (by linarith : -t+n≠0))
      (by linarith : -t+m≠0)) z
  · have z : A.val p=0 := by rw [fa]; ring
    rw [eqn,fb] at z
    exact (mul_ne_zero (mul_ne_zero (sub_pos.mpr qp).ne' (by linarith : p+m≠0))
      (by linarith : p+t≠0)) z
  · exact ha.ne' ((congrArg Branch.h eqn).trans hd)

private theorem generated_sound {A V U B D : Branch} {d p q : ℝ}
    (hq : 0<q) (qp : q<p) (ha : 0<A.h) (wa : 0<A.b) (hd : D.h=0)
    (g : Generated A V U B p q) : Same d A V D d U B D ∧ bag A V D≠bag U B D := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ht,tm,mn,fa,fv,fu,fb,ray⟩ := g
  exact ⟨(full_exchange_iff d hq qp ht tm mn wa fa fv fu fb).mpr ray,
    different_of_factors hq qp ht tm mn ha hd fa fu fb⟩

/-- The input is any physical circuit with a reduced *full* degree-eight measurement.
    Label the two resistive branches in each circuit by decreasing positive pole.
    This iff tests the two circuits in either order, including when the measured
    denominator has a repeated negative root. -/
theorem ambiguity_iff {A V D U B W : Branch} {d e : ℝ} {N Q : ℝ[X]}
    (I : Global.Physical A V D) (J : Global.Physical U B W)
    (hi : I.poles.q<I.poles.p) (hj : J.poles.q<J.poles.p) (o : Record d A V D N Q) :
    (Same d A V D e U B W ∧ bag A V D≠bag U B W) ↔
    (d=e ∧ D=W ∧ (Generated A V U B I.poles.p I.poles.q ∨
      Generated U B A V I.poles.p I.poles.q)) := by
  constructor
  · rintro ⟨same,ne⟩
    obtain ⟨de,dw,pp,qq⟩ := Global.ordered_alignment I J hi hj same
    subst e
    subst W
    obtain ⟨l,ol⟩ := octic_to_quintic I o
    have other : ∃ j : Layout U B I.poles.p I.poles.q, Reduced j d D N Q := by
      rw [pp,qq]
      exact octic_to_quintic J (same_record o same)
    obtain ⟨j,oj⟩ := other
    exact ⟨rfl,rfl,classify I.poles.hq hi I.wa I.wb J.wa J.wb l j ol oj same ne⟩
  · rintro ⟨de,dw,h⟩
    subst e
    subst W
    rcases h with h|h
    · exact generated_sound I.poles.hq hi I.ha I.wa I.hd h
    · obtain ⟨eqn,ne⟩ := generated_sound (d:=d) I.poles.hq hi J.ha J.wa I.hd h
      exact ⟨Eq.symm eqn,Ne.symm ne⟩

end
end ChemProofs.CPERecovery.Octic.Observation
