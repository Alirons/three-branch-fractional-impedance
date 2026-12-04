module

public import ChemProofs.CPEGlobalEndpoints
public import ChemProofs.CPEOcticCount
public import ChemProofs.CPEDoubleCancellationSpacing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The unrealized octic layout is impossible. The remaining layout has a unique weight ray. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Octic
open Collision
open Collision.DoubleCancellation
noncomputable section

private theorem two_slopes {P Q N M T : ℝ} (tm : T≠M) (tn : T≠N)
    (u : Point (N+M-P) (P*N*M)) (v : Point (N+M-Q) (Q*N*M))
    (a : Point (N+T-P) (P*N*T)) (b : Point (M+T-Q) (Q*M*T)) :
    slope (N+M-P) (N+T-P)=P*N ∧ slope (N+M-Q) (M+T-Q)=Q*M := by
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr (show N+T-P≠N+M-P by intro e; apply tm; linarith))
    linear_combination -(chord u a)
  · apply mul_left_cancel₀ (sub_ne_zero.mpr (show M+T-Q≠N+M-Q by intro e; apply tn; linarith))
    linear_combination -(chord v b)

private theorem incompatible_points {P Q N M T : ℝ}
    (hp : 0<P) (pq : P<Q) (hm : 0<M) (mn : M<N) (nt : N<T)
    (u : Point (N+M-P) (P*N*M)) (v : Point (N+M-Q) (Q*N*M))
    (a : Point (N+T-P) (P*N*T)) (b : Point (M+T-Q) (Q*M*T)) : False := by
  let x := N+M-P
  let y := N+M-Q
  let z := N+T-P
  let w := M+T-Q
  have dy : 0<x-y := by dsimp [x,y]; linarith
  have dz : 0<z-w := by dsimp [z,w]; linarith
  obtain ⟨aSlope,bSlope⟩ := two_slopes (mn.trans nt).ne' nt.ne' u v a b
  change slope x z=P*N at aSlope
  change slope y w=Q*M at bSlope
  have half : P/2<M := by linarith only [u.lo,a.hi,nt]
  have bound {b c e f : ℝ} (hb : Point b e) (hc : Point c f) : P<second x b c := by
    by_cases small : P≤18
    · exact small.trans_lt (second_gt_eighteen u hb hc)
    · have big : 3/2<M := by linarith
      have prod : 9/4 < N*M := by
        calc (9/4:ℝ) = (3/2)*(3/2) := by norm_num
             _ < N*(3/2) := mul_lt_mul_of_pos_right (big.trans mn) (by norm_num)
             _ < N*M := mul_lt_mul_of_pos_left big (hm.trans mn)
      nlinarith only [second_gt_value u hb hc,mul_pos hp (sub_pos.mpr prod)]
  have s₁ := step (y:=w) v u
  have s₂ := step (y:=x) b a
  change slope w x-slope y w=(x-y)*second y w x at s₁
  change slope x z-slope w x=(z-w)*second w x z at s₂
  have c₁ : P<second y w x := by
    rw [show second y w x=second x y w by unfold second; ring]
    exact bound v b
  have c₂ : P<second w x z := by
    rw [show second w x z=second x w z by unfold second; ring]
    exact bound b a
  have lower : P*((x-y)+(z-w))<P*N-Q*M := by
    nlinarith only [s₁,s₂,aSlope,bSlope,mul_pos dy (sub_pos.mpr c₁),mul_pos dz (sub_pos.mpr c₂)]
  dsimp only [x,y,z,w] at lower
  nlinarith only [lower,mul_pos (sub_pos.mpr pq) hm,mul_pos hp (sub_pos.mpr pq)]

/-- For p>q and t<n<m, the four physical GL cubics of the other layout cannot coexist. -/
theorem no_other_layout {p q n m t : ℝ} (hq : 0<q) (qp : q<p) (ht : 0<t) (tn : t<n)
    (nm : n<m) (u : admissiblePoles p n m) (v : admissiblePoles q n m)
    (a : admissiblePoles p n t) (b : admissiblePoles q m t) : False :=
  incompatible_points (one_div_pos.mpr (hq.trans qp)) (div_lt_div_of_pos_left (by norm_num : (0:ℝ)<1) hq qp)
    (one_div_pos.mpr ((ht.trans tn).trans nm)) (div_lt_div_of_pos_left (by norm_num : (0:ℝ)<1) (ht.trans tn) nm)
    (div_lt_div_of_pos_left (by norm_num : (0:ℝ)<1) ht tn)
    (point_of_poles (hq.trans qp) (ht.trans tn) ((ht.trans tn).trans nm) u)
    (point_of_poles hq (ht.trans tn) ((ht.trans tn).trans nm) v)
    (point_of_poles (hq.trans qp) (ht.trans tn) ht a)
    (point_of_poles hq ((ht.trans tn).trans nm) ht b)

private theorem ordered_points {P Q N M T : ℝ}
    (hp : 0<P) (pq : P<Q) (hn : 0<N) (nm : N<M) (mt : M<T)
    (u : Point (N+M-P) (P*N*M)) (v : Point (N+M-Q) (Q*N*M))
    (a : Point (N+T-P) (P*N*T)) (b : Point (M+T-Q) (Q*M*T)) :
    N+T-P<M+T-Q := by
  obtain ⟨aSlope,bSlope⟩ := two_slopes mt.ne' (nm.trans mt).ne' u v a b
  by_contra! rev
  have h := secants_increase u b a v (by linarith only [pq]) rev (by linarith only [pq,rev])
  rw [aSlope,bSlope] at h
  nlinarith only [h,mul_pos hp (sub_pos.mpr nm),mul_pos (sub_pos.mpr pq) (hn.trans nm)]

/-- Across every ambiguous octic record the four resistive-branch exponents are all distinct,
    in the order V < U < A < B. The reciprocal negative-pole gap exceeds the positive-pole gap. -/
theorem exponent_order {c x g y p q n m t : ℝ} (hq : 0<q) (qp : q<p)
    (ht : 0<t) (tm : t<m) (mn : m<n)
    (oc : 0<c ∧ c<1) (ox : 0<x ∧ x<1) (og : 0<g ∧ g<1) (oy : 0<y ∧ y<1)
    (ac : Compatible c p n t) (ax : Compatible x p n m)
    (ag : Compatible g q n m) (ay : Compatible y q m t) :
    1/q-1/p<1/m-1/n ∧ g<x ∧ x<c ∧ c<y := by
  have hp := hq.trans qp
  have hm := ht.trans tm
  have hn := hm.trans mn
  have ip := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<1) hq qp
  have im := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<1) hm mn
  have it := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<1) ht tm
  have edge := ordered_points (one_div_pos.mpr hp) ip (one_div_pos.mpr hn) im it
    (point_of_poles hp hn hm ⟨x,ox.1,ox.2,ax⟩) (point_of_poles hq hn hm ⟨g,og.1,og.2,ag⟩)
    (point_of_poles hp hn ht ⟨c,oc.1,oc.2,ac⟩) (point_of_poles hq hm ht ⟨y,oy.1,oy.2,ay⟩)
  have co := coordinate_of_compatible hp hn ht oc.2 ac
  have xo := coordinate_of_compatible hp hn hm ox.2 ax
  have go₀ := coordinate_of_compatible hq hn hm og.2 ag
  have yo := coordinate_of_compatible hq hm ht oy.2 ay
  have ord {a b : ℝ} (ha : a<1) (hb : b<1) (h : 3/(2-a)<3/(2-b)) : a<b := by
    have e := (div_lt_div_iff₀ (show 0<2-a by linarith) (show 0<2-b by linarith)).mp h
    linarith only [e]
  exact ⟨by linarith only [edge],ord og.2 ox.2 (by linarith only [go₀,xo,ip]),
    ord ox.2 oc.2 (by linarith only [xo,co,it]),ord oc.2 oy.2 (by linarith only [co,yo,edge])⟩

theorem only_pair {s : Fin 3 → ℝ} (strict : StrictMono s) (pos : ∀ k, 0<s k)
    {p q a b total : ℝ} (hq : 0<q) (qp : q<p) (ha : 0<a) (hb : 0<b)
    {i j : Slot} (ne : i≠j) (fi : FitsSlot s p q a b total i) (fj : FitsSlot s p q a b total j)
    (pi : physicalOmission s p i.1) (qi : physicalOmission s q i.2)
    (pj : physicalOmission s p j.1) (qj : physicalOmission s q j.2) :
    (i=(0,2) ∧ j=(1,0)) ∨ (j=(0,2) ∧ i=(1,0)) := by
  have no (u : physicalOmission s p 0) (b : physicalOmission s q 1)
      (a : physicalOmission s p 2) (v : physicalOmission s q 0) : False :=
    no_other_layout hq qp (pos 0) (strict (by decide : (0 : Fin 3)<1))
      (strict (by decide : (1 : Fin 3)<2)) u v (swap_negative a) (swap_negative b)
  rcases possible_pairs strict pos hq qp ha hb ne fi fj pi qi pj qj with h|h|h|h
  · obtain ⟨rfl,rfl⟩ := h; exact (no pi qi pj qj).elim
  · obtain ⟨rfl,rfl⟩ := h; exact (no pj qj pi qi).elim
  · exact Or.inl h
  · exact Or.inr h

/-- Exact necessity and sufficiency of all four weights, including their common scale. -/
theorem weight_ray_iff {p q n m t a v u b : ℝ} (hq : 0<q) (qp : q<p)
    (ht : 0<t) (tm : t<m) (mn : m<n) (ha : 0<a) :
    (∀ z : ℝ, a*(z-q)*(z+m)+v*(z-p)*(z+t)=u*(z-q)*(z+t)+b*(z-p)*(z+n)) ↔
    ∃ k : ℝ, 0<k ∧ a=k*((p+t)*(n-t)) ∧ v=k*((q+n)*(m-t)) ∧
      u=k*((p+m)*(n-t)) ∧ b=k*((q+t)*(m-t)) := by
  constructor
  · intro rec
    have ps : (p-q)*(a*(p+m)-u*(p+t))=0 := by linear_combination rec p
    have qs : (q-p)*(v*(q+t)-b*(q+n))=0 := by linear_combination rec q
    have pe := sub_eq_zero.mp ((mul_eq_zero.mp ps).resolve_left (sub_pos.mpr qp).ne')
    have qe := sub_eq_zero.mp ((mul_eq_zero.mp qs).resolve_left (sub_neg.mpr qp).ne)
    have sum : a+v=u+b := by linear_combination (rec 1+rec (-1)-2*rec 0)/2
    let k := a/((p+t)*(n-t))
    have pt := add_pos (hq.trans qp) ht
    have nt := sub_pos.mpr (tm.trans mn)
    have aw : a=k*((p+t)*(n-t)) := (div_mul_cancel₀ _ (mul_pos pt nt).ne').symm
    have uw : u=k*((p+m)*(n-t)) := by
      apply mul_right_cancel₀ pt.ne'
      rw [aw] at pe
      linear_combination -pe
    have balance : v*(n-t)=(u-a)*(q+n) := by linear_combination -qe+(q+n)*sum
    rw [aw,uw] at balance
    have vw : v=k*((q+n)*(m-t)) := by apply mul_right_cancel₀ nt.ne'; linear_combination balance
    refine ⟨k,div_pos ha (mul_pos pt nt),aw,vw,uw,?_⟩
    rw [aw,vw,uw] at sum
    linear_combination -sum
  · rintro ⟨k,_,rfl,rfl,rfl,rfl⟩ z
    ring

open Polynomial
open scoped Polynomial
local instance : Infinite ℝ := Infinite.of_injective (fun k : ℕ => (k : ℝ)) Nat.cast_injective

/-- For the surviving geometry the positive ray is equivalent to equality of the full
    physical impedance, with arbitrary common third branch and arbitrary common baseline. -/
theorem full_exchange_iff {A V U B D : Branch} {p q n m t : ℝ} (d : ℝ)
    (hq : 0<q) (qp : q<p) (ht : 0<t) (tm : t<m) (mn : m<n) (wa : 0<A.b)
    (fa : ∀ z, A.val z=(z-p)*(z+n)*(z+t)) (fv : ∀ z, V.val z=(z-q)*(z+n)*(z+m))
    (fu : ∀ z, U.val z=(z-p)*(z+n)*(z+m)) (fb : ∀ z, B.val z=(z-q)*(z+m)*(z+t)) :
    Same d A V D d U B D ↔ ∃ k : ℝ, 0<k ∧ A.b=k*((p+t)*(n-t)) ∧ V.b=k*((q+n)*(m-t)) ∧
      U.b=k*((p+m)*(n-t)) ∧ B.b=k*((q+t)*(m-t)) := by
  rw [← weight_ray_iff hq qp ht tm mn wa]
  let P := Global.lin p
  let Q := Global.lin q
  let N := Global.lin (-n)
  let M := Global.lin (-m)
  let T := Global.lin (-t)
  let lhs := C A.b*Q*M+C V.b*P*T
  let rhs := C U.b*Q*T+C B.b*P*N
  have splitA : A.P=P*N*T := Global.RealPair.as_poly _ fa
  have splitV : V.P=Q*N*M := Global.RealPair.as_poly _ fv
  have splitU : U.P=P*N*M := Global.RealPair.as_poly _ fu
  have splitB : B.P=Q*M*T := Global.RealPair.as_poly _ fb
  have factor : Global.pairNum A V*(U.P*B.P)-Global.pairNum U B*(A.P*V.P)=
      (lhs-rhs)*(P*Q*N^2*M^2*T) := by
    unfold Global.pairNum lhs rhs
    rw [splitA,splitV,splitU,splitB]
    ring
  constructor
  · intro h
    have records := (Global.same_response h).2
    change Global.pair A V+Global.term D=Global.pair U B+Global.term D at records
    have cross := Global.pair_cross (add_right_cancel records)
    have nz (r : ℝ) : Global.lin r≠0 := (monic_X_sub_C r).ne_zero
    have mass : P*Q*N^2*M^2*T≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz p) (nz q))
      (pow_ne_zero _ (nz (-n)))) (pow_ne_zero _ (nz (-m)))) (nz (-t))
    have red := sub_eq_zero.mp ((mul_eq_zero.mp (factor.symm.trans (sub_eq_zero.mpr cross))).resolve_right mass)
    intro z
    simpa [lhs,rhs,P,Q,N,M,T,Global.lin] using congrArg (fun f : ℝ[X] => f.eval z) red
  · intro h
    have red : lhs=rhs := by
      apply Polynomial.funext
      intro z
      simpa [lhs,rhs,P,Q,N,M,T,Global.lin] using h z
    have pol := sub_eq_zero.mp (factor.trans (by rw [red,sub_self,zero_mul]))
    unfold Global.pairNum at pol
    unfold Same num den
    linear_combination (X^2*D.P^2)*pol

end
end ChemProofs.CPERecovery.Octic
