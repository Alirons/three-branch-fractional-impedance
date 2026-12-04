module

public import ChemProofs.CPEPoleGeometry
import Mathlib.Tactic.LinearCombination

/-! Recovery by exclusive real poles and Hermite interpolation. Identities are
cross-multiplied polynomial identities, also at an exactly cancelled pole. -/

@[expose] public section

namespace ChemProofs.CPERecovery

open Polynomial
open scoped Polynomial

noncomputable section

def den (A B D : Branch) : ℝ[X] := A.P * (B.P * D.P)
def num (A B D : Branch) : ℝ[X] :=
  C A.b * (B.P * D.P) + A.P * (C B.b * D.P + C D.b * B.P)

def Same (d : ℝ) (A B D : Branch) (e : ℝ) (U V W : Branch) : Prop :=
  (C d * den A B D + X^2 * num A B D) * den U V W =
  (C e * den U V W + X^2 * num U V W) * den A B D

def Fits (A B D U V W : Branch) : Prop :=
  num A B D * den U V W = num U V W * den A B D

def bag (A B D : Branch) : Multiset Branch :=
  {A} + {B} + {D}

private theorem zero_regular (A : Branch) : A.P.eval 0 ≠ 0 := by
  simpa [Branch.eval_P, Branch.val] using (neg_ne_zero.mpr A.w_pos.ne')

theorem baseline {d e : ℝ} {A B D U V W : Branch} (H : Same d A B D e U V W) :
    d = e ∧ Fits A B D U V W := by
  unfold Same at H
  have at0 := congrArg (fun f : ℝ[X] => f.eval 0) H
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_pow (by decide : 2 ≠ 0),
    zero_mul, add_zero] at at0
  have regular (I J K : Branch) : (den I J K).eval 0 ≠ 0 := by
    simpa [den] using mul_ne_zero (zero_regular I) (mul_ne_zero (zero_regular J) (zero_regular K))
  have hde : d = e := by
    apply mul_right_cancel₀ (mul_ne_zero (regular A B D) (regular U V W))
    linear_combination at0
  subst e
  refine ⟨rfl, ?_⟩
  unfold Fits
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℝ)))
  linear_combination H

private theorem rotate {A B D U V W : Branch} (h : Fits A B D U V W) :
    Fits B D A V W U := by
  unfold Fits den num at *
  linear_combination h

/-- Quantities invariant under reordering the three branches. -/
structure Reordered (A B D U V W : Branch) : Prop where
  sameBag : bag A B D = bag U V W
  sameDen : den A B D = den U V W
  sameNum : num A B D = num U V W
  sameMassProduct : A.b*(B.b*D.b) = U.b*(V.b*W.b)

private theorem arrange {A B D : Branch} {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hs : 0 < s) (qp : q < p) (ps : p < s)
    (atP : A.val p = 0 ∨ B.val p = 0 ∨ D.val p = 0)
    (atQ : A.val q = 0 ∨ B.val q = 0 ∨ D.val q = 0)
    (atS : A.val s = 0 ∨ B.val s = 0 ∨ D.val s = 0) :
    ∃ I J K : Branch, I.val p = 0 ∧ J.val q = 0 ∧ K.val s = 0 ∧ Reordered A B D I J K := by
  have pq (I : Branch) (i : I.val p = 0) (j : I.val q = 0) : False :=
    qp.ne' (I.positive_unique hp hq i j)
  have prs (I : Branch) (i : I.val p = 0) (j : I.val s = 0) : False :=
    ps.ne (I.positive_unique hp hs i j)
  have qs (I : Branch) (i : I.val q = 0) (j : I.val s = 0) : False :=
    (qp.trans ps).ne (I.positive_unique hq hs i j)
  rcases atP with i | i | i <;> rcases atQ with j | j | j <;> rcases atS with k | k | k
  all_goals first
    | exact (pq _ i j).elim
    | exact (prs _ i k).elim
    | exact (qs _ j k).elim
    | exact ⟨_,_,_,i,j,k,⟨by unfold bag; ac_rfl, by unfold den; ring,
        by unfold num; ring, by ring⟩⟩

theorem cover {A B D U V W : Branch} {z : ℝ} (h : Fits A B D U V W)
    (hb : A.b ≠ 0) (ha : A.val z = 0) (hc : B.val z ≠ 0) (hd : D.val z ≠ 0) :
    U.val z = 0 ∨ V.val z = 0 ∨ W.val z = 0 := by
  have he := congrArg (fun f : ℝ[X] => f.eval z) h
  simp only [num, den, eval_add, eval_mul, eval_C, Branch.eval_P, ha, zero_mul,
    add_zero, mul_zero] at he
  have hn := mul_ne_zero hb (mul_ne_zero hc hd)
  simpa only [mul_eq_zero] using (mul_eq_zero.mp he).resolve_left hn

theorem residue_core {P Q S T R K : ℝ[X]} {b c z : ℝ}
    (hp : P.eval z = 0) (hq : Q.eval z = 0) (hs : S.eval z ≠ 0) (ht : T.eval z ≠ 0)
    (h : (C b*S+P*R)*(Q*T) = (C c*T+Q*K)*(P*S)) :
    b * Q.derivative.eval z = c * P.derivative.eval z := by
  have eqn := congrArg (fun f : ℝ[X] => f.derivative.eval z) h
  simp only [derivative_mul, eval_add, eval_mul, eval_C, hp, hq,
    zero_mul, mul_zero, zero_add, add_zero] at eqn
  apply mul_right_cancel₀ (mul_ne_zero hs ht)
  linear_combination eqn

/-- At a pole exclusive to the first branch of each realization, the residues agree. -/
theorem exclusive_residue {A B D U V W : Branch} {z : ℝ} (h : Fits A B D U V W)
    (ha : A.val z = 0) (hu : U.val z = 0) (hb : B.val z ≠ 0) (hd : D.val z ≠ 0)
    (hv : V.val z ≠ 0) (hw : W.val z ≠ 0) :
    A.b * U.slope z = U.b * A.slope z := by
  rw [← A.slope_P, ← U.slope_P]
  apply residue_core (P := A.P) (Q := U.P) (S := B.P*D.P) (T := V.P*W.P)
    (R := C B.b*D.P+C D.b*B.P) (K := C V.b*W.P+C W.b*V.P)
  · simpa [Branch.eval_P] using ha
  · simpa [Branch.eval_P] using hu
  · simpa [Branch.eval_P] using mul_ne_zero hb hd
  · simpa [Branch.eval_P] using mul_ne_zero hv hw
  · exact h

/-- A cubic with two distinct double zeros vanishes identically. -/
theorem cubic_hermite {a b c d p m : ℝ} (hd : p ≠ m)
    (fp : a*p^3+b*p^2+c*p+d = 0) (fm : a*m^3+b*m^2+c*m+d = 0)
    (dp : 3*a*p^2+2*b*p+c = 0) (dm : 3*a*m^2+2*b*m+c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have neq := sub_ne_zero.mpr hd
  have s : (p-m)*(a*(p^2+p*m+m^2)+b*(p+m)+c) = 0 := by linear_combination fp-fm
  have s' := (mul_eq_zero.mp s).resolve_left neq
  have t : a*(p-m)^2 = 0 := by linear_combination dp+dm-2*s'
  have az := (mul_eq_zero.mp t).resolve_right (pow_ne_zero 2 neq)
  subst a
  have u : (2*b)*(p-m) = 0 := by linear_combination dp-dm
  have bz : b = 0 := by linarith [(mul_eq_zero.mp u).resolve_right neq]
  subst b
  simp_all

/-- Direct reconstruction of a hidden third root from the residues of the
normalized transfer at the two exclusive simple poles of its branch. -/
theorem hidden_root_from_residues {x y t b u v : ℝ} (hxy : x ≠ y) (hb : b ≠ 0)
    (hx : b = u*(x-y)*(x-t)) (hy : b = v*(y-x)*(y-t)) :
    u+v ≠ 0 ∧ t = (u*x+v*y)/(u+v) := by
  have hz : (x-y)*(u*(x-t)+v*(y-t)) = 0 := by linear_combination hy-hx
  have balance := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hxy)
  have ne : u+v ≠ 0 := by
    intro he
    have z : u*(x-y) = 0 := by linear_combination balance-(y-t)*he
    have zu := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hxy)
    exact hb (by simpa [zu] using hx)
  refine ⟨ne,(eq_div_iff ne).2 ?_⟩
  linear_combination -balance

theorem jets {A U : Branch} {p m : ℝ} (hn : p ≠ m) (hb : A.b ≠ 0)
    (fp : A.b*U.val p = U.b*A.val p) (fm : A.b*U.val m = U.b*A.val m)
    (dp : A.b*U.slope p = U.b*A.slope p) (dm : A.b*U.slope m = U.b*A.slope m) :
    A = U := by
  unfold Branch.val at fp fm
  unfold Branch.slope at dp dm
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cubic_hermite (a := A.b-U.b) (b := A.b*U.e-U.b*A.e)
    (c := U.b*A.v-A.b*U.v) (d := U.b*A.w-A.b*U.w) hn
    (by linear_combination fp) (by linear_combination fm)
    (by linear_combination dp) (by linear_combination dm)
  have bb := sub_eq_zero.mp h₁
  rw [← bb] at h₂ h₃ h₄
  have ee := mul_left_cancel₀ hb (sub_eq_zero.mp h₂)
  have vv := mul_left_cancel₀ hb (sub_eq_zero.mp h₃)
  have ww := mul_left_cancel₀ hb (sub_eq_zero.mp h₄)
  have id₁ := A.coeffs.2.2.1
  have id₂ := U.coeffs.2.2.1
  rw [← vv, ← ww] at id₂
  have aa : A.a = U.a := mul_right_cancel₀ A.coeffs.1.ne' (id₁.symm.trans id₂)
  apply Branch.ext aa _ bb
  unfold Branch.e at ee
  linarith

private theorem exclusive_pair {A B D U V W : Branch} {p m : ℝ} (h : Fits A B D U V W)
    (hne : p ≠ m) (hw : A.b ≠ 0)
    (ap : A.val p = 0) (up : U.val p = 0) (bp : B.val p ≠ 0) (dp : D.val p ≠ 0)
    (vp : V.val p ≠ 0) (wp : W.val p ≠ 0) (am : A.val m = 0) (um : U.val m = 0)
    (bm : B.val m ≠ 0) (dm : D.val m ≠ 0) (vm : V.val m ≠ 0) (wm : W.val m ≠ 0) :
    A = U :=
  jets hne hw (by rw [ap, up]; ring) (by rw [am, um]; ring)
    (exclusive_residue h ap up bp dp vp wp) (exclusive_residue h am um bm dm vm wm)

/-- An isolated weighted cubic determines the exponent, shift, and weight. -/
theorem Branch.eq_of_weighted_denominator {D W : Branch} (hb : D.b ≠ 0)
    (prop : C D.b * W.P = C W.b * D.P) : D = W := by
  have f (x : ℝ) : D.b*W.val x = W.b*D.val x := by
    simpa [Branch.eval_P] using congrArg (fun q : ℝ[X] => q.eval x) prop
  have g (x : ℝ) : D.b*W.slope x = W.b*D.slope x := by
    simpa [derivative_mul, Branch.slope_P] using congrArg (fun q : ℝ[X] => q.derivative.eval x) prop
  exact jets (by norm_num : (0:ℝ) ≠ 1) hb (f 0) (f 1) (g 0) (g 1)

private theorem last_branch {A B D W : Branch} (h : Fits A B D A B W) (hb : D.b ≠ 0) :
    D = W := by
  have nonzero (I : Branch) : I.P ≠ 0 := by
    intro hz
    exact zero_regular I (by simp [hz])
  apply Branch.eq_of_weighted_denominator hb
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (nonzero A) (nonzero B)))
  unfold Fits num den at h
  linear_combination h


/-- Four single-branch exclusions suffice, wherever the five real poles lie.
Each exclusion can be tested with the one-variable GL pairing equation. -/
structure Separation (p q s n m : ℝ) : Prop where
  ordered : 0 < p ∧ 0 < q ∧ 0 < s ∧ q < p ∧ p < s ∧ 0 < n ∧ 0 < m
  skipPNegM : ∀ I : Branch, I.val p = 0 → I.val (-m) ≠ 0
  skipSNegN : ∀ I : Branch, I.val s = 0 → I.val (-n) ≠ 0
  skipSNegM : ∀ I : Branch, I.val s = 0 → I.val (-m) ≠ 0
  skipQBoth : ∀ I : Branch, I.val q = 0 → I.val (-m) = 0 → I.val (-n) ≠ 0

theorem separated_windows {p q s n m : ℝ} (hp : Branch.Band 3492 3493 p)
    (hq : Branch.Band 2678 2679 q) (hs : Branch.Band 6502 6503 s)
    (hn : Branch.Band 5367 5368 n) (hm : Branch.Band 3025 3026 m) : Separation p q s n m := by
  refine ⟨⟨by linarith [hp.1],by linarith [hq.1],by linarith [hs.1],by linarith [hq.2,hp.1],
    by linarith [hp.2,hs.1],by linarith [hn.1],by linarith [hm.1]⟩,?_,?_,?_,?_⟩
  · exact fun I => I.exclude_cross hp hm
  · exact fun I => I.exclude_large hs ⟨by linarith [hn.1],hn.2⟩
  · exact fun I => I.exclude_large hs ⟨hm.1,by linarith [hm.2]⟩
  · exact fun I => I.exclude_both hq hn hm

/-- Root locations of the reference branches, with no constraints on their other poles. -/
structure Pattern (A B D : Branch) where
  p : ℝ
  q : ℝ
  s : ℝ
  n : ℝ
  m : ℝ
  rules : Separation p q s n m
  ap : A.val p = 0
  bq : B.val q = 0
  ds : D.val s = 0
  an : A.val (-n) = 0
  bm : B.val (-m) = 0

namespace Pattern

variable {A B D : Branch} (g : Pattern A B D)

private theorem apart (I : Branch) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hn : x ≠ y) (hz : I.val y = 0) : I.val x ≠ 0 :=
  fun h => hn (I.positive_unique hx hy h hz)

private theorem positive_others {I J K : Branch} (hi : I.val g.p = 0)
    (hj : J.val g.q = 0) (hk : K.val g.s = 0) :
    (J.val g.p ≠ 0 ∧ K.val g.p ≠ 0) ∧ (K.val g.q ≠ 0 ∧ I.val g.q ≠ 0) ∧
    (I.val g.s ≠ 0 ∧ J.val g.s ≠ 0) := by
  obtain ⟨p,q,s,qp,ps,_,_⟩ := g.rules.ordered
  exact ⟨⟨apart J p q qp.ne' hj, apart K p s ps.ne hk⟩,
    ⟨apart K q s (qp.trans ps).ne hk, apart I q p qp.ne hi⟩,
    ⟨apart I s p ps.ne' hi, apart J s q (qp.trans ps).ne' hj⟩⟩

private theorem no_mixed {I J K : Branch} (hi : I.val g.p = 0) (hk : K.val g.s = 0)
    (hj : J.val g.q = 0) (hm : J.val (-g.m) = 0) :
    (J.val (-g.n) ≠ 0 ∧ K.val (-g.n) ≠ 0) ∧
    (K.val (-g.m) ≠ 0 ∧ I.val (-g.m) ≠ 0) := by
  exact ⟨⟨g.rules.skipQBoth J hj hm, g.rules.skipSNegN K hk⟩,
         ⟨g.rules.skipSNegM K hk, g.rules.skipPNegM I hi⟩⟩

private theorem cover_pos {U V W : Branch} (h : Fits A B D U V W)
    (a : A.b ≠ 0) (b : B.b ≠ 0) (d : D.b ≠ 0) :
    (U.val g.p = 0 ∨ V.val g.p = 0 ∨ W.val g.p = 0) ∧
    (U.val g.q = 0 ∨ V.val g.q = 0 ∨ W.val g.q = 0) ∧
    (U.val g.s = 0 ∨ V.val g.s = 0 ∨ W.val g.s = 0) := by
  obtain ⟨hp,hq,hs⟩ := g.positive_others g.ap g.bq g.ds
  have p := cover h a g.ap hp.1 hp.2
  have q := cover (rotate h) b g.bq hq.1 hq.2
  have s := cover (rotate (rotate h)) d g.ds hs.1 hs.2
  exact ⟨p, q.elim (fun t => Or.inr (Or.inl t)) (fun t => t.elim
    (fun i => Or.inr (Or.inr i)) Or.inl), s.elim (fun t => Or.inr (Or.inr t))
    (fun t => t.elim Or.inl (fun i => Or.inr (Or.inl i)))⟩

private theorem ordered {U V W : Branch} (h : Fits A B D U V W)
    (a : A.b ≠ 0) (b : B.b ≠ 0) (d : D.b ≠ 0)
    (up : U.val g.p = 0) (vq : V.val g.q = 0) (ws : W.val g.s = 0) :
    bag A B D = bag U V W := by
  obtain ⟨hp,hq,_⟩ := g.positive_others g.ap g.bq g.ds
  obtain ⟨kp,kq,_⟩ := g.positive_others up vq ws
  obtain ⟨hn,hm⟩ := g.no_mixed g.ap g.ds g.bq g.bm
  have atM := cover (rotate h) b g.bm hm.1 hm.2
  have wm := g.rules.skipSNegM W ws
  have um := g.rules.skipPNegM U up
  have vm : V.val (-g.m) = 0 := atM.resolve_right (fun h => h.elim wm um)
  obtain ⟨kn,km⟩ := g.no_mixed up ws vq vm
  have atN := cover h a g.an hn.1 hn.2
  have un : U.val (-g.n) = 0 := atN.resolve_right (fun h => h.elim kn.1 kn.2)
  obtain ⟨pp,qq,_,_,_,nn,mm⟩ := g.rules.ordered
  have au := exclusive_pair h (by linarith : g.p ≠ -g.n) a g.ap up hp.1 hp.2 kp.1 kp.2
    g.an un hn.1 hn.2 kn.1 kn.2
  have bv := exclusive_pair (rotate h) (by linarith : g.q ≠ -g.m) b g.bq vq
    hq.1 hq.2 kq.1 kq.2 g.bm vm hm.1 hm.2 km.1 km.2
  subst U
  subst V
  rw [last_branch h d]

include g in
/-- Both the Ohmic baseline and the entire multiset of exponent/shift/weight
triples are uniquely determined. The comparison has no pole-window restrictions. -/
theorem identifiable {d e : ℝ} {U V W : Branch} (a : A.b ≠ 0) (b : B.b ≠ 0)
    (c : D.b ≠ 0) (H : Same d A B D e U V W) : d = e ∧ bag A B D = bag U V W := by
  obtain ⟨he,h⟩ := baseline H
  refine ⟨he, ?_⟩
  obtain ⟨p,q,s,qp,ps,_,_⟩ := g.rules.ordered
  obtain ⟨atP,atQ,atS⟩ := g.cover_pos h a b c
  obtain ⟨I,J,K,ip,jq,ks,ord⟩ := arrange p q s qp ps atP atQ atS
  have h' : Fits A B D I J K := by
    unfold Fits
    rw [← ord.sameDen, ← ord.sameNum]
    exact h
  exact (g.ordered h' a b c ip jq ks).trans ord.sameBag.symm

end Pattern

/-- A visible pole of the normalized observed response N/Q. Coprimality is
needed only at the five selected roots and is stated pointwise. -/
def Visible (N Q : ℝ[X]) (z : ℝ) := Q.eval z = 0 ∧ N.eval z ≠ 0

def FitsData (N Q : ℝ[X]) (A B D : Branch) :=
  N * den A B D = num A B D * Q

private theorem data_cover {N Q : ℝ[X]} {A B D : Branch} {z : ℝ}
    (h : FitsData N Q A B D) (vis : Visible N Q z) :
    A.val z = 0 ∨ B.val z = 0 ∨ D.val z = 0 := by
  have t := congrArg (fun f : ℝ[X] => f.eval z) h
  simp only [den, eval_mul, Branch.eval_P, vis.1, mul_zero] at t
  simpa only [mul_eq_zero] using (mul_eq_zero.mp t).resolve_left vis.2

/-- An observable certificate. Only the reduced impedance is used to specify
the five poles. Neither realization is supplied with a branch-to-pole assignment. -/
theorem observed_of_separation {N Q : ℝ[X]} {p q s n m d e : ℝ} {A B D U V W : Branch}
    (rules : Separation p q s n m) (vp : Visible N Q p) (vq : Visible N Q q)
    (vs : Visible N Q s) (vn : Visible N Q (-n)) (vm : Visible N Q (-m))
    (f : FitsData N Q A B D) (a : A.b ≠ 0) (b : B.b ≠ 0) (c : D.b ≠ 0)
    (H : Same d A B D e U V W) : d = e ∧ bag A B D = bag U V W := by
  obtain ⟨pp,qq,ss,qp,ps,_,_⟩ := rules.ordered
  obtain ⟨I,J,K,ip,jq,ks,ord⟩ := arrange pp qq ss qp ps
    (data_cover f vp) (data_cover f vq) (data_cover f vs)
  have f' : FitsData N Q I J K := by
    unfold FitsData
    rw [← ord.sameDen, ← ord.sameNum]
    exact f
  have im := rules.skipPNegM I ip
  have km := rules.skipSNegM K ks
  have jm := ((data_cover f' vm).resolve_left im).resolve_right km
  have jn := rules.skipQBoth J jq jm
  have kn := rules.skipSNegN K ks
  have ir := (data_cover f' vn).resolve_right (fun h => h.elim jn kn)
  let g : Pattern I J K := ⟨p,q,s,n,m,rules,ip,jq,ks,ir,jm⟩
  have prod : I.b*(J.b*K.b) ≠ 0 := ord.sameMassProduct ▸ mul_ne_zero a (mul_ne_zero b c)
  have H' : Same d I J K e U V W := by
    unfold Same
    rw [← ord.sameDen, ← ord.sameNum]
    exact H
  obtain ⟨de,eqn⟩ := g.identifiable (fun t => prod (by simp [t]))
    (fun t => prod (by simp [t])) (fun t => prod (by simp [t])) H'
  exact ⟨de, ord.sameBag.trans eqn⟩


/-- One rational instance of the observable separation test. -/
theorem observed_identifiable {N Q : ℝ[X]} {p q s n m d e : ℝ} {A B D U V W : Branch}
    (hp : Branch.Band 3492 3493 p) (hq : Branch.Band 2678 2679 q)
    (hs : Branch.Band 6502 6503 s) (hn : Branch.Band 5367 5368 n)
    (hm : Branch.Band 3025 3026 m) (vp : Visible N Q p) (vq : Visible N Q q)
    (vs : Visible N Q s) (vn : Visible N Q (-n)) (vm : Visible N Q (-m))
    (f : FitsData N Q A B D) (a : A.b ≠ 0) (b : B.b ≠ 0) (c : D.b ≠ 0)
    (H : Same d A B D e U V W) : d = e ∧ bag A B D = bag U V W :=
  observed_of_separation (separated_windows hp hq hs hn hm) vp vq vs vn vm f a b c H

end
end ChemProofs.CPERecovery
