module

public import ChemProofs.CPEDoubleCancellationOrder
public import ChemProofs.CPEDoubleCancellationInvolution
public import ChemProofs.CPEDoubleCancellationObstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact single-interval GL record cannot realize both single-cancellation assignments. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Collision.DoubleCancellation
noncomputable section

private theorem geometric_mean_between {m t w : ℝ} (mp : 0<m) (tp : 0<t) (wp : 0<w)
    (eq : m^2-t^2=w^2) : m-t<w ∧ w<m := by
  have mt : t<m := by
    by_contra! h
    nlinarith only [eq,mul_nonneg (sub_nonneg.mpr h) (add_pos tp mp).le, sq_pos_of_pos wp]
  constructor
  · by_contra! h
    nlinarith only [eq,mul_nonneg (sub_nonneg.mpr h)
      (show 0≤m-t+w by linarith only [mt,wp]),mul_pos tp (sub_pos.mpr mt)]
  · by_contra! h
    nlinarith only [eq,mul_nonneg (sub_nonneg.mpr h) (add_pos wp mp).le,sq_pos_of_pos tp]

private theorem paired_values {m t c w : ℝ} (nz : m-c+w≠0) (eq : (m-c)^2-t^2=w^2) :
    m+t-c-w=(t/(m-c+w))*(m+t-c+w) ∧
    m-t-c-w=-(t/(m-c+w))*(m-t-c+w) := by
  have frac := div_mul_cancel₀ t nz
  constructor
  · apply mul_right_cancel₀ nz
    linear_combination eq-(m+t-c+w)*frac
  · apply mul_right_cancel₀ nz
    linear_combination eq+(m-t-c+w)*frac

private theorem selected {c w k S a b t a' b' t' i j l : ℝ}
    (sums : S=(a-c)+(b-c)+(t-c)+(a'-c)+(b'-c)+(t'-c))
    (pa : (a-c)*(a'-c)=w^2) (pb : (b-c)*(b'-c)=w^2) (pt : (t-c)*(t'-c)=w^2)
    (fa : a-c-w=i*(a-c+w)) (fb : b-c-w=j*(b-c+w)) (ft : t-c-w=l*(t-c+w))
    (parity : i*j*l=k) : ProjectiveData c w k S (b+t+a) (-(a*b*t)) := by
  rw [show b+t+a=a+b+t by ring]
  apply ProjectiveData.of_roots sums pa pb pt
  rw [fa,fb,ft,← parity]
  ring

/-- Impossibility of the two interlacing negative-pole assignments with equal residues. -/
theorem Layout.impossible {L J R d u g : ℝ} (f : Layout L J R d u g) : False := by
  have o := f.ordered
  have up := f.gp.trans o.gu
  have lp := f.dp.trans (sub_pos.mp f.np)
  have rp := f.gp.trans (sub_pos.mp f.pp)
  have jp : 0<J := by linarith only [f.np,f.tl,f.kl]
  have ap := add_pos lp rp
  let c := (L-R)/2-(d^2-g^2)/(2*(L+R))
  have d2 : 0<d^2-g^2 := by
    nlinarith only [mul_pos (sub_pos.mpr (o.gu.trans o.ud)) (add_pos f.dp f.gp)]
  have cn : c<0 := by dsimp [c]; have := div_pos d2 (show 0<2*(L+R) by positivity); linarith only [this,o.large]
  have cc : 2*(L+R)*c=(L-R)*(L+R)-(d^2-g^2) := by
    dsimp [c]; field_simp [ap.ne']
  have rc : 0<R+c := by
    have p : 0<(R+c)*(2*(L+R)) := by
      nlinarith only [cc,mul_pos (show 0<L+R-d by linarith only [f.np,rp])
        (add_pos ap f.dp),sq_nonneg g]
    exact pos_of_mul_pos_left p (mul_pos (by norm_num : (0:ℝ)<2) ap).le
  have kap : 0<(L-c)^2-d^2 := by
    nlinarith only [mul_pos (show 0<L-c-d by linarith only [cn,f.np])
      (show 0<L-c+d by linarith only [cn,lp,f.dp])]
  let w := Real.sqrt ((L-c)^2-d^2)
  have wp : 0<w := Real.sqrt_pos.mpr kap
  have hL : (L-c)^2-d^2=w^2 := (Real.sq_sqrt kap.le).symm
  have hR : (R+c)^2-g^2=w^2 := by linear_combination hL+cc
  have hJ : (J-c)^2-u^2=w^2 := by
    apply mul_left_cancel₀ ap.ne'
    linear_combination (L+R)*hL+(L-J)*cc-f.balance
  have lpos : 0<L-c := by linarith only [lp,cn]
  have jpos : 0<J-c := by linarith only [jp,cn]
  have wl := geometric_mean_between lpos f.dp wp hL
  let xi := c+w
  let eta := w-c
  have xn : L-d<xi := by dsimp [xi]; linarith only [wl.1]
  have xp := f.np.trans xn
  have ep : 0<eta := by dsimp [eta]; linarith only [wp,cn]
  have lside : R+xi<L+eta := by
    have x : R+c<L-c := by
      by_contra! h
      nlinarith only [hL,hR,d2,mul_nonneg (sub_nonneg.mpr h) (add_pos rc lpos).le]
    dsimp [xi,eta]; linarith only [x]
  let a := d/(L+eta)
  let b := u/(J+eta)
  let v := (R+xi)/g
  let k := a*b*v
  have ka : 0<k := mul_pos (mul_pos (div_pos f.dp (add_pos lp ep)) (div_pos up (add_pos jp ep)))
    (div_pos (add_pos rp xp) f.gp)
  have dsmall : d*u/g<L-d := by
    have z := (lt_div_iff₀ up).mp ((lt_div_iff₀ f.dp).mp o.spaced)
    have zz := mul_lt_mul_of_pos_right z f.np
    apply (div_lt_iff₀ f.gp).mpr
    have re : ((1/(L-d)*d)*u)*(L-d)=d*u := by field_simp [f.np.ne']
    linarith only [re,zz]
  have relation : k*(J+eta)=(d*u/g)*((R+xi)/(L+eta)) := by
    dsimp only [k,a,b,v]; field_simp [(add_pos jp ep).ne',(add_pos lp ep).ne',f.gp.ne']
  have ratio : (R+xi)/(L+eta)<1 := (div_lt_one (add_pos lp ep)).mpr lside
  have less : k*(J+eta)<L-d := by
    rw [relation]
    have z := mul_lt_mul_of_pos_left ratio (div_pos (mul_pos f.dp up) f.gp)
    linarith only [z,dsmall]
  have small : k*(w-c)<c+w := by
    change k*eta<xi
    nlinarith only [less,xn,mul_pos ka jp]
  let S := 2*(L+J-R)-6*c
  obtain ⟨s,lam,m,n,positive,graph⟩ := positive_asymptote (S:=S) cn wp ka small
  have ppair : (-(R-g)-c)*(-(R+g)-c)=w^2 := by linear_combination hR
  have npair : (L-d-c)*(L+d-c)=w^2 := by linear_combination hL
  have tpair : (J+u-c)*(J-u-c)=w^2 := by linear_combination hJ
  have nval := paired_values (c:=c) (w:=w) (show L-c+w≠0 by linarith only [lpos,wp]) hL
  have tval := paired_values (c:=c) (w:=w) (show J-c+w≠0 by linarith only [jpos,wp]) hJ
  have dL : L-c+w=L+eta := by dsimp [eta]; ring
  have dJ : J-c+w=J+eta := by dsimp [eta]; ring
  rw [dL] at nval
  rw [dJ] at tval
  have vv : v*g=R+c+w := by
    dsimp [v,xi]; rw [div_mul_cancel₀ _ f.gp.ne']; ring
  have pval : -(R-g)-c-w= -v*(-(R-g)-c+w) := by
    apply mul_right_cancel₀ f.gp.ne'
    linear_combination -hR+(-(R-g)-c+w)*vv
  have qval : -(R+g)-c-w= v*(-(R+g)-c+w) := by
    apply mul_right_cancel₀ f.gp.ne'
    linear_combination hR-(-(R+g)-c+w)*vv
  have swap {i j x : ℝ} (h : i*j=x) : j*i=x := by rwa [mul_comm]
  have A : ProjectiveData c w k S (xa L J R d u g) ((R-g)*(L-d)*(J+u)) := by
    rw [show (R-g)*(L-d)*(J+u) = -((-(R-g))*(L-d)*(J+u)) by ring]
    rw [show xa L J R d u g=(L-d)+(J+u)+(-(R-g)) by dsimp only [xa]; ring]
    exact selected (by dsimp [S]; ring) ppair npair tpair pval nval.2 tval.1
      (by change (-v)*(-a)*b=a*b*v; ring)
  have B : ProjectiveData c w k S (xb L J R d u g) ((R+g)*(L+d)*(J+u)) := by
    rw [show (R+g)*(L+d)*(J+u) = -((-(R+g))*(L+d)*(J+u)) by ring]
    rw [show xb L J R d u g=(L+d)+(J+u)+(-(R+g)) by dsimp only [xb]; ring]
    exact selected (by dsimp [S]; ring) (swap ppair) (swap npair) tpair qval nval.1 tval.1
      (by change v*a*b=a*b*v; ring)
  have C : ProjectiveData c w k S (xc L J R d u g) ((R-g)*(L+d)*(J-u)) := by
    rw [show (R-g)*(L+d)*(J-u) = -((-(R-g))*(L+d)*(J-u)) by ring]
    rw [show xc L J R d u g=(L+d)+(J-u)+(-(R-g)) by dsimp only [xc]; ring]
    exact selected (by dsimp [S]; ring) ppair (swap npair) (swap tpair) pval nval.1 tval.2
      (by change (-v)*a*(-b)=a*b*v; ring)
  have D : ProjectiveData c w k S (xd L J R d u g) ((R+g)*(L-d)*(J-u)) := by
    rw [show (R+g)*(L-d)*(J-u) = -((-(R+g))*(L-d)*(J-u)) by ring]
    rw [show xd L J R d u g=(L-d)+(J-u)+(-(R+g)) by dsimp only [xd]; ring]
    exact selected (by dsimp [S]; ring) (swap ppair) npair (swap tpair) qval nval.2 tval.2
      (by change v*(-a)*(-b)=a*b*v; ring)
  have neg := four_point_slope f.pd f.pa f.pc f.pb
    (by dsimp [xd,xa]; linarith only [up,f.gp]) (by dsimp [xa,xc]; linarith only [o.ud])
    (by dsimp [xc,xb]; linarith only [o.gu])
    (by dsimp [xa,xb,xc,xd]; linarith only [f.gp])
    o.outer (graph _ _ D) (graph _ _ A) (graph _ _ C) (graph _ _ B)
  linarith only [neg,positive]

/-- GL branch compatibility and the necessary residue balance cannot both hold for
    the two competing single-negative-pole cancellations in the original pole units. -/
theorem no_two_cancelling_assignments {p q n m t k : ℝ}
    (hq : 0<q) (qp : q<p) (hm : 0<m) (mt : m<t) (tn : t<n) (mk : m<k) (kn : k<n)
    (record : (t-m)*(k-m)*(p+n)*(q+n)=(n-t)*(n-k)*(p+m)*(q+m))
    (atPN : admissiblePoles p n t) (atQM : admissiblePoles q m t)
    (atPM : admissiblePoles p m k) (atQN : admissiblePoles q n k) : False := by
  have hp := hq.trans qp
  have ht := hm.trans mt
  have hk := hm.trans mk
  have hn := ht.trans tn
  let P := 1/p
  let Q := 1/q
  let N := 1/n
  let M := 1/m
  let T := 1/t
  let K := 1/k
  have dec {v w : ℝ} (pos : 0<v) (lt : v<w) : 1/w<1/v :=
    div_lt_div_of_pos_left (by norm_num) pos lt
  have pq : P<Q := dec hq qp
  have nt : N<T := dec ht tn
  have tm : T<M := dec hm mt
  have nk : N<K := dec hk kn
  have km : K<M := dec hm mk
  have nm := nt.trans tm
  have inv : (M-T)*(M-K)*(N+P)*(N+Q)=(T-N)*(K-N)*(M+P)*(M+Q) := by
    dsimp [M,T,K,N,P,Q]
    field_simp [hp.ne',hq.ne',hn.ne',hm.ne',ht.ne',hk.ne']
    linear_combination record
  let L := (N+M)/2
  let d := (M-N)/2
  let J := (T+K)/2
  let u := (T-K)/2
  let R := (P+Q)/2
  let g := (Q-P)/2
  have ld : L-d=N := by dsimp [L,d]; ring
  have la : L+d=M := by dsimp [L,d]; ring
  have ja : J+u=T := by dsimp [J,u]; ring
  have ju : J-u=K := by dsimp [J,u]; ring
  have rg : R-g=P := by dsimp [R,g]; ring
  have ra : R+g=Q := by dsimp [R,g]; ring
  apply Layout.impossible (L:=L) (J:=J) (R:=R) (d:=d) (u:=u) (g:=g)
  refine ⟨by dsimp only [d]; linarith only [nm],by dsimp only [g]; linarith only [pq],
    ld.symm ▸ one_div_pos.mpr hn,rg.symm ▸ one_div_pos.mpr hp,
    by rwa [ld,ja],by rwa [ja,la],by rwa [ld,ju],by rwa [ju,la],?_,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) (sub_pos.mpr nm).ne')
    dsimp only [L,J,R,d,u,g]
    linear_combination inv
  · simpa only [xa,ld,ja,rg] using point_of_poles hp hn ht atPN
  · simpa only [xb,la,ja,ra] using point_of_poles hq hm ht atQM
  · simpa only [xc,la,ju,rg] using point_of_poles hp hm hk atPM
  · simpa only [xd,ld,ju,ra] using point_of_poles hq hn hk atQN

/-- Once each pair cancels, its two weights are known up to a common positive scale.
    These equalities match the two visible positive-pole residues after clearing denominators. -/
theorem no_two_with_equal_residues {p q n m t k scale other : ℝ}
    (hq : 0<q) (qp : q<p) (hm : 0<m) (mt : m<t) (tn : t<n) (mk : m<k) (kn : k<n)
    (nonzero : scale≠0)
    (atP : scale*(n-t)*(p+m)=other*(k-m)*(p+n))
    (atQ : scale*(t-m)*(q+n)=other*(n-k)*(q+m))
    (A B C D : Branch)
    (fa : ∀ z, A.val z=(z-p)*(z+n)*(z+t))
    (fb : ∀ z, B.val z=(z-q)*(z+m)*(z+t))
    (fc : ∀ z, C.val z=(z-p)*(z+m)*(z+k))
    (fd : ∀ z, D.val z=(z-q)*(z+n)*(z+k)) : False := by
  apply no_two_cancelling_assignments hq qp hm mt tn mk kn _
    (admissiblePoles_of_factor A fa) (admissiblePoles_of_factor B fb)
    (admissiblePoles_of_factor C fc) (admissiblePoles_of_factor D fd)
  apply mul_left_cancel₀ nonzero
  linear_combination (k-m)*(p+n)*atQ-(n-k)*(q+m)*atP

/-- The linear numerator on the common visible quartic, after the hidden pole cancels.
    The first positive pole is paired with the more negative visible pole. -/
def cancelledNumerator (p q n m t scale z : ℝ) : ℝ :=
  scale*((n-t)*(p+m)*(z-q)+(t-m)*(q+n)*(z-p))

/-- On the common visible denominator the two full reduced responses cannot agree.
    Only the first scale has to be nonzero; in a positive physical circuit both are positive. -/
theorem no_identical_reduced_response {p q n m t k scale other : ℝ}
    (hq : 0<q) (qp : q<p) (hm : 0<m) (mt : m<t) (tn : t<n) (mk : m<k) (kn : k<n)
    (nonzero : scale≠0) (A B C D : Branch)
    (fa : ∀ z, A.val z=(z-p)*(z+n)*(z+t))
    (fb : ∀ z, B.val z=(z-q)*(z+m)*(z+t))
    (fc : ∀ z, C.val z=(z-p)*(z+m)*(z+k))
    (fd : ∀ z, D.val z=(z-q)*(z+n)*(z+k)) :
    ¬ (∀ z, cancelledNumerator p q n m t scale z = cancelledNumerator q p n m k other z) := by
  intro same
  apply no_two_with_equal_residues (other:=other) hq qp hm mt tn mk kn nonzero _ _ A B C D fa fb fc fd
  · apply mul_right_cancel₀ (sub_pos.mpr qp).ne'
    have eq := same p
    unfold cancelledNumerator at eq
    linear_combination eq
  · apply mul_right_cancel₀ (sub_neg.mpr qp).ne
    have eq := same q
    unfold cancelledNumerator at eq
    linear_combination eq

end
end ChemProofs.CPERecovery.Collision.DoubleCancellation
