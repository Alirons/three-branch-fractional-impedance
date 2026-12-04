module

public import ChemProofs.CPEDoubleCancellationCurve
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict quantitative spacing forced by the two GL divided-difference bounds. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Collision.DoubleCancellation

noncomputable section

theorem large_positive_pole {p j k : ℝ} (hj : 0<j) (hk : 0<k)
    (pt : Point (j+k-p) (p*j*k)) : (j+k)/2 < p := by
  by_contra! h
  have hjk : j*k≤((j+k)/2)^2 := by nlinarith only [sq_nonneg (j-k)]
  have h₁ := mul_le_mul h hjk (mul_nonneg hj.le hk.le) (by positivity : 0≤(j+k)/2)
  have h₂ := pow_le_pow_left₀ (by positivity : 0≤(j+k)/2)
    (show (j+k)/2≤j+k-p by linarith) 3
  nlinarith only [h₁,h₂,pt.big]

/-- No two candidate secants can have both endpoints ordered oppositely to their slopes. -/
theorem secants_increase {a b c d ya yb yc yd : ℝ}
    (pa : Point a ya) (pb : Point b yb) (pc : Point c yc) (pd : Point d yd)
    (da : d≤a) (bc : b≤c) (spread : 0 < (a-d)+(c-b)) :
    slope d b < slope a c := by
  have t₁ := step (y:=b) pd pa
  have t₂ := step (y:=a) pb pc
  have b₁ := second_gt_eighteen pd pb pa
  have b₂ := second_gt_eighteen pb pa pc
  have e₁ := mul_nonneg (sub_nonneg.mpr da) (sub_nonneg.mpr b₁.le)
  have e₂ := mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr b₂.le)
  nlinarith only [t₁,t₂,e₁,e₂,spread]

theorem slope_symm (a b : ℝ) : slope a b=slope b a := by unfold slope; ring

/-- The increment in the slopes on the right and left is a positive sum of two second
    divided differences. Both triples contain the same node d. -/
theorem curvature_gain {a b c d ya yb yc yd width G : ℝ}
    (pa : Point a ya) (pb : Point b yb) (pc : Point c yc) (pd : Point d yd)
    (dc : d<c) (ab : a<b) (hw : 0<width) (span : (c-d)+(b-a)=4*width)
    (gain : (2*width)*G=slope c b-slope d a) : 36<G ∧ (8/9)*yd<G := by
  have s₁ := step (y:=b) pd pc
  have s₂ := step (y:=d) pa pb
  rw [slope_symm b c] at s₁
  rw [slope_symm a d] at s₂
  have sym : second a d b=second d a b := by unfold second; ring
  rw [sym] at s₂
  have lower {v : ℝ} (lv : v<second d b c) (rv : v<second d a b) : 2*v<G := by
    have l := mul_pos (sub_pos.mpr dc) (sub_pos.mpr lv)
    have r := mul_pos (sub_pos.mpr ab) (sub_pos.mpr rv)
    have e : v*((c-d)+(b-a))=v*(4*width) := by rw [span]
    have z : 0 < (G-2*v)*(2*width) := by nlinarith only [l,r,s₁,s₂,gain,e]
    exact sub_pos.mp (pos_of_mul_pos_left z (by positivity))
  have h₁ := lower (second_gt_eighteen pd pb pc) (second_gt_eighteen pd pa pb)
  have h₂ := lower (second_gt_value pd pb pc) (second_gt_value pd pa pb)
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

/-- B is the half-spread of the two inverse positive poles divided by the product of
    the visible and hidden half-spreads. -/
theorem spacing {N L J R d b B G : ℝ}
    (hn : 3/2<N) (hd : 0<d) (dw : d<3/4) (cent : L=N+d) (hj : 0<J) (jr : J<R)
    (scale : R<2*L-3/2) (blo : -1<b) (bhi : b<1) (bd : B*d=b)
    (stat : (1-b^2)*(G-R)=B*(R+J)*(L+d*b))
    (unif : 36<G) (obs : (8/9)*R*N^2<G) : 1/N<B := by
  have np : 0<N := by linarith
  have rp := hj.trans jr
  have den : 0<1-b^2 := by nlinarith only [mul_pos (sub_pos.mpr bhi) (show 0<1+b by linarith)]
  have lc : 0<L+d*b := by nlinarith only [cent,np,mul_pos hd (show 0<1+b by linarith)]
  have nbig : (9/4:ℝ)<N^2 := by nlinarith only [mul_pos (sub_pos.mpr hn) (show 0<N+3/2 by linarith)]
  have gr : R<G := by nlinarith only [obs,mul_pos rp (sub_pos.mpr nbig),rp]
  have bp : 0<B := by
    have pos := mul_pos den (sub_pos.mpr gr)
    rw [stat,mul_assoc] at pos
    exact pos_of_mul_pos_left pos (mul_pos (add_pos rp hj) lc).le
  by_contra! small
  have bn := (le_div_iff₀ np).mp small
  have bpos : 0<b := bd ▸ mul_pos bp hd
  have hb : b<1/2 := by
    nlinarith only [mul_pos bp (show 0<N/2-d by linarith),bn,bd]
  have bl : B*L<3/2 := by rw [cent,mul_add,bd]; linarith only [bn,hb]
  have bb : b^2<1/4 := by nlinarith only [mul_pos (sub_pos.mpr hb) (show 0<1/2+b by linarith)]
  have forme : (1-b^2)*G=R+J*b^2+(B*L)*(R+J) := by
    linear_combination stat + b*(R+J)*bd
  have jb : J*b^2 < R/4 := by
    nlinarith only [mul_pos hj (sub_pos.mpr bb),jr]
  have lb : (B*L)*(R+J) < 3*R := by
    nlinarith only [mul_pos (add_pos rp hj) (sub_pos.mpr bl),jr]
  have limit : 3*G<17*R := by
    nlinarith only [forme,jb,lb,mul_pos (rp.trans gr) (sub_pos.mpr bb)]
  by_cases n3 : 3≤N
  · have n9 : 9≤N^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr n3) (show 0≤N+3 by linarith)]
    nlinarith only [obs,limit,mul_nonneg rp.le (sub_nonneg.mpr n9),rp]
  · linarith only [unif,limit,scale,cent,dw,not_le.mp n3]

end
end ChemProofs.CPERecovery.Collision.DoubleCancellation
