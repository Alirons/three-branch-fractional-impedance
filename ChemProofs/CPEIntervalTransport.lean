module

public import ChemProofs.CPEOcticNarrowCells

/-! Transfer an exact enclosure at one point to an entire real segment. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
noncomputable section

@[simp] theorem coord_mul (n : ℤ) : coord n*scale=(n:ℝ) := div_mul_cancel₀ _ scale_pos.ne'

theorem inSegment {s : Span} {x : ℝ} :
    s.Holds x ↔ x ∈ Set.Icc (coord s.lo) (coord s.hi) :=
  ⟨fun h => ⟨(div_le_iff₀ scale_pos).mpr h.1,(le_div_iff₀ scale_pos).mpr h.2⟩,
   fun h => ⟨(div_le_iff₀ scale_pos).mp h.1,(le_div_iff₀ scale_pos).mp h.2⟩⟩

theorem scaled_mem {s : Span} {i : ℤ} (h : s.lo ≤ i ∧ i ≤ s.hi) : s.Holds (coord i) := by
  unfold Span.Holds; rw [coord_mul]; exact_mod_cast h

theorem exact_mem (i : ℤ) : (exactSpan i).Holds (coord i) := scaled_mem ⟨le_rfl,le_rfl⟩

theorem constant_bound {s : Span} {x : ℝ} (h : s.Holds x) (t : ℝ) :
    (constantJet s).Bounds (fun _ => x) t :=
  Jet.boundInput h (hasDerivAt_const _ _) (by simpa using Span.atPoint 0)

theorem variable_bound {s : Span} {t : ℝ} (h : s.Holds t) :
    (variableJet s).Bounds (fun z => z) t :=
  Jet.boundInput h (hasDerivAt_id _) (by simpa using Span.atPoint 1)

theorem fixed_bound (n : ℤ) (t : ℝ) : (fixedJet n).Bounds (fun _ => coord n) t :=
  constant_bound (exact_mem n) t

theorem regular_bounds {j : Jet} {f : ℝ → ℝ} {t : ℝ} (h : j.Bounds f t) (ok : j.good=true) :
    j.val.Holds (f t) ∧ DifferentiableAt ℝ f t ∧ j.slope.Holds (deriv f t) := by
  obtain ⟨v,d,hd,b⟩ := h ok
  exact ⟨v,hd.differentiableAt,hd.deriv.symm ▸ b⟩

private theorem mean_point {s : Span} {f : ℝ → ℝ} (hd : ∀ z, s.Holds z → DifferentiableAt ℝ f z)
    {a b : ℝ} (ha : s.Holds a) (hb : s.Holds b) :
    ∃ z, s.Holds z ∧ f b-f a=deriv f z*(b-a) := by
  have ordered {l r : ℝ} (hl : s.Holds l) (hr : s.Holds r) (lr : l<r) :
      ∃ z, s.Holds z ∧ f r-f l=deriv f z*(r-l) := by
    have sub {z : ℝ} (h : z ∈ Set.Icc l r) : s.Holds z :=
      inSegment.mpr ⟨(inSegment.mp hl).1.trans h.1,h.2.trans (inSegment.mp hr).2⟩
    obtain ⟨z,hz,eqn⟩ := exists_deriv_eq_slope f lr
      (fun p hp => (hd p (sub hp)).continuousAt.continuousWithinAt)
      (fun p hp => (hd p (sub ⟨hp.1.le,hp.2.le⟩)).differentiableWithinAt)
    exact ⟨z,sub ⟨hz.1.le,hz.2.le⟩,((eq_div_iff (sub_pos.mpr lr).ne').mp eqn).symm⟩
  rcases lt_trichotomy a b with h|h|h
  · exact ordered ha hb h
  · subst b; exact ⟨a,ha,by ring⟩
  · obtain ⟨z,hz,e⟩ := ordered hb ha h
    exact ⟨z,hz,by linear_combination -e⟩

theorem transport_sound {s a base d : Span} {f : ℝ → ℝ} {x x₀ : ℝ}
    (hx : s.Holds x) (hm : s.Holds x₀) (ha : a.Holds x₀) (h₀ : base.Holds (f x₀))
    (hd : ∀ z, s.Holds z → DifferentiableAt ℝ f z ∧ d.Holds (deriv f z)) :
    (transported base d s a).Holds (f x) := by
  obtain ⟨z,hz,eqn⟩ := mean_point (fun t ht => (hd t ht).1) hm hx
  have step := Span.contains_mul (hd z hz).2 (Span.contains_sub hx ha)
  rw [← eqn] at step
  rw [show f x = f x₀+(f x-f x₀) by ring]
  exact Span.contains_add h₀ step

theorem negative {s : Span} {x : ℝ} (hx : s.Holds x) (hs : s.hi<0) : x<0 := by
  have h := hx.2.trans_lt (show (s.hi:ℝ)<0 by exact_mod_cast hs)
  by_contra! bad
  exact (mul_nonneg bad scale_pos.le).not_gt h

theorem positive_jet {j : Jet} {f : ℝ → ℝ} {t : ℝ} (h : j.Bounds f t) (ok : positiveJet j=true) :
    0<f t := by
  obtain ⟨good,lo⟩ := Bool.and_eq_true_iff.mp ok
  exact Span.positive (h good).1 (of_decide_eq_true lo)

end
end ChemProofs.CPERecovery.Cert
