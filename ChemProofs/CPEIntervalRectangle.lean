module

public import ChemProofs.CPEIntervalTransport

/-! Mean-value enclosure and subdivision for real rectangles. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert
noncomputable section

def Span.mid (s : Span) := (s.lo+s.hi)/2

theorem mid_holds {s : Span} {u : ℝ} (h : s.Holds u) : s.Holds (coord s.mid) := by
  have order : s.lo ≤ s.hi := by exact_mod_cast h.1.trans h.2
  apply scaled_mem
  unfold Span.mid
  omega

def Span.subsetOf (s b : Span) := decide (b.lo ≤ s.lo ∧ s.hi ≤ b.hi)

theorem of_span_subset {s b : Span} {x : ℝ} (h : s.Holds x) (incl : s.subsetOf b=true) : b.Holds x := by
  obtain ⟨hl,hu⟩ := of_decide_eq_true incl
  exact ⟨(show (b.lo:ℝ)≤s.lo by exact_mod_cast hl).trans h.1,
    h.2.trans (show (s.hi:ℝ)≤b.hi by exact_mod_cast hu)⟩

structure Rect where
  cs : Span
  xs : Span
  deriving Repr, Inhabited

def Rect.Holds (r : Rect) (c x : ℝ) := r.cs.Holds c ∧ r.xs.Holds x
def Rect.splitC (r : Rect) := decide (r.xs.hi-r.xs.lo ≤ r.cs.hi-r.cs.lo)
def Rect.children (r : Rect) : Rect × Rect :=
  if r.splitC then
    (⟨⟨r.cs.lo,r.cs.mid⟩,r.xs⟩,⟨⟨r.cs.mid,r.cs.hi⟩,r.xs⟩)
  else
    (⟨r.cs,⟨r.xs.lo,r.xs.mid⟩⟩,⟨r.cs,⟨r.xs.mid,r.xs.hi⟩⟩)

theorem holds_child {r : Rect} {c x : ℝ} (h : r.Holds c x) :
    r.children.1.Holds c x ∨ r.children.2.Holds c x := by
  obtain ⟨hc,hx⟩ := h
  unfold Rect.children
  split
  · rcases le_total (c*scale) (r.cs.mid:ℝ) with lo|hi
    · exact Or.inl ⟨⟨hc.1,lo⟩,hx⟩
    · exact Or.inr ⟨⟨hi,hc.2⟩,hx⟩
  · rcases le_total (x*scale) (r.xs.mid:ℝ) with lo|hi
    · exact Or.inl ⟨hc,⟨hx.1,lo⟩⟩
    · exact Or.inr ⟨hc,⟨hi,hx.2⟩⟩

def rectCover (accept : Rect → Bool) : ℕ → Rect → Bool
  | 0,r => accept r
  | n+1,r => accept r || (rectCover accept n r.children.1 && rectCover accept n r.children.2)

theorem rectCover_sound {accept : Rect → Bool} {Q : ℝ → ℝ → Prop}
    (leaf : ∀ r, accept r=true → ∀ c x, r.Holds c x → Q c x)
    {n : ℕ} {r : Rect} (ok : rectCover accept n r=true) {c x : ℝ} (h : r.Holds c x) : Q c x := by
  induction n generalizing r with
  | zero => exact leaf r ok c x h
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ok with here|down
    · exact leaf r here c x h
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp down
      exact (holds_child h).elim (ih a) (ih b)

def rectTransport (r : Rect) (center dc dx : Span) : Span :=
  transported (transported center dc r.cs (exactSpan r.cs.mid)) dx r.xs (exactSpan r.xs.mid)

theorem rectTransport_sound {r : Rect} {v dc dx : Span} {f : ℝ → ℝ → ℝ}
    (base : v.Holds (f (coord r.cs.mid) (coord r.xs.mid)))
    (gradC : ∀ c x, r.Holds c x → DifferentiableAt ℝ (fun z => f z x) c ∧ dc.Holds (deriv (fun z => f z x) c))
    (gradX : ∀ c x, r.Holds c x → DifferentiableAt ℝ (f c) x ∧ dx.Holds (deriv (f c) x))
    {c x : ℝ} (h : r.Holds c x) : (rectTransport r v dc dx).Holds (f c x) := by
  have cm := mid_holds h.1
  have xm := mid_holds h.2
  have along := transport_sound (f := fun y => f y (coord r.xs.mid)) h.1 cm (exact_mem _) base
    (fun z hz => gradC z _ ⟨hz,xm⟩)
  exact transport_sound h.2 xm (exact_mem _) along (fun z hz => gradX c z ⟨h.1,hz⟩)

end
end ChemProofs.CPERecovery.Cert
