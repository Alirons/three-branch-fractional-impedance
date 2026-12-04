module

public import ChemProofs.CPEIntervalJet

/-! The regular expression for the octic pencil, evaluated over reals,
    functions or derivative enclosures using the same register program.
    The divided difference at c=x is evaluated by its continuous extension. -/

@[expose] public section
namespace ChemProofs.CPERecovery.Cert

inductive Quantity where
  | c
  | x
  | cBar
  | xBar
  | j
  | mass
  | gap
  | rad
  | n
  | p
  | m
  | t
  | prod
  | total
  | ell
  | disc
  | ellR
  | g
  | gBar
  | q
  | coeff
  | wLast
  | y
  | yBar
  | residual
  | pq
  | mn
  | tm
  | cxGap
  | xg
  | yc
  | shiftA
  | shiftU
  | shiftV
  | shiftB
  | pureGap
  | gapMargin
  | mBound
  | reciprocal
  deriving Repr, DecidableEq, Inhabited

def program : List Instr :=
    [.lit 1, -- one lit 1
     .lit 2, -- two lit 2
     .lit 3, -- three lit 3
     .lit 4, -- four lit 4
     .lit 6, -- six lit 6
     .lit 12, -- twelve lit 12
     .lit 24, -- twentyfour lit 24
     .sub 6 8, -- cBar sub one c
     .sub 7 8, -- xBar sub one x
     .mul 10 1, -- cProduct mul c cBar
     .mul 10 1, -- xProduct mul x xBar
     .div 1 9, -- vc div cProduct two
     .div 1 10, -- vx div xProduct two
     .add 14 13, -- sumCX add c x
     .mul 11 0, -- j0 mul three sumCX
     .sub 0 13, -- j1 sub j0 two
     .mul 17 17, -- cc mul c c
     .mul 18 17, -- cx mul c x
     .mul 18 18, -- xx mul x x
     .sub 3 2, -- j2 sub j1 cc
     .sub 0 2, -- j3 sub j2 cx
     .sub 0 2, -- j sub j3 xx
     .mul 20 10, -- twiceVc mul two vc
     .mul 0 10, -- kv mul twiceVc vx
     .div 0 2, -- mass div kv j
     .sub 17 25, -- minusSum sub cBar x
     .mul 23 1, -- threeMass mul three mass
     .mul 0 1, -- gapN mul threeMass minusSum
     .div 0 6, -- gap div gapN j
     .mul 0 0, -- gapSq mul gap gap
     .mul 26 5, -- fourMass mul four mass
     .add 1 0, -- rad add gapSq fourMass
     .sqrt 0, -- radRoot sqrt rad
     .add 4 0, -- nN add gap radRoot
     .div 0 32, -- n div nN two
     .div 10 0, -- p div mass n
     .sub 34 36, -- twoX sub two x
     .sub 35 38, -- twoC sub two c
     .mul 1 16, -- mN mul twoX j
     .mul 1 17, -- tN mul twoC j
     .mul 35 28, -- sixVc mul six vc
     .mul 36 28, -- sixVx mul six vx
     .div 3 1, -- m div mN sixVc
     .div 3 1, -- t div tN sixVx
     .mul 9 1, -- prod mul n m
     .add 10 2, -- total add n m
     .mul 43 1, -- threeProd mul three prod
     .div 0 1, -- ratio div threeProd total
     .sub 45 0, -- ell0 sub three ratio
     .sub 0 49, -- ell sub ell0 x
     .mul 0 0, -- ellSq mul ell ell
     .mul 44 6, -- twentyfourP mul twentyfour prod
     .mul 0 7, -- dsN mul twentyfourP prod
     .mul 7 53, -- sx mul total x
     .div 1 0, -- dsR div dsN sx
     .sub 4 0, -- disc sub ellSq dsR
     .sqrt 0, -- dsRoot sqrt disc
     .mul 51 12, -- twelveP mul twelve prod
     .mul 0 13, -- gN mul twelveP prod
     .add 9 2, -- ellR add ell dsRoot
     .mul 6 0, -- gD mul sx ellR
     .div 2 0, -- g div gN gD
     .sub 61 0, -- gBar sub one g
     .mul 1 0, -- gProd mul g gBar
     .div 0 62, -- vg div gProd two
     .add 0 20, -- qN add vg prod
     .div 0 20, -- q div qN total
     .add 24 23, -- mtPlus add m t
     .mul 1 0, -- qSum mul q mtPlus
     .mul 26 25, -- mt mul m t
     .sub 1 0, -- coeff sub qSum mt
     .mul 4 28, -- qm mul q m
     .mul 0 28, -- wLast mul qm t
     .mul 70 0, -- threeW mul three wLast
     .div 0 3, -- yRatio div threeW coeff
     .sub 73 0, -- y sub two yRatio
     .sub 75 0, -- yBar sub one y
     .mul 1 0, -- yProd mul y yBar
     .div 0 76, -- vy div yProd two
     .sub 0 8, -- residual sub vy coeff
     .sub 44 13, -- pq sub p q
     .sub 46 38, -- mn sub n m
     .sub 39 38, -- tm sub m t
     .sub 84 83, -- cxGap sub c x
     .sub 84 22, -- xg sub x g
     .sub 9 86, -- yc sub y c
     .add 87 51, -- a1 add c n
     .add 0 43, -- a2 add a1 t
     .sub 0 52, -- shiftA sub a2 p
     .add 89 54, -- u1 add x n
     .add 0 47, -- u2 add u1 m
     .sub 0 55, -- shiftU sub u2 p
     .add 30 57, -- v1 add g n
     .add 0 50, -- v2 add v1 m
     .sub 0 27, -- shiftV sub v2 q
     .add 19 52, -- b1 add y m
     .add 0 52, -- b2 add b1 t
     .sub 0 30, -- shiftB sub b2 q
     .div 97 96, -- half div one two
     .sub 0 63, -- pureGap sub half p
     .div 99 65, -- nmInv div one n
     .div 100 58, -- mmInv div one m
     .div 101 35, -- qInv div one q
     .div 102 67, -- pInv div one p
     .sub 2 3, -- negGap sub mmInv nmInv
     .sub 2 1, -- posGap sub qInv pInv
     .sub 1 0, -- gapMargin sub negGap posGap
     .sub 8 64, -- mBound sub half m
     .mul 64 73, -- tn mul t n
     .mul 106 0, -- threeTN mul three tn
     .div 0 108, -- halfTN div threeTN two
     .sub 67 76, -- tnGap sub t n
     .add 0 1] -- reciprocal add tnGap halfTN

def Quantity.offset : Quantity → ℕ
  | .c => 114
  | .x => 113
  | .cBar => 105
  | .xBar => 104
  | .j => 91
  | .mass => 88
  | .gap => 84
  | .rad => 81
  | .n => 78
  | .p => 77
  | .m => 70
  | .t => 69
  | .prod => 68
  | .total => 67
  | .ell => 63
  | .disc => 57
  | .ellR => 53
  | .g => 51
  | .gBar => 50
  | .q => 46
  | .coeff => 42
  | .wLast => 40
  | .y => 37
  | .yBar => 36
  | .residual => 33
  | .pq => 32
  | .mn => 31
  | .tm => 30
  | .cxGap => 29
  | .xg => 28
  | .yc => 27
  | .shiftA => 24
  | .shiftU => 21
  | .shiftV => 18
  | .shiftB => 15
  | .pureGap => 13
  | .gapMargin => 6
  | .mBound => 5
  | .reciprocal => 0

def evaluate {α : Type} (o : Ops α) (c x : α) (q : Quantity) : α :=
  peek (o.lit 0) (run o program [x,c]) q.offset

noncomputable abbrev atReal := evaluate realOps
abbrev atJet := evaluate Jet.ops

theorem evaluate_related {α β : Type} {a : Ops α} {b : Ops β} {R : α → β → Prop}
    (h : Respects a b R) {ca xa : α} {cb xb : β} (hc : R ca cb) (hx : R xa xb) (q : Quantity) :
    R (evaluate a ca xa q) (evaluate b cb xb q) :=
  peek_related (h.lit 0) (run_related h program (.cons hx (.cons hc .nil))) q.offset

theorem analytic_enclosure {c x : Jet} {cf xf : ℝ → ℝ} {t : ℝ}
    (hc : c.Bounds cf t) (hx : x.Bounds xf t) (q : Quantity) :
    (atJet c x q).Bounds (fun z => atReal (cf z) (xf z) q) t := by
  have same : evaluate funOps cf xf q = fun z => atReal (cf z) (xf z) q := by
    funext z; exact evaluate_related (evalRespects z) rfl rfl q
  rw [← same]
  exact evaluate_related (jetRespects t) hc hx q

end ChemProofs.CPERecovery.Cert
