"""Propose rectangular covers for Lean. All accepted leaves are checked again by the kernel."""

from dataclasses import dataclass
from math import isqrt
from pathlib import Path
import re


GRID = 10**16
HERE = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class Span:
    lo: int
    hi: int

    def __add__(self, other):
        return Span(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Span(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self):
        return Span(-self.hi, -self.lo)

    def __mul__(self, other):
        corners = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Span(min(corners)//GRID, -(-max(corners)//GRID))

    def inv(self):
        if self.hi < 0:
            return -(-self).inv()
        if self.lo <= 0:
            raise ValueError("interval contains zero")
        return Span(GRID**2//self.hi, -(-GRID**2//self.lo))

    def __truediv__(self, other):
        return self * other.inv()

    def sqrt(self):
        if self.lo <= 0:
            raise ValueError("nonpositive radicand bound")
        return Span(isqrt(self.lo*GRID), isqrt(self.hi*GRID)+1)

    def meet(self, other):
        result = Span(max(self.lo, other.lo), min(self.hi, other.hi))
        if result.lo > result.hi:
            raise ArithmeticError("inconsistent enclosures")
        return result


def point(n):
    return Span(n, n)


ZERO = point(0)
ONE = point(GRID)
TWO = point(2*GRID)
UNIT = Span(-GRID, GRID)


@dataclass(frozen=True)
class Affine:
    base: Span
    a: Span
    d: Span
    rem: Span
    val: Span

    @classmethod
    def make(cls, base, a, d, rem, outer):
        return cls(base, a, d, rem, (base + a*UNIT + d*UNIT + rem).meet(outer))

    @classmethod
    def constant(cls, v):
        return cls(v, ZERO, ZERO, ZERO, v)

    def dev(self):
        return (self.a*UNIT + self.d*UNIT + self.rem).meet(self.val - self.base)

    def __add__(s, t):
        return Affine.make(s.base+t.base, s.a+t.a, s.d+t.d, s.rem+t.rem, s.val+t.val)

    def __sub__(s, t):
        return Affine.make(s.base-t.base, s.a-t.a, s.d-t.d, s.rem-t.rem, s.val-t.val)

    def __mul__(s, t):
        return Affine.make(s.base*t.base, s.a*t.base+s.base*t.a, s.d*t.base+s.base*t.d,
                           s.rem*t.base+s.base*t.rem+s.dev()*t.dev(), s.val*t.val)

    def inv(s):
        b, v, e = s.base.inv(), s.val.inv(), s.dev()
        k = b*b
        return Affine.make(b, -(s.a*k), -(s.d*k), (e*e*v-s.rem)*k, v)

    def __truediv__(s, t):
        return s*t.inv()

    def sqrt(s):
        b, v, e = s.base.sqrt(), s.val.sqrt(), s.dev()
        k, q = (b+b).inv(), v+b
        return Affine.make(b, s.a*k, s.d*k, (s.rem-e*e/(q*q))*k, v)


AZERO = Affine.constant(ZERO)
AONE = Affine.constant(ONE)


@dataclass(frozen=True)
class Jet:
    val: Affine
    slope: Affine

    def __add__(s, t):
        return Jet(s.val+t.val, s.slope+t.slope)

    def __sub__(s, t):
        return Jet(s.val-t.val, s.slope-t.slope)

    def __mul__(s, t):
        return Jet(s.val*t.val, s.slope*t.val+s.val*t.slope)

    def __truediv__(s, t):
        inv = t.val.inv()
        v = s.val*inv
        return Jet(v, (s.slope-v*t.slope)*inv)

    def sqrt(s):
        v = s.val.sqrt()
        return Jet(v, s.slope/(v+v))


def axis(span, first):
    center = (point(span.lo)+point(span.hi))/TWO
    radius = (point(span.hi)-point(span.lo))/TWO
    return Affine.make(center, radius if first else ZERO, ZERO if first else radius, ZERO, span)


def load_program():
    source = (HERE/"ChemProofs/CPEOcticProgram.lean").read_text(encoding="utf-8")
    code = source.split("def program : List Instr :=")[1].split("def Quantity.offset")[0]
    ops = []
    for line in code.splitlines():
        match = re.search(r"\.(lit|add|sub|mul|div|sqrt) (\d+)(?: (\d+))?", line.split("--")[0])
        if match:
            op, left, right = match.groups()
            ops.append((op, int(left), None if right is None else int(right)))
    offsets = {k: int(v) for k, v in re.findall(r"\| \.(\w+) => (\d+)", source.split("def Quantity.offset")[1])}
    if offsets.get("c") != len(ops)+1 or offsets.get("x") != len(ops):
        raise ValueError("inconsistent register program")
    return ops, offsets


PROGRAM, OFFSETS = load_program()


def evaluate(c, x):
    """An undefined register leaves independent earlier or later registers available."""
    stack = [c, x]
    for op, i, j in PROGRAM:
        if op == "lit":
            literal = Affine.constant(point(i*GRID))
            value = Jet(literal, AZERO) if isinstance(c, Jet) else literal
        else:
            a = stack[-1-i]
            b = None if j is None else stack[-1-j]
            if a is None or (j is not None and b is None):
                value = None
            else:
                try:
                    if op == "add": value = a+b
                    elif op == "sub": value = a-b
                    elif op == "mul": value = a*b
                    elif op == "div": value = a/b
                    else: value = a.sqrt()
                except ValueError:
                    value = None
        stack.append(value)
    return {q: stack[-1-k] for q, k in OFFSETS.items()}


BASE = point(9100000000000000)
SLOPE = point(-9000000000000000)
WIDE_C = Span(4700000000000000, 6000000000000000)
WIDE_E = Span(-20000000000000, 20000000000000)
PHYSICAL = (Span(1666666666666666, 9000000000000000), Span(1666666666666666, 5000000000000000))
REASONS = ("mn", "mBound", "reciprocal", "xg", "pq", "coeff", "yBar", "yc")
POSITIVE = ("c","cBar","x","xBar","j","mass","rad","n","m","t","prod","total","disc","ellR",
            "g","gBar","q","p","coeff","y","yBar","shiftA","shiftV","shiftU","shiftB")


def outer(rect):
    cs, xs = rect
    if cs.hi <= xs.lo:
        return 1
    offset = xs-(BASE+SLOPE*cs)
    if WIDE_C.lo <= cs.lo <= cs.hi <= WIDE_C.hi and WIDE_E.lo <= offset.lo <= offset.hi <= WIDE_E.hi:
        return 2
    g = evaluate(axis(cs, True), axis(xs, False))
    if g["j"] and g["j"].val.hi <= GRID//100:
        return 3
    for tag, name in enumerate(REASONS, 5):
        if g[name] and g[name].val.hi <= 0:
            return tag
    f = g["residual"]
    return 4 if f and (f.val.lo > 0 or f.val.hi < 0) else 0


def variables(rect):
    c, e = axis(rect[0], True), axis(rect[1], False)
    return c, Affine.constant(BASE)+Affine.constant(SLOPE)*c+e


def strip(rect):
    c, x = variables(rect)
    dc = evaluate(Jet(c, AONE), Jet(x, Affine.constant(SLOPE)))
    de = evaluate(Jet(c, AZERO), Jet(x, AONE))
    if any(de[q] is None or de[q].val.val.lo <= 0 for q in POSITIVE):
        return 0
    if dc["residual"] is None or de["residual"] is None or de["residual"].slope.val.lo <= 0:
        return 0
    for q, sign in [("x",-1),("g",1),("y",-1),("mn",-1),("pq",-1)]:
        if dc[q] is None or de[q] is None:
            return 0
        tangent = (dc[q].slope*de["residual"].slope-de[q].slope*dc["residual"].slope).val
        if (sign < 0 and tangent.hi >= 0) or (sign > 0 and tangent.lo <= 0):
            return 0
    return 1


def edge(rect, lower):
    c, x = variables(rect)
    val = evaluate(c, x)["residual"]
    return int(val is not None and (val.val.hi < 0 if lower else val.val.lo > 0))


def children(rect):
    c, x = rect
    if c.hi-c.lo >= x.hi-x.lo:
        m = (c.lo+c.hi)//2
        return (Span(c.lo,m),x), (Span(m,c.hi),x)
    m = (x.lo+x.hi)//2
    return (c,Span(x.lo,m)), (c,Span(m,x.hi))


def piece(rect, levels, address):
    for _ in range(levels):
        rect = children(rect)[address%2]
        address //= 2
    return rect


def encode(rect, test):
    digits = []
    pending = [(rect, 0)]
    while pending:
        box, depth = pending.pop()
        tag = test(box)
        digits.append(format(tag, "x"))
        if not tag:
            if depth >= 46:
                raise ValueError(f"unresolved rectangle {box}")
            left, right = children(box)
            pending.extend(((right, depth+1), (left, depth+1)))
    return "0x"+"".join(reversed(digits)), (len(digits)+1)//2


def split_codes(code):
    digits = iter(reversed(code[2:]))

    def visit():
        digit = next(digits)
        if digit != "0":
            return digit, None, None, 1
        left, right = visit(), visit()
        return right[0]+left[0]+"0", left, right, left[3]+right[3]

    tree = visit()
    if next(digits, None) is not None:
        raise ValueError("trailing cover digits")
    return tree


def rect_literal(rect):
    return "⟨"+",".join(f"⟨{s.lo},{s.hi}⟩" for s in rect)+"⟩"


def split_proof(left, right):
    if "\n" not in left+right and len(left)+len(right) < 74:
        return f"(Covered.split {left} {right})"
    return "(Covered.split\n  "+left.replace("\n","\n  ")+"\n  "+right.replace("\n","\n  ")+")"


def write_checks(outer_codes, regions):
    """Record small kernel checks separately so completed pieces can be cached."""
    folder = HERE/"ChemProofs"
    common = ["", "@[expose] public section", "namespace ChemProofs.CPERecovery.Cert", "",
              "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
    batches = [[] for _ in range(8)]
    loads = [0]*len(batches)
    codes = []

    def export(tree, rect, accept, limit, weight):
        code, left, right, leaves = tree
        if leaves > limit:
            a, b = children(rect)
            return split_proof(export(left,a,accept,limit,weight), export(right,b,accept,limit,weight))
        i = len(codes)
        codes.append(code)
        s = min(range(len(loads)), key=loads.__getitem__)
        loads[s] += weight*leaves
        batches[s].extend((f"theorem checkedTile{i} : Covered {accept} {rect_literal(rect)} :=",
                           f"  Covered.tree (depth := 46) (code := tileCode {i}) (by decide +kernel)", ""))
        return f"checkedTile{i}"

    def outer_pieces(rect, level=0, address=0):
        if level == 5:
            return export(split_codes(outer_codes[address]),rect,"affineOuterLeaf",16,1)
        a,b = children(rect)
        return split_proof(outer_pieces(a,level+1,address), outer_pieces(b,level+1,address+2**level))

    roots = [("exterior_cover","affineOuterLeaf","physicalRect",outer_pieces(PHYSICAL))]
    for name, accept, target, rect, code, limit, weight in regions:
        roots.append((name,accept,target,export(split_codes(code),rect,accept,limit,weight)))
    data = ["module", "", "/-! Preorder hexadecimal digits propose one split or one exclusion per node. -/",
            "", "@[expose] public section", "namespace ChemProofs.CPERecovery.Cert", "",
            "def tileCode : Nat → Nat"]
    data.extend(f"  | {i} => 0x{code}" for i,code in enumerate(codes))
    data.extend(("  | _ => 0","","end ChemProofs.CPERecovery.Cert"))
    (folder/"CPEOcticCoverData.lean").write_text("\n".join(data)+"\n",encoding="utf-8")
    for i,batch in enumerate(batches):
        body = ["module","","public import ChemProofs.CPEOcticCoverAssembly",
                "public import ChemProofs.CPEOcticCoverData",*common,*batch,"end ChemProofs.CPERecovery.Cert"]
        (folder/f"CPEOcticCoverPart{i}.lean").write_text("\n".join(body)+"\n",encoding="utf-8")
    body = ["module","",*(f"public import ChemProofs.CPEOcticCoverPart{i}" for i in range(len(batches))),*common]
    for name,accept,target,proof in roots:
        body.extend((f"theorem {name} : Covered {accept} ({target}) :=","  "+proof.replace("\n","\n  "),""))
    body.append("end ChemProofs.CPERecovery.Cert")
    (folder/"CPEOcticGlobalChecks.lean").write_text("\n".join(body)+"\n",encoding="utf-8")


def main():
    levels = 5
    outer_codes = []
    total = 0
    for i in range(2**levels):
        code, leaves = encode(piece(PHYSICAL, levels, i), outer)
        total += leaves
        outer_codes.append(code)
    print(f"Outer cover: {total} leaves in {2**levels} pieces.", flush=True)
    regions = []
    for name, accept, target, rectangle, test, limit, weight in (
            ("continuation_cover","stripLeaf","stripRect",(WIDE_C,WIDE_E),strip,2,18),
            ("lower_cover","lowerLeaf","edgeRect wideE.lo",(WIDE_C,point(WIDE_E.lo)),lambda r: edge(r, True),6,3),
            ("upper_cover","upperLeaf","edgeRect wideE.hi",(WIDE_C,point(WIDE_E.hi)),lambda r: edge(r, False),6,3)):
        code, leaves = encode(rectangle, test)
        regions.append((name,accept,target,rectangle,code,limit,weight))
        print(f"{name}: {leaves} leaves.", flush=True)
    write_checks(outer_codes,regions)


if __name__ == "__main__":
    main()
