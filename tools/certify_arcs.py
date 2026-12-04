"""Independent enclosure of the arc, endpoints and half-order section; standard library only.

All operations use outward-rounded rational intervals. Two derivatives propagate together.
Run python certify_arcs.py from any directory. No floating-point numbers enter the tests.
"""
from fractions import Fraction as Q
from math import isqrt
from dataclasses import dataclass
from collections import Counter
from functools import lru_cache

U=10**23
def ceil(n,d): return -((-n)//d)

@dataclass(frozen=True)
class I:
    low:int
    hi:int
    def __add__(self,x):
        x=iv(x);return I(self.low+x.low,self.hi+x.hi)
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.low)
    def __sub__(self,x):return self+(-iv(x))
    def __rsub__(self,x):return iv(x)+(-self)
    def __mul__(self,x):
        x=iv(x)
        b=(self.low*x.low,self.low*x.hi,self.hi*x.low,self.hi*x.hi)
        return I(min(b)//U,ceil(max(b),U))
    __rmul__=__mul__
    def __truediv__(self,x):
        x=iv(x)
        if x.low<=0<=x.hi:raise ArithmeticError("unresolved denominator")
        return self*I((U*U)//x.hi,ceil(U*U,x.low))
    def __rtruediv__(self,x):return iv(x)/self
    def sqrt(self):
        if self.low<0:raise ArithmeticError("unresolved radical")
        lo=isqrt(U*self.low);hi=isqrt(U*self.hi)
        return I(lo,hi+int(hi*hi<U*self.hi))
    def mag(self):return max(abs(self.low),abs(self.hi))

@lru_cache(maxsize=1024)
def pt(x):
    t=Q(x)*U
    return I(t.numerator//t.denominator,ceil(t.numerator,t.denominator))
def iv(x):return x if isinstance(x,I) else pt(x)
def box(a,b):return I(pt(a).low,pt(b).hi)
Z=pt(0);O=pt(1)
@dataclass(frozen=True)
class D:
    v:I
    c:I=Z
    e:I=Z
    def __add__(self,x):
        x=dual(x);return D(self.v+x.v,self.c+x.c,self.e+x.e)
    __radd__=__add__
    def __neg__(self):return D(-self.v,-self.c,-self.e)
    def __sub__(self,x):return self+(-dual(x))
    def __rsub__(self,x):return dual(x)+(-self)
    def __mul__(self,x):
        x=dual(x)
        return D(self.v*x.v,self.c*x.v+self.v*x.c,self.e*x.v+self.v*x.e)
    __rmul__=__mul__
    def __truediv__(self,x):
        x=dual(x);v=self.v/x.v
        return D(v,(self.c-v*x.c)/x.v,(self.e-v*x.e)/x.v)
    def __rtruediv__(self,x):return dual(x)/self
    def sqrt(self):
        v=self.v.sqrt()
        return D(v,self.c/(2*v),self.e/(2*v))
def dual(x):return x if isinstance(x,D) else D(iv(x))
def val(x):return x.v if isinstance(x,D) else x
class Outside(Exception):pass

def pencil(c,x,prune=False):
    def positive(test):
        if prune and val(test).hi<=0:raise Outside
    vc=c*(1-c)/2;vx=x*(1-x)/2
    J=3*(c+x)-2-c*c-c*x-x*x
    positive(J-Q(1,100))
    if val(J).low<=0:raise ArithmeticError("J")
    K=2*vc*vx/J;e=3*K*(1-c-x)/J
    n=(e+(e*e+4*K).sqrt())/2
    p=K/n;m=(2-x)*J/(6*vc);t=(2-c)*J/(6*vx)
    positive(n-m);positive(Q(1,2)-m);positive(t-n+3*t*n/2)
    A=n*m;B=n+m;L=3-3*A/B-x;disc=L*L-24*A*A/(B*x)
    positive(disc-Q(1,4))
    # Rationalizing the smaller root keeps dependency error low.
    g=12*A*A/(B*x*(L+disc.sqrt()));positive(x-g)
    q=(g*(1-g)/2+A)/B;positive(p-q)
    V=q*(m+t)-m*t;W=q*m*t;positive(V);positive(3*W-V)
    y=2-3*W/V;positive(y-c)
    phi=y*(1-y)/2-V
    return phi,(g,y,n,m,t,p,q,V)
def check(pred,label):
    if not pred:raise RuntimeError("Failed: "+label)
def width_inside(q,a,b):return q.low>pt(a).hi and q.hi<pt(b).low
def guide(c):return Q(".91")-Q(".9")*c
A=Q(".47"); B=Q(".60"); T=Q(".002")
def nonzero_oriented(mid,radius,sign=0):
    return (sign<=0 and mid.hi < -radius) or (sign>=0 and mid.low > radius)

def classify(mode,a,b,l,r):
    c0=(a+b)/2;e0=(l+r)/2
    if mode=="outer":
        if l>=b:return "order"
        if A<=a and b<=B and guide(a)-T<=l and r<=guide(b)+T:return "in strip"
        c,x=box(a,b),box(l,r)
        try:
            f,_=pencil(c,x,True)
        except Outside:return "physical inequalities"
        if nonzero_oriented(f,0):return "residual"
        if max(b-a,r-l)>Q(1,250):return None
        c,x=D(c,O,Z),D(x,Z,O);mid=pencil(pt(c0),pt(e0))[0]
    else:
        c,x=D(box(a,b),O,Z),D(box(guide(b)+l,guide(a)+r),pt("-.9"),O)
        mid=pencil(pt(c0),pt(guide(c0)+e0))[0]
    f,terms=pencil(c,x)
    radius=(f.c.mag()*(b-a)+f.e.mag()*(r-l))/2
    sign=-1 if mode=="lower" else 1 if mode=="upper" else 0
    if nonzero_oriented(mid,radius,sign):return "nonzero or boundary"
    if mode!="strip" or f.e.low<=0:return None
    g,y,n,m,t,p,q,V=terms
    margins=(g,1-g,y,1-y,n,m,t,p,q,V,c+n+t-p,x+n+m-p,g+n+m-q,y+m+t-q)
    if min(z.v.low for z in margins)<=0:return None
    for z,sign in [(x,-1),(g,1),(y,-1),(n-m,-1),(p-q,-1)]:
        deriv=(z.c*f.e-z.e*f.c)*sign
        if deriv.low<=0:return None
    return "regular zero"

def cover(mode,domain):
    counts=Counter();todo=[(*domain,0)]
    while todo:
        a,b,l,r,depth=todo.pop()
        try:kind=classify(mode,a,b,l,r)
        except ArithmeticError:kind=None
        if kind:
            counts[kind]+=1
            continue
        check(depth<56,f"unresolved {mode} box at depth {depth}")
        if b-a>=r-l:
            m=(a+b)/2;children=[(a,m,l,r),(m,b,l,r)]
        else:
            m=(l+r)/2;children=[(a,b,l,m),(a,b,m,r)]
        todo.extend((*v,depth+1) for v in children)
    print(mode,sum(counts.values()),dict(counts),flush=True)

def sections():
    # Both tests below bracket simple roots on the certified graph.
    l,r=Q(".47891873586"),Q(".47891873588")
    check(pencil(pt(l),pt(l))[0].hi<0<pencil(pt(r),pt(r))[0].low,"diagonal crossing")
    g,y,*_=pencil(box(l,r),box(l,r))[1]
    check(width_inside(g,".29036",".29038") and width_inside(y,".68785",".68787"),"left limits")
    lo,hi=Q(".37999409513"),Q(".37999409515")
    def polynomial(x):return 12*x**3-36*x*x+33*x-8
    check(polynomial(lo)<0<polynomial(hi),"right cubic")
    x=box(lo,hi);M=2*(2-6*x+3*x*x)/(3*(1-2*x))
    def s(a,d):
        j=3*(a+d)-2-a*a-a*d-d*d
        return (2-a)*j/(3*d*(1-d))
    check((s(x,pt(".58833153"))-M).hi<0<(s(x,pt(".58833156"))-M).low,"right c")
    c=pt(Q(1,2));l,r=Q(".45968534"),Q(".45968536")
    check(pencil(c,pt(l))[0].hi<0<pencil(c,pt(r))[0].low,"half section")
    g,y,n,m,t,p,q,V=pencil(c,box(l,r))[1]
    for v,lo,hi in [(g,".306449",".306452"),(n,".463120",".463122"),(c+n+t-p,".984613",".984615"),(g+n+m-q,".819807",".819813")]:
        check(width_inside(v,lo,hi),"half-order bounds")
    print("Left, right and half-order enclosures verified.",flush=True)
def narrow():
    a,b=Q(".49"),Q(".51");w=Q(".000006")
    def predictor(c):
        u=c-Q(1,2);return Q(".45968535")-Q(".90974")*u+Q(".118")*u*u
    def slope(c):return -Q(".90974")+Q(".236")*(c-Q(1,2))
    for i in range(1250):
        lo=a+(b-a)*i/1250;hi=a+(b-a)*(i+1)/1250;mid=(lo+hi)/2
        c=D(box(lo,hi),O,Z)
        x=D(box(predictor(hi)-w,predictor(lo)+w),box(slope(lo),slope(hi)),O)
        f,(g,y,n,m,t,p,q,V)=pencil(c,x)
        margins=(x,g,1-y,n-m,m-t,t,p-q,q,V,c-x,x-g,y-c,Q(1,2)-p,c+n+t-p,x+n+m-p,g+n+m-q,y+m+t-q)
        check(min(z.v.low for z in margins)>0 and f.e.low>0,"narrow regularity")
        center=pencil(pt(mid),pt(predictor(mid)))[0].mag()
        check(center+f.c.mag()*(hi-lo)/2<w*f.e.low,"narrow boundary signs")
    print("All 1,250 narrow-band sections verified.",flush=True)
if __name__=="__main__":
    sections()
    cover("outer",(Q(1,6),Q(9,10),Q(1,6),Q(1,2)))
    for name,lo,hi in [("lower",-T,-T),("upper",T,T),("strip",-T,T)]:
        cover(name,(A,B,lo,hi))
    narrow()
