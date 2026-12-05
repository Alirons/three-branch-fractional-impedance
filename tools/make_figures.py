"""Reproduce the manuscript figures and the half-order circuit table."""
from pathlib import Path
import csv
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import brentq
from matplotlib.patches import Rectangle

ROOT = Path(__file__).resolve().parent
if ROOT.name == "tools":
    ROOT = ROOT.parent
    OUT = ROOT / "manuscript" / "figures"
    DATA = ROOT / "data"
else:  # Standalone copy alongside manuscript.tex.
    OUT = ROOT / "figures"
    DATA = OUT
OUT.mkdir(parents=True, exist_ok=True)
DATA.mkdir(exist_ok=True)
plt.rcParams.update({"font.family": "DejaVu Sans", "font.size": 9, "pdf.fonttype": 42,
                     "axes.spines.top": False, "axes.spines.right": False})
blue, red, ink, gray = "#0b6070", "#aa462d", "#182936", "#52636d"

def v(a):
    return a*(1-a)/2

def w(a):
    return (2-a)*v(a)/3

def branch_denominator(z, a, h):
    return ((z + (h - a)) * z - v(a)) * z - w(a)


def shared_pole_exponent(p):
    return brentq(lambda a: branch_denominator(p, a, 0), 0, 1, xtol=1e-15)


def family(c, x):
    J = 3*(c+x)-2-c*c-c*x-x*x
    K = 2*v(c)*v(x)/J
    e = 3*K*(1-c-x)/J
    n = (e+np.sqrt(e*e+4*K))/2
    p = n-e
    t, m = w(c)/K, w(x)/K
    P, S = n*m, n+m
    L, E = 3-3*P/S-x, 6*P*P/(S*x)
    g = (L-np.sqrt(L*L-4*E))/2
    q = (v(g)+P)/S
    V = q*(m+t)-m*t
    y = 2-3*q*m*t/V
    return dict(c=c,x=x,n=n,p=p,t=t,m=m,g=g,q=q,y=y,residual=v(y)-V)

def section(c):
    line = .91-.9*c
    x = brentq(lambda x: family(c,x)["residual"], line-.002,line+.002, xtol=1.e-15)
    return family(c,x)

def h(a,r,i,j):
    return a+i+j-r

def example():
    A=section(.5)
    p,q,t,m,n=(A[k] for k in ("p","q","t","m","n"))
    specs=[("I","higher",A["c"],p,n,t,(p+t)*(n-t)),
           ("I","lower",A["g"],q,n,m,(q+n)*(m-t)),
           ("II","higher",A["x"],p,n,m,(p+m)*(n-t)),
           ("II","lower",A["y"],q,m,t,(q+t)*(m-t))]
    values=[]
    for circuit, branch, a,r,i,j,b in specs:
        conductance=h(a,r,i,j)
        assert abs(v(a)-(r*(i+j)-i*j))<1.e-12 and abs(w(a)-r*i*j)<1.e-12
        values.append(dict(circuit=circuit,branch=branch,a=a,h=conductance,b=b,
                           R=b/conductance,Q=1/b,r=r,i=i,j=j))
    def summed(z, pair):
        return sum(d["b"]/((z-d["r"])*(z+d["i"])*(z+d["j"])) for d in pair)
    for z in (1+2j,-1.2j,.2+.7j,1.1,2.4):
        assert abs(summed(z,values[:2])-summed(z,values[2:])) < 1.e-12
    assert .306449<A["g"]<.306452 and .463120<n<.463122
    assert .984613<values[0]["h"]<.984615 and .819807<values[1]["h"]<.819813
    share=shared_pole_exponent(p)
    assert .07728775 < share < .07728777
    return values

def output(fig, name):
    for ext in ("pdf", "png"):
        metadata = {"CreationDate": None} if ext == "pdf" else {}
        fig.savefig(OUT / (name + "." + ext), dpi=255, bbox_inches="tight",
                    pad_inches=.06, facecolor="white", metadata=metadata)
    plt.close(fig)

def topology():
    fig, ax = plt.subplots(figsize=(6.55,1.72))
    ax.set_aspect("equal")
    ax.axis("off")
    def wire(x,y,X,Y):
        ax.plot([x,X],[y,Y],color=ink,lw=1.55,solid_capstyle="butt")
    def component(x,y,label,width,accent):
        ax.add_patch(Rectangle((x-width/2,y-.18),width,.36,facecolor="white",edgecolor=accent,lw=1.5,zorder=3))
        ax.text(x,y,label,ha="center",va="center",color=accent,fontsize=9,zorder=4)
    wire(0,0,1,0);component(.65,0,r"$R_\infty$",.65,ink)
    for left,a in [(1.35,1),(3.65,2)]:
        right=left+1.7
        for y,label,col in [(.41,rf"$R_{a}$",ink),(-.41,rf"$Q_{a},a_{a}$",blue)]:
            wire(left,y,right,y);component((left+right)/2,y,label,.88,col)
        for x in (left,right):
            wire(x,-.41,x,.41)
            ax.plot(x,0,"o",ms=3,color=ink)
    wire(1,0,1.35,0);wire(3.05,0,3.65,0);wire(5.35,0,7.3,0)
    component(6.35,0,r"$Q_3,a_3$",.95,blue)
    for x in (0,7.3):
        ax.plot(x,0,marker="o",mfc="white",mec=ink,ms=5,mew=1.2)
    ax.text(2.2,-.88,r"$R_1\parallel\mathrm{CPE}_1$",ha="center",color=gray)
    ax.text(4.5,-.88,r"$R_2\parallel\mathrm{CPE}_2$",ha="center",color=gray)
    ax.text(6.35,-.88,"pure CPE",ha="center",color=gray)
    ax.set(xlim=(-.14,7.42),ylim=(-1.06,.83))
    output(fig,"circuit")

def root_exchange(branches):
    roots = {(row["circuit"], row["branch"]): {-row["i"], -row["j"], row["r"]}
             for row in branches}
    ordered = sorted({0.0}.union(*roots.values()))
    positions = {root: i for i, root in enumerate(ordered)}
    tick_labels = [r"$-n$", r"$-m$", r"$-t$", "$0$", "$q$", "$p$"]
    assert len(ordered) == len(tick_labels) and ordered[3] == 0

    fig, axes = plt.subplots(1, 2, figsize=(6.8, 1.8), sharex=True, sharey=True)
    fig.subplots_adjust(left=.155, right=.99, top=.80, bottom=.19, wspace=.15)
    for ax, circuit, color in zip(axes, ("I", "II"), (blue, red)):
        high = roots[circuit, "higher"]
        low = roots[circuit, "lower"]
        shared, = high & low
        col = positions[shared]
        ax.hlines([0, 1, 2], -.30, 5.30, color="#d3d9db", linewidth=.7)
        ax.plot([col, col], [1, 2], color=color, linewidth=2, zorder=2)
        for y, branch in ((2, high), (1, low)):
            ax.scatter([positions[z] for z in sorted(branch)], [y] * len(branch),
                       s=37, color=color, zorder=3)
        visible = sorted(high | low)
        ax.scatter([positions[z] for z in visible], [0] * len(visible), s=30,
                   marker="D", facecolors="white", edgecolors=ink, linewidths=1.15, zorder=3)
        ax.set_title(f"Realization {circuit}", loc="left", color=color, fontsize=10,
                     fontweight="bold", pad=8)
        ax.set_title(f"Shared root {tick_labels[col]}", loc="right", fontsize=8, pad=8)
        ax.set_xticks(range(len(ordered)), tick_labels)
        ax.set_yticks([2, 1, 0], ["Branch at $p$", "Branch at $q$", "Poles of sum"])
        ax.set(xlim=(-.43, 5.43), ylim=(-.34, 2.32))
        ax.tick_params(length=0, pad=3, labelsize=8.5, labelcolor=ink)
        ax.spines[:].set_visible(False)
    output(fig, "root-exchange")


def curves():
    cL=brentq(lambda c: family(c,c)["residual"],.47891873586,.47891873588)
    cR=brentq(lambda c: section(c)["n"]-section(c)["m"],.58833153,.58833156)
    grid=[section(c) for c in np.linspace(cL,cR,221)]
    with (DATA/"curves.csv").open("w",newline="",encoding="utf8") as f:
        wr=csv.DictWriter(f,fieldnames=list(grid[0]))
        wr.writeheader();wr.writerows(grid)
    fig,(ax,bx)=plt.subplots(1,2,figsize=(6.8,3.05),gridspec_kw={"width_ratios":[1,1.22]})
    fig.subplots_adjust(wspace=.43,left=.095,right=.985,bottom=.20,top=.90)
    c,x,g,y=([row[k] for row in grid] for k in ("c","x","g","y"))
    def trace(ax,X,Y,color,ls="-",label=None):
        ax.plot(X,Y,color=color,ls=ls,lw=2.25,label=label)
        ax.plot([X[0],X[-1]],[Y[0],Y[-1]],"o",mfc="white",mec=color,mew=1.5,ms=5)
    cut = section(.5)
    trace(ax,c,x,ink)
    ax.plot(cut["c"], cut["x"], "s", ms=4.2, color=ink, zorder=4)
    ax.set(xlabel=r"Higher-pole exponent $c$",ylabel=r"Higher-pole exponent $x$",
                             xlim=(.468,.60),ylim=(.365,.493))
    ax.set_title("A   Across two circuits",loc="left",fontsize=10,fontweight="bold")
    bx.axvline(cL, color="#c8cfd2", ls=":", lw=.9, zorder=1)
    bx.annotate(r"$c_L$", (cL, .263), xytext=(-4, 1.5), textcoords="offset points",
                ha="right", va="bottom", fontsize=7.5, color=gray)
    bx.plot([.365,.61],[.365,.61],color="#acb2b5",ls=":",lw=1)
    trace(bx,c,g,blue,label="Realization I")
    trace(bx,x,y,red,"--",label="Realization II")
    for px,py,color in [(cut["c"],cut["g"],blue),(cut["x"],cut["y"],red)]:
        bx.plot(px,py,"s",ms=4,color=color)
    bx.legend(loc="upper right", frameon=False, fontsize=8, handlelength=2.5,
              borderaxespad=.45, labelspacing=.35)
    bx.set(xlabel=r"Higher-pole exponent $\alpha$",ylabel=r"Lower-pole exponent $\beta$",
           xlim=(.365,.609),ylim=(.26,.715))
    bx.set_title("B   Within one circuit",loc="left",fontsize=10,fontweight="bold")
    for a in (ax,bx):
        a.grid(alpha=.17,lw=.6);a.tick_params(labelsize=8);a.spines[["left","bottom"]].set_color(gray)
    output(fig,"index-arcs")

def branch_impedance(z, a, h, b):
    return b * z**2 / branch_denominator(z, a, h)


def nyquist(branches):
    omega = np.linspace(0, np.pi, 4097)  # Normalized angular frequency.
    z = np.exp(1j * omega)
    branch = {(row["circuit"], row["branch"]): branch_impedance(z, row["a"], row["h"], row["b"])
              for row in branches}
    common = 1 + branch_impedance(z, 1/3, 0, 1)  # Baseline and pure CPE in Table 2.
    total = {circuit: common + (branch[circuit, "higher"] + branch[circuit, "lower"])
             for circuit in ("I", "II")}
    np.testing.assert_allclose(total["I"], total["II"], rtol=0, atol=2e-13)
    mid = (len(omega) - 1) // 2
    change = {pole: branch["II", pole][mid] - branch["I", pole][mid]
              for pole in ("higher", "lower")}
    np.testing.assert_allclose(change["higher"], -change["lower"], rtol=0, atol=2e-14)

    fig, ax = plt.subplots(figsize=(6.5, 3.05))
    fig.subplots_adjust(left=.085, right=.985, bottom=.17, top=.88)
    ax.plot(total["I"].real, -total["I"].imag, color=blue, lw=2, label="Realization I")
    # Each index is an exact multiple of one eighth of the positive frequency interval.
    labels = [(0, r"$\Omega=0$", (-7, 5), "right"), (1, r"$\pi/8$", (2, 6), "left"),
              (2, r"$\pi/4$", (-2, 7), "center"), (4, r"$\pi/2$", (-3, 7), "right"),
              (6, r"$3\pi/4$", (-4, 6), "right"), (8, r"$\pi$", (6, 4), "left")]
    step = (len(omega) - 1) // 8
    matched = total["II"][[eighth * step for eighth, *_ in labels]]
    ax.plot(matched.real, -matched.imag, ls="none", marker="o", ms=5.8, mfc="none",
            mec=red, mew=1.35, label="Realization II", zorder=3)
    for point, (_, label, offset, align) in zip(matched, labels):
        ax.annotate(label, (point.real, -point.imag), xytext=offset, textcoords="offset points",
                    ha=align, va="bottom", fontsize=8.4, color=ink)
    ax.set(xlabel=r"$\mathrm{Re}\,H$ (normalized)", ylabel=r"$-\mathrm{Im}\,H$ (normalized)",
           xlim=(-.08, 3.20), ylim=(-.065, 1.39), aspect="equal")
    ax.set_xticks(np.arange(0, 3.1, .5))
    ax.set_yticks(np.arange(0, 1.3, .4))
    ax.tick_params(labelsize=8)
    ax.spines[["left", "bottom"]].set_color(gray)
    ax.legend(loc="lower left", bbox_to_anchor=(0, .99), ncol=2, frameon=False,
              handlelength=2.3, columnspacing=1.6, fontsize=8.2)

    inset = ax.inset_axes([1.38, .28, 1.10, .54], transform=ax.transData)
    inset.set_facecolor("#f6f8f8")
    inset.spines[:].set(visible=True, color="#c4cdce", linewidth=.65)
    inset.axhline(0, color="#c4cdce", lw=.6)
    inset.axvline(0, color="#c4cdce", lw=.6)
    inset.set(xlim=(-6.2, 6.2), ylim=(-3.1, 3.1), aspect="equal",
              xticks=[-4, 0, 4], yticks=[-2, 0, 2])
    inset.tick_params(length=2, pad=2, labelsize=7, colors=gray)
    inset.set_xlabel(r"$10^4\,\mathrm{Re}\,\delta H$", fontsize=7.5, labelpad=1)
    inset.set_ylabel(r"$-10^4\,\mathrm{Im}\,\delta H$", fontsize=7.5, labelpad=1)
    inset.set_title(r"Branch changes at $\Omega=\pi/2$", fontsize=8, pad=3)
    for pole, label, offset, align, color in (("higher", "$p$", -2, "top", ink),
                                              ("lower", "$q$", 2, "bottom", gray)):
        delta = 1e4 * change[pole]
        tip = (delta.real, -delta.imag)
        inset.annotate("", xy=tip, xytext=(0, 0),
                       arrowprops=dict(arrowstyle="-|>", color=color, lw=1.25,
                                       mutation_scale=8, shrinkA=0, shrinkB=0))
        inset.annotate(label, tip, xytext=(0, offset), textcoords="offset points",
                       ha="center", va=align, fontsize=7.5, color=color)
    inset.plot(0, 0, "o", ms=3, mfc="white", mec=ink, mew=.85, zorder=5)
    output(fig, "nyquist")


def shared_positive_pole(branches):
    p, = {row["r"] for row in branches if row["branch"] == "higher"}
    a_shared = shared_pole_exponent(p)
    a_table = 1 / 3
    exponents = np.unique(np.r_[np.linspace(.025, .4, 301), a_shared, a_table])
    # For 0 < a < 1, D(0) < 0 < D(1), and the pure branch has one positive root.
    poles = np.array([brentq(branch_denominator, 0, 1, args=(a, 0), xtol=1e-15)
                      for a in exponents])
    r_shared, r_table = poles[np.searchsorted(exponents, [a_shared, a_table])]
    np.testing.assert_allclose(r_shared, p, rtol=0, atol=2e-13)

    fig, ax = plt.subplots(figsize=(6.35, 2.8))
    fig.subplots_adjust(left=.12, right=.98, bottom=.21, top=.96)
    ax.plot(exponents, poles, color=blue, lw=2.2, label=r"Pure CPE pole $r_3(a_3)$")
    ax.axhline(p, color=red, lw=1.5, ls="--", label=r"Fixed resistive-branch pole $p$")
    ax.plot(a_table, r_table, "o", ms=6.3, mfc="white", mec=blue, mew=1.6, zorder=4)
    ax.plot(a_shared, r_shared, "D", ms=6.8, mfc=red, mec="white", mew=.8, zorder=4)
    ax.annotate("Table 2\n" + rf"$(1/3,\,{r_table:.6f})$", (a_table, r_table),
                xytext=(-7, 7), textcoords="offset points", ha="right", va="bottom",
                fontsize=8.4, color=ink)
    ax.annotate("Shared pole\n" + rf"$({a_shared:.6f},\,{r_shared:.6f})$",
                (a_shared, r_shared), xytext=(8, -7), textcoords="offset points",
                ha="left", va="top", fontsize=8.4, color=ink)
    ax.set(xlabel=r"Pure CPE exponent $a_3$", ylabel="Positive pole",
           xlim=(exponents[0], exponents[-1]), ylim=(.18, .78))
    ax.set_xticks(np.arange(.05, .401, .05))
    ax.set_yticks(np.arange(.2, .71, .1))
    ax.tick_params(labelsize=8)
    ax.spines[["left", "bottom"]].set_color(gray)
    ax.legend(loc="upper left", frameon=False, fontsize=8.2, handlelength=2.5)
    output(fig, "shared-positive-pole")


if __name__ == "__main__":
    topology()
    curves()
    branches = example()
    table = DATA / "half-order.csv"
    with table.open("w", newline="", encoding="utf8") as f:
        writer = csv.DictWriter(f, fieldnames=list(branches[0]))
        writer.writeheader()
        writer.writerows(branches)
    with table.open(encoding="utf8", newline="") as f:
        archived = [{key: value if key in ("circuit", "branch") else float(value)
                     for key, value in row.items()} for row in csv.DictReader(f)]
    assert archived == branches
    root_exchange(archived)
    nyquist(archived)
    shared_positive_pole(archived)
    print(json.dumps(archived, indent=1))
