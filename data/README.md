# Constructed circuit data

The four rows in `half-order.csv` give the branch-root assignments in Figure 2, the half-order square in Figure 3A and both squares in Figure 3B, and the element values in Table 2. The 221 sections in `curves.csv` trace the two projections in Figure 3. The equations and normalization are given in Sections 2–4 and Appendix B of the [manuscript](../manuscript/manuscript.tex). The model uses a known sampling interval. No measured spectra enter these files.

## Exponent arcs

[curves.csv](curves.csv) contains 221 floating-point sections in increasing order of `c`. The first and last rows are excluded limiting points. The other 219 rows sample the physical interior. The plotted coordinates `(c,x)` compare two realizations at their common higher pole. The coordinates `(c,g)` and `(x,y)` compare two branches within one realization.

| Columns | Meaning |
| --- | --- |
| `c`, `x` | CPE exponents at the higher resistive pole in realizations I and II, respectively. |
| `g`, `y` | CPE exponents at the lower resistive pole in realizations I and II, respectively. |
| `p`, `q` | Higher and lower positive resistive poles in the discrete transfer variable. |
| `t`, `m`, `n` | Magnitudes of the three negative roots in the resistive quintic. In the physical interior, $0<t<m<n$. |
| `residual` | Floating-point value of the scalar residual $\Phi(c,x)$ in Appendix B. |

## Half-order example

[half-order.csv](half-order.csv) has one row for each of the four resistive branches in the two realizations. The example uses dimensionless normalized units with sampling interval, baseline and weight scale equal to one. The shared pure branch has exponent $1/3$, normalized conductance zero and weight one. Section 5 gives a second choice of pure branch that shares the higher positive pole.

Figure 4 uses the full-precision branch parameters to evaluate the terminal impedance on 4,097 uniformly spaced normalized angular frequencies from zero to $\pi$, with $z=\exp(i\omega\Delta)$. The line uses realization I. The circles sample realization II at the labeled frequencies. The inset subtracts the realization-I branch contributions from those of realization II at $\omega\Delta=\pi/2$ and scales both axes by $10^4$.

Figure 5 keeps the two resistive-branch pairs, baseline and pure CPE weight fixed. The curve follows the positive root of the pure CPE denominator over the displayed exponent interval $0.025\le a_3\le0.40$. The circle uses $a_3=1/3$. The diamond uses a root of $D_{a_3,0}(p)=0$, with $p$ taken from the higher-pole rows of the table. At that exponent the pure CPE shares $p$ in both realizations. Their equal terminal response then has reduced degree seven. The original circle gives two degree-eight realizations.

| Columns | Meaning |
| --- | --- |
| `circuit`, `branch` | Realization I or II and the higher or lower resistive pole. |
| `a`, `h`, `b` | Fractional exponent, normalized conductance and normalized weight. |
| `R`, `Q` | Resistance and CPE coefficient. In this normalization $R=b/h$ and $Q=1/b$. |
| `r`, `i`, `j` | The branch denominator has roots $r,-i,-j$. |

[make_figures.py](../tools/make_figures.py) regenerates both CSV files and draws the figures. [certify_arcs.py](../tools/certify_arcs.py) verifies the enclosing inequalities independently of the floating-point plotting data. Table 1 in the paper is the analytic root allocation.
