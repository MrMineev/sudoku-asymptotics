# Counting labelled Sudoku squares and rectangles

[`SudokuTarget.sudoku_asymptotic`](Sudoku/Asymptotic.lean) proves the
multiplicative asymptotic in Lean, with no hypotheses. The companion
theorem `SudokuTarget.count_ratio` states the result as a ratio limit.

## Rectangle formulas

[`Sudoku.Rect.uniform_ratio`](Sudoku/RectangleAsymptotic.lean) proves the
rectangle asymptotic unconditionally. For every positive tolerance, one
threshold works for **all** heights from zero to $m^2$. Page 2 of the
[paper](writeup/sudoku.pdf) gives the complete-band and arbitrary-height
formulas. `complete_bands` states the former; `count_ratio` and `mainTerm_eq`
give the latter in terms of factorials and the [stack factor](Sudoku/RectangleFormula.lean).

[`Sudoku.Whole.uniform_ratio`](Sudoku/WholeAsymptotic.lean) proves the
page 3 formula for an $\ell\times k$ array of complete boxes, uniformly
for $0\le\ell,k\le m$. The [count](Sudoku/WholeBoxes.lean) uses one
bijection from symbols to positions per box. `exact_probabilities`
gives the finite factorization using the true single-band probabilities;
[`dependence`](Sudoku/WholeDependence.lean) bounds its relative error by
$O(m^{-4})$. The explicit factorial approximation has relative error $o(1)$.

The [line estimates](Sudoku/WholeLines.lean) specialize the partial-stack
proof to zero unfinished rows. In the [graph expansion](Sudoku/WholeExpansion.lean)
a vertex of degree one contributes zero. The Lean proof sums by the number
of active bands, starting at two, instead of summing by both dimensions
as in Section 14.

```lean
import Sudoku.RectangleAsymptotic
open Filter Sudoku.Rect

example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ H ≤ m^2, |(heightCount m H : ℝ) / heightMain m H - 1| < ε :=
  uniform_ratio hε

#print axioms Sudoku.Rect.uniform_ratio
```

For height $H=km+h$ and width $m^2$, [the grid definition](Sudoku/RectangleGrid.lean)
counts each valid rectangle once, not once per completion. Lean proves
[the finite reduction](Sudoku/RectangleDependence.lean), [the forced last
word formula](Sudoku/RectangleLast.lean), and [the independent injection
model](Sudoku/RectangleSample.lean). The [target](Sudoku/RectangleFormula.lean)
allows any sequence of heights $0\le H(m)\le m^2$.
[`Sudoku.Rect.uniform_stack`](Sudoku/RectangleBalance.lean) proves the
partial-stack estimate with uniform logarithmic error $o(1/m)$. The
[arithmetic certificate](Sudoku/RectangleJointDegree.lean) checks both
degree bounds on the cleared numerator in the kernel, using
[packed integer evaluation](Sudoku/RectangleEncoding.lean).
[`Sudoku.Rect.Q_tendsto_one`](Sudoku/RectangleAsymptotic.lean)
proves the joint row/column density tends to one.
[`Q_network`](Sudoku/RectangleCoupling.lean) expresses this density as
an average of networks after independently permuting the columns in each
unfinished box row. The [one-sided graph sum](Sudoku/RectangleGraphs.lean)
allows degree-one stacks. `uniform_Q` proves an $O(m^{-2})$ dependence
error assuming `StackEnergy`. For $H\le m$ or $m^2-m\le H\le m^2$,
[`Stack.edge_heights`](Sudoku/RectangleSpectrum.lean) proves the ratio limit
unconditionally. In the last band [averaging the missing word](Sudoku/RectangleForced.lean)
bounds each squared moment by two consecutive square moments; the
[energy sum](Sudoku/RectangleActive.lean) uses only bands present in
the rectangle.

For the interior, [`Stack.statement_of_spectrum`](Sudoku/RectangleSpectrum.lean)
needs two estimates on a single fixed placement: squared one-word norm
$O(m^{-2})$ and full squared norm at most $1+O((k/m)^2)$.
[`Stack.spectrum_bound`](Sudoku/RectanglePins.lean) separates light marks
from high rows. The [weighted Fourier frame](Sudoku/RectangleFrame.lean)
keeps the order average inside the norm, including when some whole words
are fixed. The [independent-cell transfer](Sudoku/RectangleFrameTransfer.lean)
uses only the pairing with the measured vector on each degree fibre.
This lets the centres depend on the array without requiring them to be
holomorphic. [Two-stage domination](Sudoku/RectangleDomination.lean)
and [duality](Sudoku/RectangleDual.lean) give
[`Stack.observable_bound`](Sudoku/RectangleObservables.lean): if the
normalized marked permanent vector has norm at most $C$ on the sparse
discs and the outer vector has norm at most $B$ times the balance
probability, the squared measured norm is at most $(26C+B)^2$.
For total degree at most $m^{1.02}$, [`Stack.low_transfer`](Sudoku/RectangleLow.lean)
proves this with $B=e^{-m}$ and centres chosen separately at each point
of the sparse discs. On the outer mesh, zero centres and a
[lower cutoff on each available permanent](Sudoku/RectangleFloor.lean)
allow marked factors to vanish without any division. The
[row Gram bound](Sudoku/RectangleGram.lean) controls the cost of summing
these marks.

For one recorded word, [`Stack.leaf_low`](Sudoku/RectangleSingle.lean)
proves a uniform $O(m^{-2})$ bound on the squared norm through the same
degree cutoff. A [single insertion](Sudoku/RectangleSpike.lean) is a
one-cell response minus a centre common to all symbols. Averaging the
[unfinished box orders](Sudoku/RectangleColours.lean) absorbs the cost
of forbidden letters. Applying [letter cancellation](Sudoku/RectangleLeafGram.lean)
on both sides of the row Gram matrix supplies an extra inverse power of $m$.

For two marks at one symbol, [`Stack.disc_pair`](Sudoku/RectangleDouble.lean)
proves $O(m^{-3})$ for different requested letters and $O(m^{-2})$ for
equal ones. At most one letter is forbidden, so for different letters we
can expand first along the other column and preserve cancellation in the
column requesting an allowed letter.
[`Stack.disc_energy_two`](Sudoku/RectanglePairEnergy.lean) bounds the
squared norm for each mask with at most two marks per symbol. It uses
[empty rows](Sudoku/RectanglePadding.lean) to apply the square proof's
two-copy contraction without changing the Gram sum. Each singly marked
symbol retains a factor $O(1/m)$ beyond the per-mark cost.

[`Stack.disc_energy`](Sudoku/RectangleMajorant.lean) removes the restriction
on multiplicities. For three or more marks, [only unique requests for
available letters](Sudoku/RectangleLinks.lean) enter the deletion argument.
At most one unique request can be unavailable. [Averaging that loss](Sudoku/RectangleLevy.lean)
costs at most $(2e)^A$ for $A$ marks in total, without assuming that the
forbidden letters are independent. [Column variation](Sudoku/RectangleVariation.lean)
controls the squared letter cost by $O(a+m^{1/10})$ for a symbol with
$a\ge 3$ marks.

[`Masks.disc_masks` and `Masks.level_sum`](Sudoku/RectangleSavings.lean)
give a common majorant whose sum over all padded masks with $A$ marks is
at most $C2^{-A}$ through $A\le m^{1.02}$. The [symbol series](Sudoku/RectangleMaskSeries.lean)
keeps the singleton term, charging it only a constant in the exponential
moment. Outside the [exceptional sets](Sudoku/RectangleExceptional.lean),
many [disjoint rows](Sudoku/RectanglePrivate.lean) retain a private pair
edge. [Contracting nonpairs first](Sudoku/RectangleBlocks.lean) preserves
the square proof's gain on each such row.

[`Stack.low_stack`](Sudoku/RectangleLowStack.lean) proves the uniform
$O((k/m)^2)$ bound for light masks through that cutoff. Split each
multirow mask's weight equally among [ordered pairs of occupied rows](Sudoku/RectangleShares.lean).
By symmetry all pairs receive the same total, and only $k(k-1)$ pairs
can occur in the rectangle. Single-row masks use `leaf_low` instead.

[`ThinStack.many`](Sudoku/RectangleDense.lean) handles sectors with a
positive fraction of high rows. [Uniform vectors](Sudoku/RectangleThin.lean)
in the unused slots turn the permutation tensor into an injection tensor.
[Averaging two signs](Sudoku/RectangleSigns.lean) cancels exactly the
injections that use a forbidden letter. The [balance cost](Sudoku/RectangleThinCost.lean)
is subexponential on the cubic scale.

[`Stack.few`](Sudoku/RectangleFew.lean) handles a small positive number of
high rows. [Fixing one unused slot](Sudoku/RectangleSlot.lean) to the
forbidden letter, or averaging it for unrestricted symbols, allows a
[common minor bound](Sudoku/RectanglePinFrequency.lean). The
[compressed mesh sum](Sudoku/RectanglePool.lean) accounts for the repeated
dummy row even after deleting rows and columns.

`Stack.statement_of_degree` reduces the all-heights ratio limit to
[`DegreeEstimate`](Sudoku/RectangleRemainders.lean) for light masks
above the total-degree cutoff. The [sharper mesh estimate](Sudoku/RectangleDegreeMesh.lean)
allows one free deletion at a cost of $\exp(O(m\log m))$. An
[exponential tilt](Sudoku/RectangleTiltedPins.lean) then controls degrees
above $m^2$ at every frequency and all remaining degrees when the best
minor has extra deletions or decay at least 40. `Stack.statement_of_close`
needs only the window $m^{1.02}<A\le m^2$ with a best minor of size $m-1$
and decay below 40.

[`Stack.close`](Sudoku/RectangleClose.lean) handles this window in two cases.
If row and column phases make all lines close to one, the
[allocation series](Sudoku/RectangleWindowSeries.lean) gives
[exponential decay](Sudoku/RectangleWindowEnergy.lean).
Otherwise, [minimize the squared deviation](Sudoku/RectangleWindowGauge.lean)
over row and column phases. Deleting the unused row and any column
[except possibly one](Sudoku/RectangleWindowLines.lean) leaves a spread
pair of rows or columns. [Deleting two further rows and columns](Sudoku/RectangleWindowMinor.lean)
then gives a fixed saving. Only $h$ symbols are forced to use the
exceptional column in the unused slot. For every other symbol its weight
is at most $1/m$, so [averaging](Sudoku/RectangleWindowAverage.lean)
retains a factor $\exp(-c m^2)$ for a fixed $c>0$. Combining the two
cases gives `Stack.degree_estimate` and hence `Stack.interior_spectrum`.

## Square formula

Let $N=m^2$. Write $S(m)$ for the number of $N\times N$ grids with symbols
$1,\ldots,N$ and no repeats in any row, column or aligned $m\times m$ box.
We count all labellings, without dividing by symmetries. As $m\to\infty$,

```math
S(m)\sim\frac{(m!)^{2mN}}{(N!)^N}
\left[\frac{(N!)^{2m}}{(m^3)!}
\exp\left(-\frac m2+\frac34-\frac1{12m}\right)\right]^{2m}.
```

The [standalone definitions](Sudoku/Target.lean) use only Mathlib.
`count` is the cardinality of the finite set of grids satisfying the three
injectivity conditions. `mainTerm` writes the exponential factor after
raising it to the power $2m$, with exponent $-m^2+3m/2-1/6$.

```lean
import Sudoku.Asymptotic
open Filter Topology SudokuTarget

example : Tendsto (fun m : ℕ ↦ (count m : ℝ) / mainTerm m) atTop (𝓝 1) :=
  count_ratio

#print axioms SudokuTarget.count_ratio
```

## What Lean proves

For $m>0$, let $B_m$ count valid bands and $T_m$ count their skeletons
(the row of every symbol in every box, without column positions).
[`band_count`](Sudoku/Bands.lean) and [`count_exact`](Sudoku/Dependence.lean) give

```math
B_m=T_m(m!)^N,\qquad S(m)=\frac{B_m^{2m}}{(N!)^N}Q(m).
```

The definition of $Q$ averages a product of skeleton densities over
independent uniform boxes. It does not use $S(m)$.

| Module | Verified step |
| --- | --- |
| [Boxes](Sudoku/Boxes.lean) | Bijection between valid grids and arrays of box permutations |
| [Sampling](Sudoku/Sampling.lean) | Permutation sampling identity and uniform one-word marginals |
| [Permanent](Sudoku/Permanent.lean) | $T_m$ is the coefficient of $\prod_{i,r}z_{ir}^m$ in $\operatorname{per}(Z)^N$ |
| [Fourier](Sudoku/Fourier.lean) | Exact Fourier inversion of the balance probability for every mesh size $q>N$ |
| [Allocation](Sudoku/Allocation.lean) | The permanent of the block matrix counts pairs of allocations with equal margins |
| [Margins](Sudoku/Margins.lean) | Row and column phase sums impose the margins exactly when $q>m^3$ |
| [Comparison](Sudoku/Comparison.lean) | Invariant test functions give the same sum before and after the margin projection |
| [TableAverage](Sudoku/TableAverage.lean) | Exact split of $T_m$ into a normalized complex average times the factorial prefactor and a Fourier tail |
| [Scaling](Sudoku/Scaling.lean) | Complex row and column scaling by contraction when every line has mean absolute deviation from one at most $1/100$, including sparse exceptions |
| [Central](Sudoku/Central.lean) | A rescaling-invariant region containing the $1/220$ neighbourhood of all ones, on which both permanents are nonzero |
| [Exceptions](Sudoku/Exceptions.lean) | Both permanents stay nonzero with exceptional entries when each absolute line mean is small |
| [ExceptionalPath](Sudoku/ExceptionalPath.lean) | The continued logarithm of the comparison ratio changes by at most a constant per exceptional entry |
| [Kernel](Sudoku/Kernel.lean) | Symmetric stochastic transition from row words to column words |
| [Diagrams](Sudoku/Diagrams.lean) | Expansion of $Q$ over subsets of band–stack pairs |
| [Leaves](Sudoku/Leaves.lean) | Every graph with a degree-one vertex contributes zero |
| [GraphSum](Sudoku/GraphSum.lean) | Summation of support-size bounds gives a fourth-power error |
| [Reduction](Sudoku/Reduction.lean) | Given the band estimate, the target is equivalent to $Q\to1$ |

## Permanent estimates

[MeanFlatness](Sudoku/MeanFlatness.lean) proves that a complex $n\times n$
matrix $A$ has nonzero permanent if every row and column of $A-J$ has
absolute sum at most $n/4096$. No separate bound on individual entries
is needed. If $B$ differs only in column $j$, then

$$n\left|\frac{\operatorname{per} B}{\operatorname{per} A}-1\right|
\le 128\sum_i |B_{ij}-A_{ij}|.$$

The proof maximizes $(n/128)^d$ times the modulus of the permanent after
deleting $d$ rows and columns. Comparison to $J$ rules out deep minors.
For a shallow maximizing minor, expanding its parent would give a larger
weighted value. Thus the original matrix attains the maximum.

[MeanExchange](Sudoku/MeanExchange.lean) and [Response](Sudoku/Response.lean)
use the same maximum for a centred matrix $A-J$ with the above line bound
and $|A_{ij}-1|\le L$. For **any** direction $V$ they give

$$\left|n^2 D_V\log\operatorname{per}(A)-n\sum_{i,j}V_{ij}\right|
\le 196608 L\sum_{i,j}|V_{ij}|.$$

For $R(z)=(\operatorname{per}(z)/m!)^{m^2}/\mathrm{blockAverage}(z)$,
the leading terms [cancel](Sudoku/RatioResponse.lean). Suppose $z,w$
agree outside $F$ and are within $\delta$ of one there, and have modulus
at most one on $F$. If $m>0$ and $\delta+3|F|/m\le 1/45056$, then
[`exceptional_log`](Sudoku/ExceptionalPath.lean) gives
$|\Delta\log R|\le 4718592|F|$ along the straight segment from $z$ to $w$.
This controls the cost of changing these cells, not the total Fourier tail.

Write $J$ for the all-ones matrix and $A=J+E$ for a complex matrix with
$\max_{i,j}|E_{ij}|\le\delta\le 1/20$.
[Flatness](Sudoku/Flatness.lean) proves that the permanent is nonzero
and that replacing one row or column within this neighbourhood changes
the permanent by at most $3\delta$ relative to its old value.

If all row and column sums of $E$ vanish, [Submatrices](Sudoku/Submatrices.lean)
gives two sharper bounds:

- In an $n\times n$ submatrix of an $m\times m$ matrix, exchanging one
  retained row or column for an omitted one costs at most $5(m-n)\delta/n$
  in relative error for $0<n<m$.
- Deleting row $i$ and column $j$ gives
  $\left|m\,\operatorname{per}(A_{-ij})/\operatorname{per}(A)-1\right|\le 22\delta/m$.

The proof in [Residual](Sudoku/Residual.lean) tracks a bound on the row
and column sums of the perturbation. Each deletion increases it by at
most $\delta$. These uniform bounds do not yet give the finer estimates
in terms of individual entries and the Frobenius norm needed in the draft.

## Intermediate Fourier region

For a centred perturbation $E$ with absolute line means at most $1/4096$
and entries of modulus at most three, [MeanFrobenius](Sudoku/MeanFrobenius.lean)
proves

$$|\operatorname{per}(J+E)|\le m!\exp(75530240\|E\|_F^2/m^2).$$

[MeanVariation](Sudoku/MeanVariation.lean) bounds each column derivative
by choosing a reference minor of minimum local cost in that column.
This avoids a uniform entrywise loss when only a few cells are large.

For unit phases $z$ put $A=\sum_c(1-\Re z_c)$, and let $A_\ell$ be the
same sum over a row or column. Write $R=\sum_\ell|\sum_{c\in\ell}(z_c-1)|^2$.
[ScaleEnergy](Sudoku/ScaleEnergy.lean) controls the squared scaling
increments by $2R/m^2$. [PhaseEstimate](Sudoku/PhaseEstimate.lean) then gives

$$|\operatorname{per}(z)/m!|^{m^2}\le\exp(-mA+302120960A+2416967688R)$$

when the absolute line means of $z-1$ are at most $1/45056$.
With means at most $10^{-10}$ and all imaginary line sums bounded by
$s\ge1$, [BadLines](Sudoku/BadLines.lean) replaces the last term of the
exponent by $4\cdot10^{11}ms^2+(m/4)\sum_{\ell:A_\ell\ge9}A_\ell$.

[MeshGauge](Sudoku/MeshGauge.lean) minimizes $A$ over mesh row and column
rotations. Each row can copy the rotation of a cheapest row, so the
minimizer still has small absolute line means. A single-line rotation
then shows its imaginary line sums are at most one in modulus.
[GaugeCover](Sudoku/GaugeCover.lean) allows the initial gauge to be
arbitrary unit phases. For $q\ge16m^2$ and $6(\delta+16/q)\le10^{-20}$,
the sum of absolute values on the part admitting line means at most
$\delta$ is bounded by $q^{2m}$ times the sum on the balanced region.

[TiltSum](Sudoku/TiltSum.lean) bounds the **unnormalized** balanced sum
with at least $K$ cells satisfying $|z_c-1|\ge\rho\ge0$ by

$$4^m\exp(4\cdot10^{11}m-Kt)
\left[\max\{I(m-302120960),e^{-1}I(m/5)\}+e^{-t}I(m/5)\right]^{m^2},$$

where $t=m\rho^2/128$ and $I(r)=\sum_{j=0}^{q-1}\exp(-r(1-\Re\zeta^j))$.
The proof applies for $m\ge 2\cdot10^{10}$. It sums over bad lines
but uses an exponential tilt instead of listing outlier locations.

[Scalar](Sudoku/Scalar.lean) compares the exponential twice with powers
of $(1+\Re z)/2$. Their mesh averages are exact central binomial
coefficients divided by powers of four. With $p_n=(n/e)^n/n!$,
[Poisson](Sudoku/Poisson.lean) proves $I(r)\le q p_n e^{401/n}$
for integers $1\le n\le r$ with $4n<q$. Consequently the bracket above
is at most $q p_m e^{700000001/m}$ when $t\ge1+\log m$.

[Cutoff](Sudoku/Cutoff.lean) takes $q=m^4$, $\rho=m^{-9/20}$ and
$K=\lfloor m^{19/20}\rfloor+1$. The comparison region consists of
matrices admitting a unit-modulus representative with fewer than $K$
outliers. It is [pole-free](Sudoku/SparseRegion.lean) for large $m$.
`Mesh.cutoff_error` bounds the Fourier contribution outside this region
that admits a unit gauge with all absolute line means at most $10^{-22}$
by the skeleton prefactor times $\exp(-m^{21/20}/256)$, eventually.

Without such a gauge, [Spread](Sudoku/Spread.lean) finds two rows or
columns with large rectangle defects. [Deletion](Sudoku/Deletion.lean)
bounds the absolute integrand by that of a two-line minor times
$\exp(-c m^2)$ for a fixed $c>0$. Summing over all choices costs at
most $m^4$, and restricting the mesh to the minor preserves uniformity.
[TotalBound](Sudoku/TotalBound.lean) then controls the absolute mesh
average by induction, keeping $q$ fixed across dimensions.

Thus [OuterTail](Sudoku/OuterTail.lean) gives, for all sufficiently large $m$,

```math
\left|T_m-\frac{(N!)^{2m}}{(m^3)!}P_m\right|
\le \frac{(N!)^{2m}}{(m^3)!}\exp(-m^{21/20}/512),
```

where $P_m$ is the complex table average of the comparison ratio
restricted to the pole-free region. It still includes sparse exceptions.

## Independent cell weights

[ProductTable](Sudoku/ProductTable.lean) replaces the multinomial weight
in any gauge-invariant average by a product of one-cell weights, exactly
for $q>m^3$ and $m>0$. Writing $w$ for a uniform mesh point, the weight is

```math
W_m(w)=\frac{m!}{m^m w^m}\sum_{j=0}^{m^2}\frac{(mw)^j}{j!}.
```

[RowModes](Sudoku/RowModes.lean) shows why the finite cutoff works:
rotating just one row forces its degree to equal $m^2$. Thus all
surviving terms have total degree $m^3$ and each cell degree is at most
$m^2$. [ProductPeak](Sudoku/ProductPeak.lean) applies this to $P_m$.

For $e_n=\mathbb E[W_m(w)(w-1)^n]$, [CellMoments](Sudoku/CellMoments.lean)
proves $e_0=1$, $e_1=0$ and $me_{n+2}=-(n+1)(e_{n+1}+e_n)$.
In particular $|e_n|\le 2^n n!m^{-\lceil n/2\rceil}$. Each identity
or bound through degree $d$ requires $m^2+d<q$. These are complex
weights, not probabilities.

[ProductTail](Sudoku/ProductTail.lean) replaces the gauge-invariant cutoff
by a test on the original cells. Discarding matrices with at least
$\lfloor m^{19/20}\rfloor+1$ entries satisfying $|z_{ij}-1|\ge m^{-9/20}$
changes $P_m$ by at most $\exp(-m^{21/20}/256)$ eventually.
The product weights are not gauge invariant. [RatioCharge](Sudoku/RatioCharge.lean)
bounds the ratio in terms of the original row and column costs, so the
one-cell decay pays for this truncation without rotating the weights.

### Keeping cancellation in partial averages

[NearLaw](Sudoku/NearLaw.lean) bounds the absolute cost of a far cell by
$\exp(-m^{1/10}/4)$. After restricting a cell to $|w-1|<\rho=m^{-9/20}$
and normalizing its complex mass to one, the sum of absolute weights is
at most four. Applying that bound separately at every cell would lose
an exponential factor. Instead [AnalyticWeights](Sudoku/AnalyticWeights.lean)
uses Schwarz's lemma on the disc of radius $64\rho$. The normalized
average contracts the supremum norm there, even after a small exponential tilt.

[EnvelopeStep](Sudoku/EnvelopeStep.lean) uses that contraction to transport
relative errors. Suppose $G_S$ is a proposed analytic log approximation after
averaging the cells in $S$. If each new cell changes the exponent by at most
$1/16$ from its centre on the support and averaging $e^{G_S}$ gives
$e^{G_{S\cup\{j\}}}$ to relative error $\epsilon$, then the cumulative relative
error is at most $(1+\epsilon)^{|S|}-1$. The application to the permanent
ratio below uses the first three conditional cumulants.

[FrozenSum](Sudoku/FrozenSum.lean) expands the raw average exactly by the
set of exceptional cells. [FrozenRatio](Sudoku/FrozenRatio.lean) shows that
freezing $k$ of them preserves holomorphy on the enlarged disc and increases
the pointwise bound by at most $e^{4718592k}$. A common scalar rescaling
puts both matrices in the unit disc before applying the exceptional-entry bound.

Consequently [comparison_bound](Sudoku/FrozenBound.lean) needs only **one**
scheme, for the matrix with no exceptions. If its initial relative error
on the enlarged polydisc is $A$, the relative error of the raw average
against $\exp(G_{\rm all}(\mathbf 1))$ is at most

$$
(1+A)(1+\epsilon)^{m^2}
\left(1+(1+e^{4718592})e^{-m^{1/10}/4}\right)^{m^2}-1.
$$

Thus no separate approximation is needed for matrices with a few exceptions.

### A third-order scheme

[CumulantStep](Sudoku/CumulantStep.lean) takes $G_S$ to be the sum of the
first three conditional cumulants of $f$, divided by their respective
factorials, averaging the cells in $S$. Subtract the corresponding terms
for $S\cup\{j\}$ before exponentiating. For the three differences $a,b,c$,
the polynomial $1+a+b+c+a^2/2+ab+a^3/6$ averages to exactly one over $j$.
If their norms are bounded by $t,t^2,t^3$ with $t\le 1/100$,
[cumulant_bound](Sudoku/CumulantBound.lean) gives the preceding bound with
$\epsilon=400t^4$. In particular, $t=O(m^{-9/10})$ would suffice.

[StableAverage](Sudoku/StableAverage.lean) proves a shortcut to the increment
bounds. Suppose $f$ changes by at most $d$ on changing any one coordinate
in the enlarged polydisc. For $|a|\le 1/(16d)$, the relative change of
$\exp(af)$ is at most $1/8$. Averaging out a cell preserves this same
bound and nonvanishing: divide the difference by the second value, and
apply Schwarz contraction with the second value as tilt.

The quotient of the exponential averages before and after adding a cell
is thus bounded by 3 throughout that disc in $a$. Its first three cumulants
are the differences of the respective cumulants, by the product rule.
[Oscillation](Sudoku/Oscillation.lean) applies Cauchy's estimates to the
quotient, proving the increment hypotheses with $t=64d$.

[LogRatio](Sudoku/LogRatio.lean) constructs a continuous logarithm $H$ of the
comparison ratio on a fixed polydisc, normalized by $H(\mathbf 1)=0$.
The scaled derivative bound is proportional to the entry radius.
Integrating it between neighbours gives
[$d=10^{11}r^2$](Sudoku/LogOscillation.lean) on the polydisc of radius $64r$,
where $r=m^{-9/20}$. Thus the accumulated fourth-order error is small
enough even after taking the power $2m$.

[CumulantReduction](Sudoku/CumulantReduction.lean) proves unconditionally
that the raw comparison average is $\exp(L_m)(1+o(1/m))$, where

$$
L_m=\mathbb E H+\tfrac12(\mathbb E H^2-(\mathbb E H)^2)
+\tfrac16(\mathbb E H^3-3\mathbb E H\,\mathbb E H^2+2(\mathbb E H)^3)
$$

uses the normalized complex product weights on the near mesh.

Replace each mesh point $z$ by $1+a(z-1)$ and denote the resulting sum of
cumulants by $L_m(a)$, so $L_m(1)=L_m$. On $|a|\le R=10^{-7}m^{9/20}$
this function is [holomorphic](Sudoku/RadialAnalytic.lean) and
[bounded by $m^2$](Sudoku/RadialBound.lean), by telescoping the conditional
cumulant increments one cell at a time. The
[Taylor remainder](Sudoku/RadialTail.lean) after degree six at $a=1$ is
at most $2m^2/R^7=O(m^{-23/20})$ for $R\ge 2$.

For these coefficients we can restore the full mesh, where the one-cell
moments are exact. [MeshBlend](Sudoku/MeshBlend.lean) interpolates the
weights as $p_{\rm full}+t(p_{\rm near}-p_{\rm full})$. For large $m$
their total variation stays below four even for $|t|\le m^4$.
For $|a|\le 10^{-8}$ the same cumulant bound applies to these weights.
[FullRadial](Sudoku/FullRadial.lean) uses Taylor's estimate in $t$ to
bound the change from $t=0$ to $t=1$ by $2/m^2$, then Cauchy's estimate
in $a$ to get an $o(1/m)$ error for each fixed coefficient. This does
not require a logarithm on the full mesh at $a=1$.

[CoordinateJets](Sudoku/CoordinateJets.lean) expands the $n$th radial
derivative into mixed derivatives indexed by ordered $n$-tuples of cells.
The [weight of a tuple](Sudoku/RepeatedCells.lean) is the product of the
one-cell moments at its multiplicities. Since the first moment vanishes,
every contributing cell occurs at least twice. Thus each derivative
through degree six uses at most three distinct cells.
[LogJets](Sudoku/LogJets.lean) applies this identity to the first three
powers of the logarithm. [SparseCumulants](Sudoku/SparseCumulants.lean)
combines their derivatives by the product rule and proves the constant
and linear coefficients vanish.

[LastThree](Sudoku/LastThree.lean) evaluates degrees two and three together
as $-m/2+1/2-13/(6m)+o(1/m)$. For degrees four through six,
[WordMatching](Sudoku/WordMatching.lean) expresses derivatives as counts of
partial matchings. [CompressedJets](Sudoku/CompressedJets.lean) groups the
tuples by multiplicity and row and column equalities, leaving 4, 7 and 25
terms per log power.

Set $x=1/m$. [ScaledCumulant](Sudoku/ScaledCumulant.lean) clears the
denominators after subtracting $1/4+25x/12$ from the last three coefficients
combined. The common multiplier is $933120x^{12}D(x)^6$, where $D(0)=1$.
The kernel verifies that the resulting integer polynomial vanishes modulo
$B^{14}$ at $B=2^{1024}$ and that each coefficient below degree 14 has
absolute value less than $B$. [LowCoefficients](Sudoku/LowCoefficients.lean)
therefore gives divisibility by $X^{14}$, leaving an $O(x^2)$ error after
division. This completes [`Sudoku.band_estimate`](Sudoku/BandEstimate.lean).

## Asymptotic independence of bands and stacks

[`Sudoku.statement_iff_Q`](Sudoku/BandEstimate.lean) proves the target is
equivalent to $Q\to1$ without any hypotheses. One sufficient condition,
[`GraphEstimate`](Sudoku/GraphSum.lean), is that for some constant $C$,
eventually the sum of absolute diagram weights with $a$ active bands and
$b$ active stacks is at most $(C/m)^{a+b}$ for all $2\le a,b\le m$.
This estimate implies $|Q-1|\le 4(C/m)^4$ for all sufficiently large $m$.

[GraphEnergy](Sudoku/GraphEnergy.lean) proves `GraphEstimate` if the
degree weights $w_0=w_1=0,w_2,\ldots,w_m$ satisfy two bounds:

* $\sum_d\binom md w_d^2\le R^2$;
* each diagram is bounded in absolute value by $(c/m)^{a+b}$ times the
  product of the weights at its active vertices.

Here $R,c$ must be uniform in $m$. For fixed active sets, Cauchy–Schwarz
separates the two sides. Restricting neighbours to $b$ stacks costs at most
$(b/m)^2 R^2$ per band in the squared sum. Summing over supports uses
$\binom ma(b/m)^a\le e^b$ and its transpose, giving $C=ecR$.

[DiagramBound](Sudoku/DiagramBound.lean) reduces both requirements to a
single skeleton. Factor the centred edge density as
$\mathbb E_j L(x,j)R(y,j)$ with uniform independent labels on the edges.
For a nonempty set $S$ of $d$ boxes write
$T_L(z)=\mathbb E_s\prod_{i\in S}L(s_i,z_i)$ for a uniform skeleton $s$,
and similarly for $R$. `Network.statement_of_local_bounds` requires the
energy bound above and, for both tensors, an $L^2$ norm at most $w_d$
and a one-coordinate operator norm at most $(c/m)^2 w_d$.

[Stars](Sudoku/Stars.lean) contracts one edge per active band, using the
operator bound each time. Each remaining edge label appears at most twice,
so [Network](Sudoku/Network.lean) bounds the residual average by the
product of the norms. Taking the geometric mean with the estimate in the
opposite orientation gives the desired diagram bound.

[Polar](Sudoku/Polar.lean) constructs both factors. Write $A=|X|K-J$ for
the centred density and $|A|$ for the matrix with the same eigenvectors
and absolute eigenvalues, **not** the entrywise absolute value. The two
factors have the same Gram kernel $|A|$ under uniform averaging.
[SymbolFlat](Sudoku/SymbolFlat.lean) proves the operator bound with $c=4$
for $m\ge8$. The proof uses disjoint swaps to show that every nonzero
eigenvalue of the Gram matrix of a one-coordinate flattening has
multiplicity at least $m^4/256$.

[SpectralEnergy](Sudoku/SpectralEnergy.lean) identifies the squared norm
sum exactly. For independent uniform skeletons $s,t$ it is

```math
\mathcal W(m)=\mathbb E_{s,t}\prod_{i=1}^m(1+|A|(s_i,t_i))-1
=\sum_{d=2}^m\binom md w_d^2.
```

`Network.graph_bound_W` bounds the mass at support sizes $a,b$ by
$(4e\sqrt{\mathcal W}/m)^{a+b}$. Thus bounded energy implies
`GraphEstimate`. Even $\mathcal W=o(m^2)$ suffices for the count by
`Network.statement_of_subquadratic_W`. The proof below gives the stronger
bound $\mathcal W=O(1)$ in [`Network.W_bounded`](Sudoku/Asymptotic.lean).

[MarkedEnergy](Sudoku/MarkedEnergy.lean) bounds $1+\mathcal W$ by a sum
of squared norms indexed by one set of symbol positions per row. Each
row projection keeps the exact degree given by its set size, then
averages over permutations fixing the set pointwise. The sum of the
projections at a given size has a spectral gap of at least one on its
range, by commutation with each summand. This gives the frame bound
without classifying representations of the symmetric group.

[FrameFourier](Sudoku/FrameFourier.lean) bounds the marked energy at
each degree list by the squared norm of a finite Fourier sum. In each
row one can subtract an arbitrary complex vector from every letter
indicator, even choosing it separately at each frequency. Corrections
cancel in the pairing after summing over all sets of the prescribed
size: fixing the unreplaced positions leaves a function of strictly
lower degree. This works on unbalanced words, so it applies before the
Fourier filter imposes balance.

[SymbolPermanent](Sudoku/SymbolPermanent.lean) factors each frequency into
one permanent per symbol, followed by the row maps. If $D$ is a lower
bound on squared Frobenius distance to rank-one phase matrices, the
centres have modulus at most $K/m$, and there are $a$ marks, then
[SymbolDecay](Sudoku/SymbolDecay.lean) bounds the product of the
permanents divided by $(m!)^{m^2}$ by

$$
\exp(-mD/128)\left(\frac{(1+K)e^{9/8}}{m}\right)^a.
$$

[MarkedDamping](Sudoku/MarkedDamping.lean) expands only the marked
columns (in transposed indexing). Each deletion loses at most $1/8$ in
the exponent. Where the original permanent is nonzero, centring by its
complex marginals kills every mask with a symbol marked exactly once.
This does not yet bound the summed energy: different symbols have
different patterns of repeated letter requests.

[PhaseLetters](Sudoku/PhaseLetters.lean) gives an additional factor for
each letter requested exactly once within a symbol. For $a$ marks, centre
bound $H/m$ with $H\ge e^{9/8}$, and $w=m/H$, this factor is

$$
\sqrt{a/w}+\left|z_{jy}-c_j(y)\sum_i z_{ji}\right|
+w^{-2}\sum_{\ell,r}|z_{\ell y}-z_{\ell r}|.
$$

[LetterExpansion](Sudoku/LetterExpansion.lean) subtracts the minor at
the requested letter before expanding the difference.
[LetterBound](Sudoku/LetterBound.lean) applies this recursively to a
partial matching of outstanding requests. A deletion can hit a request
in another column. [HitSum](Sudoku/HitSum.lean) bounds this extra cost
by counting the possible hits. [EnvelopeDecay](Sudoku/EnvelopeDecay.lean)
preserves the phase damping for the weighted maximum over all minors.

[RelativeLetters](Sudoku/RelativeLetters.lean) retains the singleton
factors when centring by exact complex marginals and dividing by the
original permanent, provided its modulus is at least $\delta m!$.
The expansion remainder bounds the marginal residual without any
lower bound on individual row sums. For $D=m^{-1}\sum|z_{ij}-1|^2$,
[LetterSquares](Sudoku/LetterSquares.lean) gives a common majorant
whose squared sum over letters is $O_\delta(a+D)$. Allowing a fixed
set of representative letters to cost one instead adds at most the
size of that set.

[LetterContraction](Sudoku/LetterContraction.lean) sums all multiplicity
patterns by peeling one request or a pair of equal requests. A pair
costs the product of the two row norms by Cauchy–Schwarz, and its
letter is assigned weight one for the rest of the induction. For
singleton weights $f$ the total cost beyond the row norms is at most
$(2\sqrt{a+\sum_y f(y)^2})^a$ per symbol.
[LetterTensor](Sudoku/LetterTensor.lean) iterates this bound through
arbitrary families of symbols. [LetterReplicas](Sudoku/LetterReplicas.lean)
applies it to two copies sharing row matrices, charging only the
Hilbert–Schmidt norm of each matrix.

[FrequencyEnergy](Sudoku/FrequencyEnergy.lean) applies the two-copy
bound to the marginal-centred Fourier output. It averages over output
labels before taking absolute values, so cancellations in the row
Gram matrices are preserved. [PinnedGram](Sudoku/PinnedGram.lean)
then groups balanced input words by their restrictions to the mask.

[CopyBound](Sudoku/CopyBound.lean) bounds each row norm for a set $S$
of $t$ marks by $(em)^t$ times the Frobenius norm of the original
one-box transition projected by `marked S`. [CopySwitch](Sudoku/CopySwitch.lean)
uses transpositions to count the balanced words extending a given
restriction. [ProjectedGram](Sudoku/ProjectedGram.lean) removes the
spectral absolute value exactly after squaring.

[AgreementProjection](Sudoku/AgreementProjection.lean) bounds the squared
projected transition norm by $(3e^2\sqrt t/m)^t$ at every degree. For two
independent neighbours $y,z$ of a uniform word, let $A_t$ be the expected
product of $m\,1_{y_i=z_i}-1$ on $t$ distinct positions.
[Agreement](Sudoku/Agreement.lean) moves one test within a letter fibre.
Summing gives $(m^2-t)A_{t+1}\le t(2A_t+A_{t-1})$ for $1\le t<m^2$:
a fully occupied fibre contributes nothing on the left and a nonnegative
sum on the right by [AgreementSquares](Sudoku/AgreementSquares.lean).
[AgreementBound](Sudoku/AgreementBound.lean) solves this recurrence.
The resulting `frequency_explicit` depends on the mask only through
its row and symbol counts.

[MaskCount](Sudoku/MaskCount.lean) counts masks with prescribed row
and symbol counts $t_i,k_s$ by deleting a single mark. Their number is
at most $A!/(\prod_i t_i!\prod_s k_s!)$ for $A$ marks in total.
[MaskFrequency](Sudoku/MaskFrequency.lean) uses this to sum the
fixed-frequency estimate over all masks at level $A$, reducing it to
two one-variable series. Both linear terms vanish exactly.

[MaskScales](Sudoku/MaskScales.lean) bounds both series and
[MaskRate](Sudoku/MaskRate.lean) chooses their parameters. For a phase
with normalized permanent at least $\delta>0$, put
$C=$ `cost δ (deviation z)`. Relative to the squared unmarked permanent
power, the level bound for $A>0$ is
$$
\begin{cases}
C^A & A\le m,\\
[C(m/A)^{1/4}]^A & m\le A\le m^2,\\
[C(A/m^3)^{1/4}]^A & m^2\le A.
\end{cases}
$$
In particular `window_sum` gives a geometric tail between
$(2C)^4m$ and $m^3/(2C)^4$ at fixed frequency.

**Summing over large permanents.** For any $R\ge0$, a phase with
$|\operatorname{per} z|/m!\ge e^{-R}$ admits row and column rotations
with deviation at most $128(R+1)$. These leave the marginal-centred
Fourier vector unchanged. Write $T=$ `threshold R` for the resulting
uniform value of $(2C)^4$ at that deviation bound. The absolute
Fourier sum divided by the skeleton count costs at most
$\exp(10m\log m)$ eventually, by `Mesh.absolute_loss`.
For $L\ge\max(10,100m\log m,Tm)$ and $TU\le m^3$,
`Masking.window_reduction` therefore bounds the square root of the
marked energy on $L\le A<U$ by $e^{-L/10}$ plus the norm of the
sum on the complementary frequencies, with arbitrary centres there.

**Unconditional middle interval.** On the complement at $R=40$, use
zero centres. Each unmarked symbol supplies both a factor $e^{-20}$
and half the rectangle damping. The marked symbols retain this
damping at a cost exponential in the number of marks. Rotating around
a pivot of minimum rectangle load bounds the mesh sum by a product
of one-cell sums. Combining the two regions, `Masking.middle_energy`
proves, for all sufficiently large $m$,
$$
\sum_{L\le A<U}\mathrm{markedEnergy}(p)\le e^{-m},
\qquad L\ge 100m\log m,\quad (26+2\log m)U\le m^2,
$$
where the sum is over masks $p$ with $A=$ `markCount p`.
`Masking.W_outside` bounds $W$ by the energy outside this interval
using the ceiling of the lower endpoint and floor of the upper one.

## High rows and low total degree

[LimitedEnergy](Sudoku/LimitedEnergy.lean) extends the middle range when
every row has at most a small fixed fraction of its positions marked.
[ExposedEnergy](Sudoku/ExposedEnergy.lean) separates out the other rows.
When at least a fixed positive fraction of rows are high,
[ManyRows](Sudoku/ManyRows.lean) uses spectral compression and a bound on
the transformed permutation tensor. With fewer high rows,
[FewRows](Sudoku/FewRows.lean) instead fixes whole words in the Fourier
expansion. Together these give, eventually,

```math
\mathcal W(m)\le \mathrm{smallTotal}(m)+2e^{-m},
\qquad
\mathrm{smallTotal}(m)=\sum_{A<\lceil100m\log m\rceil}
  \sum_{p:\,\mathrm{markCount}(p)=A}\mathrm{markedEnergy}(p).
```

[MarkedTable](Sudoku/MarkedTable.lean) transfers the low-degree sum to the
independent-cell average from the band proof. [ObservableDisc](Sudoku/ObservableDisc.lean)
reduces boundedness of `smallTotal` to a uniform bound on the norm of the
marked observables on polydiscs with a sparse set of frozen coordinates.

### The last estimate

At fixed degree $A$, [DiscEnergy](Sudoku/DiscEnergy.lean) bounds each
mask by a product of row and symbol costs. The sum of those bounds can
grow exponentially in $A$. Three estimates turn this into geometric decay:

1. [DiscSeries](Sudoku/DiscSeries.lean) charges heavy rows and symbols
   marked at least three times. The charged series controls masks where
   these account for too many marks.
2. A symbol marked twice joins two rows. For masks with many parallel
   edges, [ParallelCount](Sudoku/ParallelCount.lean) deletes two such
   symbols at a time and counts the possible inverse operations at fixed
   margins. [ParallelMass](Sudoku/ParallelMass.lean) sums the resulting bound.
3. Otherwise, after singleton cancellation, [IsolatedRows](Sudoku/IsolatedRows.lean)
   selects at least $cA$ bounded-size rows with disjoint symbol supports.
   Each selected row has a pair joining it to another row with which it
   shares no other symbol.

For the third case, separate that pair's letter from the other $t-1$
letters of a selected row. Relabelling makes all unused letters equivalent.
The signed sum over the separated letter is zero, with weights given by
the number of balanced completions. [LegBound](Sudoku/LegBound.lean)
uses this to bound the squared operator norm of the resulting matrix by
$4(t-1)/m$ times its squared Hilbert–Schmidt norm.
[PrivateLink](Sudoku/PrivateLink.lean) contracts the pair first.
[RowBlocks](Sudoku/RowBlocks.lean) shows that eliminating the rest of this
row preserves the other selected rows, so the savings multiply.

[DiscSaving](Sudoku/DiscSaving.lean) thus proves `DiscBound`: the sum
of squared norms at each low degree is at most a constant times $2^{-A}$
by [DiscSummation](Sudoku/DiscSummation.lean). This gives bounded
$\mathrm{smallTotal}$ and hence bounded $\mathcal W$.
[Asymptotic](Sudoku/Asymptotic.lean) deduces the graph estimate,
$Q\to1$, and finally the count ratio using the single-band estimate.

## Build

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake --wfail build
lake env lean Audit.lean
```

The project pins Lean and Mathlib v4.36.0. The grid indexing follows
[PaperLib's Sudoku model](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Combinatorics/StructuralDecomposition/SudokuEnumeration.lean);
only Mathlib is required. The audit checks for dependencies outside the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
