# Counting labelled Sudoku squares

**Work in progress.** Lean verifies the exact counting identities and a
conditional reduction, not the proposed asymptotic itself. The underlying
research draft has not been independently verified.

Let $N=m^2$. Write $S(m)$ for the number of $N\times N$ grids with symbols
$1,\ldots,N$ and no repeats in any row, column or aligned $m\times m$ box.
We count all labellings, without dividing by symmetries. The target is

```math
S(m)\sim\frac{(m!)^{2mN}}{(N!)^N}
\left[\frac{(N!)^{2m}}{(m^3)!}
\exp\left(-\frac m2+\frac34-\frac1{12m}\right)\right]^{2m}.
```

[`SudokuTarget.statement_iff_ratio`](Sudoku/Target.lean) checks that the
ratio itself must tend to one, not just its $m^4$-th root.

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
| [Kernel](Sudoku/Kernel.lean) | Symmetric stochastic transition from row words to column words |
| [Diagrams](Sudoku/Diagrams.lean) | Expansion of $Q$ over subsets of band–stack pairs |
| [Leaves](Sudoku/Leaves.lean) | Every graph with a degree-one vertex contributes zero |
| [GraphSum](Sudoku/GraphSum.lean) | Summation of support-size bounds gives a fourth-power error |
| [Reduction](Sudoku/Reduction.lean) | Given the band estimate, the target is equivalent to $Q\to1$ |

## Permanent estimates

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
most $\delta$.

For the same centred perturbations, [`permanent_log_bound`](Sudoku/LogPermanent.lean)
proves that the logarithm $g$ continued from zero satisfies

```math
\operatorname{per}(J+tE)=m!\exp(g(t))\quad(0\le t\le 1),
\qquad m^2|g(1)|\le 16\sum_{i,j}|E_{ij}|^2.
```

The proof uses [an entry-sensitive ratio bound](Sudoku/LocalRatio.lean)
and [chooses a reference row separately for each column](Sudoku/Variation.lean).
This controls the [logarithmic derivative](Sudoku/Segment.lean) without
needing the full pointwise estimate.

For $m\ge2$, [`logPer_quadratic`](Sudoku/Quadratic.lean) now gives the
second-order expansion with a weighted cubic error. Write
$a_j=\sum_i|E_{ij}|^2$ and $\bar a=m^{-1}\sum_j a_j$. Then

```math
m^3\left|g(1)-\frac{\sum_{i,j} E_{ij}^2}{2m(m-1)}\right|
\le 57624\sum_{i,j}|E_{ij}|(a_j+\bar a).
```

The numerator uses complex squares, not squared moduli.
The proof bounds the [error in a column exchange](Sudoku/ExchangeError.lean)
and applies it to [ratios of first minors](Sudoku/MinorExpansion.lean).
In the [normalized minor expansion](Sudoku/Normalized.lean), the same
correction occurs at every position in a row. It cancels against the
zero row sum, removing a nonnegative term from the draft's cubic bound.

## Remaining proof obligations

[`Sudoku.statement_of_graphs`](Sudoku/GraphSum.lean) takes two explicit
hypotheses. Neither is an axiom or a proved theorem.

1. **`BandEstimate`**: the bracket in the target equals $T_m$ up to a
   factor $\exp(o(1/m))$. The precision matters because of the power $2m$.
   [`band_iff_fourier`](Sudoku/Fourier.lean) gives the equivalent estimate
   for a finite average of the normalized permanent power over roots of
   unity. Evaluating that average asymptotically remains open in Lean.
2. **`GraphEstimate`**: for some constant $C$, eventually the sum of absolute
   diagram weights with $a$ active bands and $b$ active stacks is at most
   $(C/m)^{a+b}$ for all $2\le a,b\le m$. The spectral energy bound and its
   application to these weights remain to be proved. Lean already shows
   that this estimate implies $|Q-1|\le 4(C/m)^4$ for all sufficiently large $m$.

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
